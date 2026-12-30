"""The problem-setup phase: from the user's question and documents to an approved problem pack."""

from __future__ import annotations

import re
import shutil
from pathlib import Path
from typing import TYPE_CHECKING, Any, Dict, List, Optional, Sequence, Tuple

from ..core import journal
from ..core.jobs import Job
from ..core.schema import JOB_BLOCKED, JOB_CANCELLED, JOB_EXITED, JOB_PROCESSED, JOB_QUEUED, JOB_RUNNING, JOB_SUPERSEDED
from ..core.util import utc_now
from ..core.workspace import Workspace
from ..protocol.pack import Pack, PackError, load_pack
from ..protocol.render import ENGINE_SLOTS, PROTOCOL_FILES, render_protocol, template_slots, validate_limits
from .config import DEFAULT_CONFIG, merged, save_config
from .errors import TransitionError

if TYPE_CHECKING:  # pragma: no cover
    from .engine import Engine

CONTRACTS_SRC = Path(__file__).resolve().parents[1] / "contracts"
SETUP_TARGET = "problem"
SETUP_WRITABLE = (".ramulus/setup/draft", "references")
DRAFT_FILES = ("pack.json", "NOTES.md")
N0000_PATH = "exploration_tree/nodes/N0000.md"
_KEY_RE = re.compile(r"[^A-Za-z0-9_.-]+")


def document_key(path: Path) -> str:
    stem = path.name if path.is_dir() else path.stem
    return _KEY_RE.sub("_", stem).strip("._-") or "document"


def pack_slot_names() -> set:
    names = set()
    for template in PROTOCOL_FILES.values():
        names |= {s for s in template_slots(template)
                  if not s.startswith("sys_") and s not in ENGINE_SLOTS}
    return names


def references_index(pack: Pack, ws: Workspace) -> str:
    lines = ["# References", "",
             "Baseline: the user-designated `CREDIBLE` literature (`RESEARCH_PROMPT.md`, Section 2).", ""]
    for item in pack.baseline:
        directory = ws.root / item["dir"]
        files = ", ".join(f"`{ws.rel(p)}`" for p in sorted(directory.rglob("*")) if p.is_file())
        lines.append(f"- `{item['dir']}/` ({item['key']}): {item['summary'].strip()} Files: {files}.")
    lines += ["", f"Context only (background, never baseline): `{pack.context_dir}/`."]
    context = ws.root / pack.context_dir
    if context.is_dir():
        lines += [f"- `{ws.rel(p)}`" for p in sorted(context.rglob("*")) if p.is_file()]
    return "\n".join(lines) + "\n"


class SetupPhase:
    @classmethod
    def create_from_question(cls, root: Path | str, question: str, baseline: Sequence[Path | str], *,
                             context: Sequence[Path | str] = (), workspace_note: str = "",
                             overrides: Optional[Dict[str, Any]] = None, auto_approve: bool = False) -> "Engine":
        ws = Workspace(root)
        if ws.is_initialized():
            raise TransitionError(f"{ws.root} is already a Ramulus campaign")
        if ws.root.exists() and any(ws.root.iterdir()):
            raise TransitionError(f"{ws.root} is not empty; use a new directory")
        question = str(question).strip()
        if not question:
            raise TransitionError("the research question is empty")
        if not baseline:
            raise TransitionError("give at least one baseline document")
        config = merged(DEFAULT_CONFIG, overrides or {})
        try:
            limits = config["limits"]
            config["limits"] = validate_limits(limits["max_children"], limits["max_open_nodes"], limits["min_open_nodes"])
        except PackError as exc:
            raise TransitionError(str(exc)) from exc
        documents: List[Tuple[str, str, Path]] = []
        for kind, items in (("baseline", baseline), ("context", context)):
            for item in items:
                src = Path(item).expanduser().resolve()
                if not src.exists():
                    raise TransitionError(f"{kind} document not found: {src}")
                documents.append((kind, document_key(src) if kind == "baseline" else src.name, src))
        keys = [key for kind, key, _ in documents if kind == "baseline"]
        names = [key for kind, key, _ in documents if kind == "context"]
        for label, values in (("baseline documents", keys), ("context documents", names)):
            if len(set(values)) != len(values):
                raise TransitionError(f"two {label} have the same name; rename one")

        ws.root.mkdir(parents=True, exist_ok=True)
        for kind, key, src in documents:
            target = ws.references / kind / key
            if src.is_dir():
                shutil.copytree(src, target)
            elif kind == "baseline":
                target.mkdir(parents=True)
                shutil.copy2(src, target / src.name)
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, target)
        for directory in (ws.references / "context", ws.nodes_dir, ws.route_selection, ws.artifacts, ws.jobs,
                          ws.setup_draft):
            directory.mkdir(parents=True, exist_ok=True)
        ws.question_md.write_text(question + "\n", encoding="utf-8")
        shutil.copytree(CONTRACTS_SRC, ws.contracts)
        config.update({
            "title": question.splitlines()[0][:120], "workspace_path": str(ws.root),
            "workspace_note": workspace_note, "created_at": utc_now(),
            "setup": {"state": "drafting", "auto_approve": bool(auto_approve), "baseline": sorted(keys),
                      "candidate": None, "feedback": []},
        })
        save_config(ws, config)
        engine = cls(ws.root, actor="operator")
        fixed = [ws.rel(ws.question_md)] + [ws.rel(p) for p in sorted(ws.references.rglob("*")) if p.is_file()]
        engine.ledger.record(fixed, "fixed", "user input: the research question and documents")
        journal.append(ws.journal, "campaign_created", "operator", mode="question", workspace=str(ws.root),
                       baseline=sorted(keys), context=sorted(names), limits=config["limits"])
        engine._queue_setup("draft the problem pack from the user's research question and documents",
                            actor="operator")
        return engine

    def setup_state(self: "Engine") -> Optional[str]:
        setup = self.config.get("setup")
        return setup["state"] if setup else None

    def _require_setup_approved(self: "Engine") -> None:
        state = self.setup_state()
        if state not in (None, "approved"):
            raise TransitionError(f"the problem setup is not approved yet (state: {state}); review the drafted "
                                  "pack with `ramulus review` and approve it with `ramulus approve`")

    def _queue_setup(self: "Engine", reason: str, *, actor: str, supersede: Optional[Job] = None) -> Job:
        with self._transition("setup_queued", actor=actor, reason=reason) as ctx:
            job = self._new_job(ctx, kind="setup", target=SETUP_TARGET, reason=reason,
                                deliverable=self.ws.rel(self.ws.setup_draft / "pack.json"),
                                writable=list(SETUP_WRITABLE),
                                supersedes=supersede.job_id if supersede else None)
            if supersede is not None:
                supersede.state, supersede.superseded_by = JOB_SUPERSEDED, job.job_id
                supersede.ended_at = supersede.ended_at or utc_now()
                self._save_job(ctx, supersede)
        return job

    def _setup_problems(self: "Engine", draft: Path) -> Tuple[List[str], Optional[Pack]]:
        links = [self.ws.rel(p) if p.resolve().is_relative_to(self.ws.root) else str(p)
                 for p in draft.rglob("*") if p.is_symlink()]
        if links:
            return [f"the draft must not contain symbolic links: {links}"], None
        try:
            pack = load_pack(draft)
        except PackError as exc:
            return [str(exc)], None
        problems: List[str] = []
        config = self.config
        try:
            render_protocol(pack, {"workspace_path": str(self.ws.root),
                                   "workspace_note": config.get("workspace_note", ""), **config["limits"]})
        except PackError as exc:
            problems.append(str(exc))
        provided = list(config["setup"].get("baseline") or [])
        listed = [item["dir"] for item in pack.baseline]
        for key in provided:
            count = listed.count(f"references/baseline/{key}")
            if count != 1:
                problems.append(f"references/baseline/{key}/ (a user baseline document) needs exactly one "
                                f"pack.json baseline entry; found {count}")
        for item in pack.baseline:
            key = item["dir"][len("references/baseline/"):] if item["dir"].startswith("references/baseline/") else None
            if key not in provided:
                problems.append(f"baseline {item['key']}: {item['dir']} is not one of the user's baseline documents "
                                f"{['references/baseline/' + k for k in provided]}; only the user designates the baseline")
            elif not any(p.is_file() for p in (self.ws.root / item["dir"]).rglob("*.md")):
                problems.append(f"baseline {item['key']}: {item['dir']}/ has no Markdown transcription yet")
        for spec in pack.bounds:
            evidence = spec.initial_evidence
            if not (evidence.startswith("baseline:") or evidence == N0000_PATH or (self.ws.root / evidence).is_file()):
                problems.append(f"bound {spec.name}: initial_evidence must be baseline:<key>, {N0000_PATH}, "
                                "or an existing workspace file")
        for rel in (pack.references_index, pack.context_dir):
            if not rel.startswith("references/"):
                problems.append(f"{rel} must lie under references/")
        known = pack_slot_names()
        if (draft / "slots").is_dir():
            for path in sorted((draft / "slots").iterdir()):
                if path.suffix != ".md" or path.stem not in known:
                    problems.append(f"slots/{path.name} is not a protocol slot (known: {sorted(known)})")
        return problems, pack

    @staticmethod
    def pack_overview(pack: Pack) -> Dict[str, Any]:
        sources = pack.slot_sources()
        return {
            "pack_id": pack.pack_id, "title": pack.title, "objective": pack.data.get("objective"),
            "definitions": pack.data.get("definitions"), "scope_rule": pack.data.get("scope_rule"),
            "closure_statements": pack.closure_statements, "closure_claim_key": pack.closure_claim_key,
            "research_directions": pack.data["research_directions"], "root_direction": pack.root_direction,
            "bounds": [{k: getattr(b, k) for k in ("name", "better", "initial", "initial_statement",
                                                   "initial_evidence")} for b in pack.bounds],
            "baseline": pack.baseline, "known_implications": pack.known_implications,
            "slot_overrides": sorted(name for name, source in sources.items() if source == "pack"),
        }

    def check_setup_draft(self: "Engine", job_id: str, token: str) -> Dict[str, Any]:
        self._authorize(job_id, token, kinds=("setup",))
        problems, pack = self._setup_problems(self.ws.setup_draft)
        result: Dict[str, Any] = {"valid": not problems, "problems": problems}
        if pack is not None:
            result["pack"] = self.pack_overview(pack)
        return result

    def submit_setup(self: "Engine", job_id: str, token: str, *, summary: str) -> Dict[str, Any]:
        job = self._authorize(job_id, token, kinds=("setup",))
        if job.submission:
            raise TransitionError("this setup job already submitted its draft")
        if not isinstance(summary, str) or not summary.strip():
            raise TransitionError("summarize the drafted pack for the user (choices made, open questions)")
        draft = self.ws.setup_draft
        problems, _ = self._setup_problems(draft)
        if problems:
            raise TransitionError(problems)
        dest = self.ws.setup_candidate(job_id)
        with self._transition("setup_submitted", actor=job.identity, job_id=job_id) as ctx:
            ctx.tx.mkdir(dest)
            files = [draft / name for name in DRAFT_FILES if (draft / name).is_file()]
            files += sorted((draft / "slots").glob("*.md")) if (draft / "slots").is_dir() else []
            for path in files:
                ctx.tx.write_text(dest / path.relative_to(draft), path.read_text(encoding="utf-8"))
            pack = load_pack(dest)
            config = self.config
            rendered = render_protocol(pack, {"workspace_path": str(self.ws.root),
                                              "workspace_note": config.get("workspace_note", ""), **config["limits"]})
            for rel, text in rendered.items():
                ctx.tx.write_text(dest / "preview" / rel, text)
            job = self.job(job_id)
            job.submission = {"summary": summary.strip(), "candidate": self.ws.rel(dest),
                              "pack_id": pack.pack_id, "title": pack.title}
            job.submitted_at = utc_now()
            self._save_job(ctx, job)
            config["setup"].update(state="review", candidate=job_id)
            config["setup"].pop("protocol_preview", None)
            ctx.tx.write_json(self.ws.campaign_json, config)
            ctx.freeze_dirs.append((self.ws.rel(dest), ()))
            ctx.data.update(candidate=self.ws.rel(dest), pack_id=pack.pack_id)
        return {"submitted": True, "candidate": self.ws.rel(dest),
                "note": "The draft is recorded for the user's review. Stop now."}

    def _setup_job_finished(self: "Engine", job: Job, actor: str) -> None:
        if not (job.submission and job.state == JOB_EXITED):
            return
        with self._transition("setup_job_processed", actor=actor, job_id=job.job_id) as ctx:
            job = self.job(job.job_id)
            job.state, job.processed_at = JOB_PROCESSED, utc_now()
            self._save_job(ctx, job)
        setup = self.config.get("setup") or {}
        if setup.get("auto_approve") and setup.get("state") == "review" and setup.get("candidate") == job.job_id:
            try:
                self.approve_setup(actor="engine")
            except TransitionError as exc:
                journal.append(self.ws.journal, "setup_auto_approve_failed", "engine", job_id=job.job_id,
                               errors=exc.errors)

    def setup_review(self: "Engine") -> Dict[str, Any]:
        config = self.config
        setup = config.get("setup")
        if not setup:
            raise TransitionError("this campaign was created from a pack; there is no setup to review")
        jobs = [j for j in self.store.all() if j.kind == "setup"]
        working = next((j for j in reversed(jobs) if j.state in (JOB_QUEUED, JOB_RUNNING)), None)
        result: Dict[str, Any] = {
            "state": setup["state"], "auto_approve": setup.get("auto_approve", False),
            "question": self.ws.question_md.read_text(encoding="utf-8"),
            "feedback": setup.get("feedback", []),
            "jobs": [{"job_id": j.job_id, "state": j.state, "outcome": j.outcome, "identity": j.identity}
                     for j in jobs],
            "working_job": {"job_id": working.job_id, "state": working.state, "identity": working.identity}
            if working else None,
        }
        current = setup.get("candidate") if setup["state"] in ("review", "approved") else None
        if setup["state"] == "drafting" and setup.get("feedback"):
            last = setup["feedback"][-1]
            old = next((f["candidate"] for f in reversed(setup["feedback"]) if f.get("candidate")), None)
            result["revision"] = {"feedback": last["text"], "requested_at": last["at"],
                                  "superseded_candidate": self.ws.rel(self.ws.setup_candidate(old)) if old else None}
        if current:
            job = self.job(current)
            dest = self.ws.setup_candidate(job.job_id)
            pack = load_pack(dest)
            notes = dest / "NOTES.md"
            refreshed = setup.get("protocol_preview") or {}
            preview = (self.ws.abs(refreshed["path"]) if refreshed.get("candidate") == current
                       else dest / "preview")
            result.update({
                "candidate": self.ws.rel(dest), "summary": (job.submission or {}).get("summary"),
                "notes": notes.read_text(encoding="utf-8") if notes.is_file() else None,
                "pack": self.pack_overview(pack),
                "preview": [self.ws.rel(preview / rel) for rel in PROTOCOL_FILES],
            })
        return result

    def approve_setup(self: "Engine", *, actor: str = "operator") -> Dict[str, Any]:
        config = self.config
        setup = config.get("setup")
        if not setup:
            raise TransitionError("this campaign was created from a pack; there is no setup to approve")
        if setup["state"] == "approved":
            raise TransitionError("the problem setup is already approved")
        if setup["state"] != "review" or not setup.get("candidate"):
            raise TransitionError("there is no submitted draft to approve yet")
        job = self.job(setup["candidate"])
        if job.state == JOB_RUNNING:
            raise TransitionError(f"the setup child {job.job_id} is still running; approve after it stops")
        candidate = self.ws.setup_candidate(job.job_id)
        problems, pack = self._setup_problems(candidate)
        if problems:
            raise TransitionError(problems)
        rendered = render_protocol(pack, {"workspace_path": str(self.ws.root),
                                          "workspace_note": config.get("workspace_note", ""), **config["limits"]})
        existing = [rel for rel in rendered if (self.ws.root / rel).exists()]
        if existing:
            raise TransitionError(f"{existing} already exist in the workspace")
        if self.ws.pack_copy.exists():
            shutil.rmtree(self.ws.pack_copy)
        pack.materialize(self.ws.pack_copy)
        try:
            with self._transition("setup_approved", actor=actor, pack=pack.pack_id, candidate=job.job_id) as ctx:
                self._refresh_contracts(ctx)
                for rel, text in rendered.items():
                    ctx.tx.write_text(self.ws.root / rel, text)
                index = self.ws.root / pack.references_index
                if not index.exists():
                    ctx.tx.write_text(index, references_index(pack, self.ws))
                ctx.tx.mkdir(self.ws.root / pack.context_dir)
                config = self.config
                config.update({"pack_id": pack.pack_id, "title": pack.title,
                               "closure_claim_key": pack.closure_claim_key})
                config["setup"].update(state="approved", approved_at=utc_now(), approved_by=actor)
                ctx.tx.write_json(self.ws.campaign_json, config)
                ctx.fixed_files.extend(list(rendered))
                ctx.fixed_files.extend(self.ws.rel(p) for p in sorted(self.ws.references.rglob("*")) if p.is_file())
        except BaseException:
            shutil.rmtree(self.ws.pack_copy, ignore_errors=True)
            raise
        return {"approved": True, "pack_id": pack.pack_id, "title": pack.title,
                "protocol_files": sorted(rendered), "problems_before_initialize": self.preflight()}

    def revise_setup(self: "Engine", feedback: str, *, actor: str = "operator") -> Job:
        setup = self.config.get("setup")
        if not setup:
            raise TransitionError("this campaign was created from a pack; there is no setup to revise")
        if setup["state"] == "approved":
            raise TransitionError("the problem setup is already approved; the protocol text is fixed")
        feedback = str(feedback).strip()
        if not feedback:
            raise TransitionError("state what the new draft must change")
        jobs = [j for j in self.store.all() if j.kind == "setup"]
        busy = [j.job_id for j in jobs if j.state in (JOB_QUEUED, JOB_RUNNING)]
        if busy:
            raise TransitionError(f"a setup child is already working ({busy[0]}); wait for its draft")
        stale = next((j for j in reversed(jobs) if j.state in (JOB_EXITED, JOB_BLOCKED) and not j.submission), None)
        with self._transition("setup_revision_requested", actor=actor, feedback=feedback) as ctx:
            config = self.config
            config["setup"]["feedback"].append({"at": utc_now(), "text": feedback,
                                                "candidate": config["setup"].get("candidate")})
            config["setup"].update(state="drafting", candidate=None)
            ctx.tx.write_json(self.ws.campaign_json, config)
            for job in jobs:
                if job.state == JOB_BLOCKED and job is not stale:
                    job.state = JOB_CANCELLED
                    self._save_job(ctx, job)
        return self._queue_setup(f"revise the problem pack: {feedback}", actor=actor, supersede=stale)
