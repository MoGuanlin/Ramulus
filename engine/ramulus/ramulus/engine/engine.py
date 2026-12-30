"""The Ramulus engine: the protocol's state machine and the only writer of control state."""

from __future__ import annotations

import os
import re
import shutil
import signal
import time
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Dict, Iterator, List, Optional, Tuple

from ..core import ids, journal
from ..core.jobs import Job, JobStore, new_job
from ..core.ledger import Ledger
from ..core.locking import campaign_lock
from ..core.nodes import Node, load_all, load_node
from ..core.registry import render_registry
from ..core.reports import parse_selector_report, render_check_report, render_selector_report
from ..core.schema import (CONSTRUCTION_KINDS, JOB_BLOCKED, JOB_CANCELLED, JOB_EXITED,
                           JOB_PROCESSED, JOB_QUEUED, JOB_ROLES, JOB_RUNNING, JOB_SUPERSEDED,
                           MAX_FAILED_REPAIR_ROUNDS, REGISTRY_WORDS, VERDICTS)
from ..core.selection import has_review_contract, selection_for
from ..core.util import read_json, sha256_bytes, utc_now, word_count
from ..core.validate import render_tree, run_validator, run_validator_subprocess
from ..core.workspace import Workspace, is_under
from ..protocol.pack import Pack, PackError, load_pack
from ..protocol.render import PROTOCOL_FILES, protocol_values, render_protocol, validate_limits
from . import cards
from .citations import Citations, citations_file, render_citations
from .config import DEFAULT_CONFIG, load_config, merged, save_config
from .contract import TreeView, termination_route, validate_contract
from .errors import AuthorizationError, IntegrityError, TransitionError
from .rehearsal import UNCHECKED_BODY, Rehearsal, check_texts, construction_texts, selector_texts
from .setup import SetupPhase
from .tx import Transaction

OWNED_GLOBS = ("exploration_tree/nodes/*.md", "artifacts/*/check/*", "artifacts/*/sources/*",
               "route_selection/S*/REPORT.md")
IDENTITY_NAMES = {"selector": "route_selector", "construction": "constructor",
                  "repair": "repair", "salvage": "salvage", "check": "checker", "setup": "problem_setup"}
CONTRACTS_SRC = Path(__file__).resolve().parents[1] / "contracts"
BLOCKING_OUTCOMES = ("capacity_blocked", "launch_error", "fatal_error")
EMPTY_BODY = "the report body (analysis, support, comparisons) must not be empty"


@dataclass
class TxContext:
    tx: Transaction
    event: str
    actor: str
    data: Dict[str, Any] = field(default_factory=dict)
    freeze_files: List[str] = field(default_factory=list)
    freeze_dirs: List[Tuple[str, Tuple[str, ...]]] = field(default_factory=list)
    fixed_files: List[str] = field(default_factory=list)
    warnings: List[str] = field(default_factory=list)
    skip_finalize: bool = False
    rehearsal: bool = False


def revision_file(node_id: str, revision: int) -> str:
    name = "CONSTRUCTION.md" if revision == 1 else f"CONSTRUCTION_R{revision}.md"
    return f"artifacts/{node_id}/{name}"


def check_file(node_id: str, revision: int) -> str:
    name = "INDEPENDENT_CHECK.md" if revision == 1 else f"INDEPENDENT_CHECK_R{revision}.md"
    return f"artifacts/{node_id}/check/{name}"


class Engine(SetupPhase, Citations, Rehearsal):
    def __init__(self, root: Path | str, *, actor: str = "root"):
        self.ws = Workspace(root)
        self.actor = actor
        self.store = JobStore(self.ws)
        self.ledger = Ledger(self.ws)

    @property
    def config(self) -> Dict[str, Any]:
        return load_config(self.ws)

    @property
    def pack(self) -> Pack:
        return load_pack(self.ws.pack_copy)

    @property
    def limits(self) -> Dict[str, int]:
        return dict(self.config["limits"])

    def nodes(self) -> Dict[str, Node]:
        return load_all(self.ws.nodes_dir)

    def node_state(self) -> Dict[str, Any]:
        return read_json(self.ws.node_state, {}) or {}

    def bounds(self) -> Dict[str, Any]:
        return read_json(self.ws.bounds_json, {}) or {}

    def job(self, job_id: str) -> Job:
        return self.store.load(job_id)

    def committed_job(self, job_id: str) -> Job:
        with campaign_lock(self.ws.lock):
            return self.job(job_id)

    def jobs(self) -> List[Job]:
        return self.store.all()

    def tree_view(self, nodes: Optional[Dict[str, Node]] = None) -> TreeView:
        nodes = nodes if nodes is not None else self.nodes()
        state = self.node_state()
        closed = {nid for nid, st in state.items() if st.get("closed_by")}
        reserved = set()
        for job_id in self.config.get("held_reports", []):
            contract = self._report_contract(self.job(job_id))
            for route in contract.get("candidate_routes", []):
                reserved.add((route.get("route_key"), route.get("claim_key")))
        return TreeView(ws=self.ws, nodes=nodes, directions=self.pack.directions,
                        closed=closed, reserved_keys=reserved)

    @classmethod
    def create(cls, root: Path | str, pack_dir: Path | str, *, workspace_note: str = "",
               references: Optional[Path | str] = None,
               overrides: Optional[Dict[str, Any]] = None) -> "Engine":
        ws = Workspace(root)
        if ws.is_initialized():
            raise TransitionError(f"{ws.root} is already a Ramulus campaign")
        pack = load_pack(pack_dir)
        config = merged(DEFAULT_CONFIG, overrides or {})
        try:
            limits = config["limits"]
            config["limits"] = validate_limits(limits["max_children"], limits["max_open_nodes"], limits["min_open_nodes"])
        except PackError as exc:
            raise TransitionError(str(exc)) from exc
        ws.root.mkdir(parents=True, exist_ok=True)
        rendered = render_protocol(pack, {"workspace_path": str(ws.root), "workspace_note": workspace_note,
                                          **config["limits"]})
        for rel, text in rendered.items():
            target = ws.root / rel
            if target.exists() and target.read_text(encoding="utf-8") != text:
                raise TransitionError(f"{rel} already exists with different content; use an empty directory")
        for rel, text in rendered.items():
            target = ws.root / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text, encoding="utf-8")
        if references is not None:
            src = Path(references).resolve()
            if not src.is_dir():
                raise TransitionError(f"references directory not found: {src}")
            if ws.references.exists():
                raise TransitionError("references/ already exists in the workspace")
            shutil.copytree(src, ws.references)
        for directory in (ws.nodes_dir, ws.route_selection, ws.artifacts, ws.jobs):
            directory.mkdir(parents=True, exist_ok=True)
        pack.materialize(ws.pack_copy)
        shutil.copytree(CONTRACTS_SRC, ws.contracts)
        config.update({
            "pack_id": pack.pack_id, "title": pack.title,
            "closure_claim_key": pack.closure_claim_key,
            "workspace_path": str(ws.root), "workspace_note": workspace_note, "created_at": utc_now(),
        })
        save_config(ws, config)
        engine = cls(ws.root, actor="operator")
        fixed = list(rendered)
        if ws.references.is_dir():
            fixed += [ws.rel(p) for p in sorted(ws.references.rglob("*")) if p.is_file()]
        engine.ledger.record(fixed, "fixed", "fixed input (RESEARCH_PROMPT.md Section 3)")
        journal.append(ws.journal, "campaign_created", "operator", pack=pack.pack_id,
                       workspace=str(ws.root), fixed_inputs=len(fixed), limits=config["limits"])
        return engine

    @staticmethod
    def _campaign_slots(config: Dict[str, Any], limits: Dict[str, int]) -> Dict[str, Any]:
        return {"workspace_path": config["workspace_path"], "workspace_note": config.get("workspace_note", ""),
                **limits}

    def _render_protocol(self, config: Dict[str, Any], limits: Dict[str, int]) -> Dict[str, str]:
        return render_protocol(self.pack, self._campaign_slots(config, limits))

    def protocol_values(self) -> Dict[str, str]:
        config = self.config
        return protocol_values(self.pack, self._campaign_slots(config, config["limits"]))

    def _refresh_contracts(self, ctx: TxContext) -> List[str]:
        changed = []
        for source in sorted(CONTRACTS_SRC.glob("*.md")):
            target = self.ws.contracts / source.name
            content = source.read_bytes()
            if not target.is_file() or target.read_bytes() != content:
                ctx.tx.write_bytes(target, content)
                changed.append(self.ws.rel(target))
            ctx.fixed_files.append(self.ws.rel(target))
        return changed

    def sync_protocol(self, *, actor: str = "operator", renew_queued: bool = False) -> Dict[str, Any]:
        if self.actor != "operator" or actor != "operator":
            raise AuthorizationError("only the operator may synchronize the protocol")
        with self._transition("protocol_synchronized", actor=actor) as ctx:
            config = self.config
            pending = self.store.pending()
            if renew_queued:
                if config.get("renew_on_unpause"):
                    raise TransitionError("assignments are already awaiting renewal on unpause")
                self._check_renewal(config, pending, JOB_QUEUED)
                for job in pending:
                    job.state, job.ended_at = JOB_CANCELLED, utc_now()
                    job.notes.append("Withdrawn before launch during protocol synchronization.")
                    self._save_job(ctx, job)
                config["renew_on_unpause"] = [job.job_id for job in pending]
                config["next_action"] = None
                ctx.tx.write_json(self.ws.campaign_json, config)
            elif pending:
                raise TransitionError(f"finish or cancel pending jobs before synchronizing: {[j.job_id for j in pending]}")
            setup = config.get("setup") or {}
            rendered: Dict[str, str] = {}
            if not setup or setup["state"] == "approved":
                rendered = self._render_protocol(config, config["limits"])
            elif setup.get("candidate"):
                problems, pack = self._setup_problems(self.ws.setup_candidate(setup["candidate"]))
                if problems:
                    raise TransitionError(problems)
                rendered = render_protocol(pack, self._campaign_slots(config, config["limits"]))
            changed = self._refresh_contracts(ctx)
            if not setup or setup["state"] == "approved":
                for rel, content in rendered.items():
                    target = self.ws.root / rel
                    if not target.is_file() or target.read_text(encoding="utf-8") != content:
                        ctx.tx.write_text(target, content)
                        changed.append(rel)
                    ctx.fixed_files.append(rel)
            preview = None
            if rendered and setup.get("candidate"):
                digest = sha256_bytes("".join(
                    f"{rel}\0{content}\0" for rel, content in sorted(rendered.items())
                ).encode("utf-8"))
                preview = self.ws.setup / "previews" / setup["candidate"] / digest
                for rel, content in rendered.items():
                    target = preview / rel
                    if not target.is_file() or target.read_text(encoding="utf-8") != content:
                        ctx.tx.write_text(target, content)
                        changed.append(self.ws.rel(target))
                ctx.freeze_dirs.append((self.ws.rel(preview), ()))
                pointer = {"candidate": setup["candidate"], "path": self.ws.rel(preview)}
                if setup.get("protocol_preview") != pointer:
                    setup["protocol_preview"] = pointer
                    ctx.tx.write_json(self.ws.campaign_json, config)
            result = {"updated_files": changed, "setup_state": setup.get("state"),
                      "preview": self.ws.rel(preview) if preview else None}
            if renew_queued:
                result["renew_on_unpause"] = config["renew_on_unpause"]
            ctx.data.update(result)
        return result

    def _check_renewal(self, config: Dict[str, Any], jobs: List[Job], expected: str) -> None:
        if not config["initialized"] or config["closed"] or not config["paused"]:
            raise TransitionError("renewal requires a paused, initialized, unfinished campaign")
        if not jobs or config["held_reports"] or len({j.target for j in jobs}) != len(jobs):
            raise TransitionError("renewal needs distinct frontier assignments and no held reports")
        phases = {"selector": "selecting", "construction": "constructing", "check": "checking",
                  "repair": "repairing", "salvage": "salvaging"}
        nodes, state = self.nodes(), self.node_state()
        for job in jobs:
            if (job.state != expected or job.launched_at or job.attempts or job.submission is not None
                    or job.submitted_at or job.superseded_by or self.ws.job_home(job.job_id).exists()
                    or not job.deliverable or self.ws.abs(job.deliverable).exists()):
                raise TransitionError(f"{job.job_id} is not an untouched {expected} assignment")
            node, entry = nodes.get(job.target), state.get(job.target, {})
            if (not node or not node.is_open or job.kind not in phases
                    or entry.get("phase") != phases[job.kind]):
                raise TransitionError(f"{job.job_id} does not match an open frontier task")
            if job.kind == "selector":
                current = entry.get("selector_job")
            else:
                rev = self._revision(entry, job.revision)
                current = rev.get("check_job" if job.kind == "check" else "job")
            if current != job.job_id:
                raise TransitionError(f"{job.job_id} is no longer the assignment for {job.target}")
            if job.kind in ("selector", "construction") and any(
                    any(self.ws.abs(path).iterdir()) for path in job.writable):
                raise TransitionError(f"{job.job_id} already has files in its output directory")

    def set_limits(self, *, max_children: Optional[int] = None, max_open_nodes: Optional[int] = None,
                   min_open_nodes: Optional[int] = None, actor: str = "operator") -> Dict[str, int]:
        config = self.config
        if config.get("closed"):
            raise TransitionError("the campaign is closed")
        current = dict(config["limits"])
        try:
            limits = validate_limits(current["max_children"] if max_children is None else max_children,
                                     current["max_open_nodes"] if max_open_nodes is None else max_open_nodes,
                                     current["min_open_nodes"] if min_open_nodes is None else min_open_nodes)
        except PackError as exc:
            raise TransitionError(str(exc)) from exc
        open_count = sum(1 for n in self.nodes().values() if n.is_open)
        if limits["max_open_nodes"] < open_count:
            raise TransitionError(f"{open_count} frontier nodes are open; the open-node cap cannot be lower")
        if limits == current:
            return limits
        protocol = self._fixed_protocol_files()
        drift = sorted(self.protocol_drift())
        if drift:
            raise TransitionError(f"the protocol files {drift} no longer match their rendering; adopt the "
                                  "revised protocol text first (ramulus protocol --adopt)")
        with self._transition("limits_changed", actor=actor, old=current, new=limits) as ctx:
            if protocol:
                rendered = self._render_protocol(config, limits)
                for rel in protocol:
                    ctx.tx.write_text(self.ws.root / rel, rendered[rel])
                ctx.fixed_files.extend(protocol)
            config = self.config
            config["limits"] = limits
            ctx.tx.write_json(self.ws.campaign_json, config)
            self._maybe_requeue_root_selection(ctx)
        return limits

    def _fixed_protocol_files(self) -> List[str]:
        return [rel for rel in PROTOCOL_FILES if self.ledger.kind_of(rel) == "fixed"]

    def protocol_drift(self) -> Dict[str, str]:
        protocol = self._fixed_protocol_files()
        if not protocol:
            return {}
        config = self.config
        rendered = self._render_protocol(config, config["limits"])
        return {rel: rendered[rel] for rel in protocol
                if (self.ws.root / rel).read_text(encoding="utf-8") != rendered[rel]}

    def adopt_progress_rules(self, problem: str) -> bool:
        if self.actor != "operator":
            raise AuthorizationError("only the operator may revise progress rules")
        with campaign_lock(self.ws.lock):
            config = self.config
            if not config["paused"] or config["closed"] or config.get("setup"):
                raise TransitionError("requires a paused, unfinished campaign created from a pack")
            if any(job.is_active for job in self.jobs()):
                raise TransitionError("wait for running children to finish")
            if self.protocol_drift():
                raise TransitionError("resolve existing protocol differences first")
            slot = self.ws.pack_copy / "slots" / "objective_and_closure.md"
            old = slot.read_text(encoding="utf-8")
            section = re.compile(r"^### Recording progress[ \t]*\n.*?(?=^#{1,3} |\Z)", re.M | re.S)
            before, after = section.split(old), section.split(problem)
            if len(before) != 2 or before != after:
                raise TransitionError("only the single '### Recording progress' subsection may change")
            if problem == old:
                return False
            with self._transition("progress_rules_adopted", actor="operator",
                                  old_digest=sha256_bytes(old.encode()),
                                  new_digest=sha256_bytes(problem.encode())) as ctx:
                ctx.tx.write_text(slot, problem)
                changes = self.protocol_drift()
                if set(changes) != {"RESEARCH_PROMPT.md"}:
                    raise TransitionError("expected a change to the research prompt alone")
                ctx.tx.write_text(self.ws.research_prompt, changes["RESEARCH_PROMPT.md"])
                ctx.fixed_files.extend([self.ws.rel(slot), "RESEARCH_PROMPT.md"])
            return True

    def adopt_protocol(self, *, actor: str = "operator") -> List[str]:
        config = self.config
        if config.get("closed"):
            raise TransitionError("the campaign is closed")
        if not self._fixed_protocol_files():
            raise TransitionError("the protocol files are not rendered yet (the problem setup is not approved)")
        if not config.get("paused"):
            raise TransitionError("pause the campaign before adopting revised protocol text")
        drift = self.protocol_drift()
        if not drift:
            return []
        changed = sorted(drift)
        digests = {rel: {"from": sha256_bytes((self.ws.root / rel).read_bytes()),
                         "to": sha256_bytes(drift[rel].encode("utf-8"))} for rel in changed}
        with self._transition("protocol_adopted", actor=actor, files=digests) as ctx:
            for rel in changed:
                ctx.tx.write_text(self.ws.root / rel, drift[rel])
            ctx.fixed_files.extend(changed)
            self._refresh_contracts(ctx)
        return changed

    def preflight(self) -> List[str]:
        state = self.setup_state()
        if state not in (None, "approved"):
            return [f"the problem setup is not approved yet (state: {state})"]
        problems = []
        pack = self.pack
        if not (self.ws.root / pack.references_index).is_file():
            problems.append(f"missing references index {pack.references_index}")
        for item in pack.baseline:
            if not self._baseline_files(item):
                problems.append(f"baseline paper {item['dir']}/ has no Markdown transcription")
        if not self.ws.verify_tree.is_file():
            problems.append("missing exploration_tree/verify_tree.py")
        return problems

    def _baseline_files(self, item: Dict[str, str]) -> List[str]:
        directory = self.ws.root / item["dir"]
        if not directory.is_dir():
            return []
        return [self.ws.rel(p) for p in sorted(directory.rglob("*.md")) if p.is_file()]

    def initialize(self) -> Dict[str, Any]:
        with campaign_lock(self.ws.lock):
            config = self.config
            if config.get("initialized"):
                raise TransitionError("the campaign is already initialized; resume instead")
            self._require_setup_approved()
            problems = self.preflight()
            if problems:
                raise TransitionError(problems)
            pack = self.pack
            baseline_files = {item["key"]: self._baseline_files(item) for item in pack.baseline}
            bounds = {}
            for spec in pack.bounds:
                evidence = spec.initial_evidence
                if evidence.startswith("baseline:"):
                    evidence = baseline_files[evidence.split(":", 1)[1]][0]
                bounds[spec.name] = {"name": spec.name, "value": spec.initial,
                                     "statement": spec.initial_statement,
                                     "evidence_path": evidence, "node_id": None,
                                     "updated_at": utc_now()}
            with self._transition("campaign_initialized", actor=self.actor) as ctx:
                root = cards.root_card(pack, baseline_files, list(bounds.values()))
                ctx.tx.write_text(self.ws.node_path("N0000"), root.render())
                ctx.tx.write_json(self.ws.bounds_json, bounds)
                ctx.tx.write_json(self.ws.node_state, {})
                ids.bump_past(self.ws, "node", "N0000")
                config["initialized"] = True
                ctx.tx.write_json(self.ws.campaign_json, config)
            first = self._queue_selector("N0000", "initial investigation (Section 9, startup step 5)",
                                         actor="engine")
            return {"initialized": True, "first_selector_job": first.job_id}

    @contextmanager
    def _transition(self, event: str, *, actor: str, **data: Any) -> Iterator[TxContext]:
        with campaign_lock(self.ws.lock):
            self._integrity_gate()
            ctx = TxContext(tx=Transaction(), event=event, actor=actor, data=dict(data))
            self.ledger.reload()
            try:
                yield ctx
                if not ctx.skip_finalize and self.config.get("initialized"):
                    self._finalize(ctx)
                self._commit_ledger(ctx)
            except BaseException:
                ctx.tx.rollback()
                self.ledger.reload()
                raise
            journal.append(self.ws.journal, event, actor, **ctx.data)

    @contextmanager
    def _scratch(self, *, rehearsal: bool = False) -> Iterator[TxContext]:
        with campaign_lock(self.ws.lock):
            ctx = TxContext(tx=Transaction(), event="rehearsal", actor="engine", rehearsal=rehearsal)
            ctx.tx.keep(self.ws.counters)
            ctx.tx.keep(self.ws.identities)
            try:
                yield ctx
            finally:
                ctx.tx.rollback()

    def _finalize(self, ctx: TxContext) -> None:
        nodes = self.nodes()
        registry = self._render_registry(nodes)
        ctx.tx.write_text(self.ws.registry, registry)
        if word_count(registry) > REGISTRY_WORDS:
            ctx.warnings.append(f"registry exceeds about {REGISTRY_WORDS} words")
        initializing = set(nodes) <= {"N0000"}
        spare = 0
        if ctx.rehearsal:
            spare = max(0, sum(1 for n in nodes.values() if n.is_open) - self.limits["max_open_nodes"])
        errors = run_validator(self.ws, initializing, open_allowance=spare)
        if errors:
            raise TransitionError([f"verify_tree: {e}" for e in errors])
        ctx.tx.write_text(self.ws.tree_md, render_tree(self.ws))

    def _commit_ledger(self, ctx: TxContext) -> None:
        nodes = self.nodes()
        control, frozen = [], []
        for node_id, node in nodes.items():
            rel = self.ws.rel(self.ws.node_path(node_id))
            (frozen if node.get("status") == "COMPLETED" else control).append(rel)
        for rel in (self.ws.rel(self.ws.registry), self.ws.rel(self.ws.tree_md)):
            if (self.ws.root / rel).is_file():
                control.append(rel)
        known = self.ledger.entries
        self.ledger.record([r for r in control if known.get(r, {}).get("kind") != "frozen"], "control",
                           "engine control state")
        self.ledger.record([r for r in frozen if known.get(r, {}).get("kind") != "frozen"], "frozen",
                           "completed node card (immutable)")
        if ctx.fixed_files:
            self.ledger.set_fixed(sorted(set(ctx.fixed_files)), ctx.event)
        if ctx.freeze_files:
            self.ledger.record(sorted(set(ctx.freeze_files)), "frozen", ctx.event)
        for rel_dir, exclude in ctx.freeze_dirs:
            self.ledger.freeze_tree(rel_dir, ctx.event, exclude=exclude)

    def _integrity_gate(self) -> List[Dict[str, Any]]:
        if not self.ws.ledger_json.exists():
            return []
        self.ledger.reload()
        violations = self.ledger.audit(OWNED_GLOBS)
        if not violations:
            return []
        actions = []
        auto = self.config.get("integrity", {}).get("auto_restore", True)
        quarantine = self.ws.state / "quarantine" / time.strftime("%Y%m%dT%H%M%S")
        for violation in violations:
            action = self.ledger.restore(violation, quarantine) if auto else "not restored (auto_restore off)"
            actions.append({**violation.as_dict(), "action": action})
        running = [j.job_id for j in self.store.all() if j.state == JOB_RUNNING]
        journal.append(self.ws.journal, "integrity_violation", "engine", violations=actions,
                       running_jobs=running)
        for job_id in running:
            job = self.job(job_id)
            job.violations.append({"at": utc_now(), "violations": actions})
            self.store.save(job)
        if not auto:
            raise IntegrityError(f"protected files changed outside the engine: {actions}")
        return actions

    def _new_job(self, ctx: TxContext, *, kind: str, target: str, reason: str,
                 revision: Optional[int] = None, selector_id: Optional[str] = None,
                 deliverable: Optional[str] = None, writable: Optional[List[str]] = None,
                 supersedes: Optional[str] = None) -> Job:
        job_id = ids.allocate(self.ws, "job")
        identity = ids.issue_identity(self.ws, IDENTITY_NAMES[kind], job_id)
        role = JOB_ROLES[kind]
        config = self.config["codex"]
        job = new_job(job_id, kind, identity, target, revision=revision, selector_id=selector_id,
                      deliverable=deliverable, writable=list(writable or []), reason=reason,
                      supersedes=supersedes, model=config["models"].get(role),
                      effort=config["efforts"].get(role))
        if kind == "selector" and has_review_contract(self.ws):
            selection = selection_for(self.ws, self.nodes(), target)
            job.selection_mode, job.route_position = selection.mode, selection.position
        ctx.tx.mkdir(self.ws.job_dir(job_id))
        ctx.tx.write_json(self.store.path(job_id), job.to_dict())
        ctx.data.setdefault("jobs_created", []).append(job_id)
        return job

    def _save_job(self, ctx: TxContext, job: Job) -> None:
        ctx.tx.write_json(self.store.path(job.job_id), job.to_dict())

    def _queue_selector(self, target: str, reason: str, *, actor: str) -> Job:
        with self._transition("selector_queued", actor=actor, target=target, reason=reason) as ctx:
            if self.config.get("renew_on_unpause"):
                raise TransitionError("unpause to renew the withdrawn assignments first")
            return self._queue_selector_in(ctx, target, reason)

    def _reserve_selector(self, ctx: TxContext) -> str:
        selector_id = ids.allocate(self.ws, "selector")
        sel_dir = self.ws.selector_dir(selector_id)
        if sel_dir.exists():
            raise TransitionError(f"{selector_id} directory already exists; selector reports are never overwritten")
        ctx.tx.mkdir(sel_dir)
        return selector_id

    def _queue_selector_in(self, ctx: TxContext, target: str, reason: str) -> Job:
        selector_id = self._reserve_selector(ctx)
        job = self._new_job(ctx, kind="selector", target=target, reason=reason, selector_id=selector_id,
                            deliverable=self.ws.rel(self.ws.report_path(selector_id)),
                            writable=[self.ws.rel(self.ws.selector_dir(selector_id))])
        if target != "N0000":
            state = self.node_state()
            state.setdefault(target, {})["phase"] = "selecting"
            state[target]["selector_job"] = job.job_id
            ctx.tx.write_json(self.ws.node_state, state)
        ctx.data.update(target=target, selector_id=selector_id, job_id=job.job_id)
        return job

    def _pending_selector_for(self, target: str) -> Optional[Job]:
        for job in self.store.all():
            if job.kind == "selector" and job.target == target and job.is_pending:
                return job
        return None

    def launch_selector(self, target: str, reason: str, *, actor: str = "root") -> Job:
        self._require_active_campaign()
        if not isinstance(reason, str) or not reason.strip():
            raise TransitionError("state why this selection is needed (scheduling reason)")
        nodes = self.nodes()
        if target not in nodes:
            raise TransitionError(f"unknown node {target}")
        pending = self._pending_selector_for(target)
        if target == "N0000":
            if pending:
                raise TransitionError(f"an N0000 selector is already pending ({pending.job_id}); at most one runs at a time")
            open_count = sum(1 for n in nodes.values() if n.is_open)
            if open_count >= self.limits["max_open_nodes"] or self.config.get("held_reports"):
                raise TransitionError("no free frontier slot; a new root-level route may be sought only when a frontier slot is free")
        else:
            node = nodes[target]
            if not node.is_open:
                raise TransitionError(f"{target} is not open; a selector targets an open node needing a control decision, or N0000")
            if node.get("credibility") != "CREDIBLE":
                raise TransitionError(f"{target} has no CREDIBLE result yet; route selection follows credible evidence (Section 8)")
            if pending:
                raise TransitionError(f"a selector for {target} is already pending ({pending.job_id})")
        return self._queue_selector(target, reason.strip(), actor=actor)

    def _validate_selector_contract(self, job: Job, contract: Any) -> Tuple[List[str], List[str]]:
        return validate_contract(self.tree_view(), contract, selector_id=job.selector_id, target=job.target,
                                 review_fields=job.selection_mode is not None)

    def check_selector_report(self, job_id: str, token: str, contract: Dict[str, Any],
                              body: Optional[str] = None) -> Dict[str, Any]:
        job = self._authorize(job_id, token, kinds=("selector",))
        if job.submission:
            raise TransitionError("this selection assignment already submitted its report; reports are never overwritten")
        errors, warnings = self._validate_selector_contract(job, contract)
        if body is not None and (not isinstance(body, str) or not body.strip()):
            errors.append(EMPTY_BODY)
        if not errors:
            with self._scratch() as ctx:
                self._stage_selector_report(ctx, job, contract, UNCHECKED_BODY if body is None else body, warnings)
                errors = self._rehearse(ctx, job_id, selector_texts(contract, body))
        return {"valid": not errors, "errors": errors, "warnings": warnings}

    def submit_selector_report(self, job_id: str, token: str, contract: Dict[str, Any],
                               body: str) -> Dict[str, Any]:
        job = self._authorize(job_id, token, kinds=("selector",))
        if job.submission:
            raise TransitionError("this selection assignment already submitted its report; reports are never overwritten")
        if not isinstance(body, str) or not body.strip():
            raise TransitionError(EMPTY_BODY)
        with self._transition("selector_report_submitted", actor=job.identity, job_id=job_id,
                              selector_id=job.selector_id, target=job.target) as ctx:
            errors, warnings = self._validate_selector_contract(job, contract)
            if errors:
                raise TransitionError(errors)
            self._stage_selector_report(ctx, job, contract, body, warnings)
            errors = self._rehearse(ctx, job_id, selector_texts(contract, body))
            if errors:
                raise TransitionError(errors)
            ctx.freeze_dirs.append((self.ws.rel(self.ws.selector_dir(job.selector_id)), ()))
            ctx.data.update(decision=job.submission["decision"], warnings=warnings)
        return {"submitted": True, "report_path": job.submission["report_path"], "warnings": warnings,
                "next": "Your assignment is complete. Stop now; do not continue working or edit files."}

    def _stage_selector_report(self, ctx: TxContext, job: Job, contract: Dict[str, Any], body: str,
                               warnings: List[str]) -> None:
        report = self.ws.report_path(job.selector_id)
        if report.exists():
            quarantine = self.ws.state / "quarantine" / f"{job.selector_id}_REPORT.md.handwritten"
            ctx.tx.mkdir(quarantine.parent)
            ctx.tx.write_bytes(quarantine, report.read_bytes())
            ctx.warnings.append("a hand-written REPORT.md was moved to quarantine; the engine writes REPORT.md")
        ctx.tx.write_text(report, render_selector_report(contract, body))
        rec = contract["control_recommendations"][0]
        job.submission = {"report_path": self.ws.rel(report), "decision": rec["decision"],
                          "routes": [r["route_key"] for r in contract["candidate_routes"]],
                          "warnings": warnings}
        job.submitted_at = utc_now()
        self._save_job(ctx, job)

    def _report_contract(self, job: Job) -> Dict[str, Any]:
        path = self.ws.report_path(job.selector_id)
        return parse_selector_report(path.read_text(encoding="utf-8"))

    def submit_construction(self, job_id: str, token: str, *, evidence_paths: List[str],
                            proposed_verdict: str, summary: str, revision_kind: Optional[str] = None,
                            objections_addressed: Optional[List[Dict[str, str]]] = None,
                            external_sources: Optional[List[Dict[str, Any]]] = None) -> Dict[str, Any]:
        job = self._authorize(job_id, token, kinds=CONSTRUCTION_KINDS)
        if job.submission:
            raise TransitionError("this assignment already submitted; earlier revisions are never edited")
        node_id, revision = job.target, job.revision
        expected = revision_file(node_id, revision)
        errors: List[str] = []
        kind = revision_kind or job.kind
        if job.kind == "construction" and kind != "construction":
            errors.append("a first construction is submitted with revision_kind construction")
        if job.kind == "repair" and kind not in ("repair", "salvage"):
            errors.append("a repair assignment submits a repair revision, or a salvage revision when an objection cannot be met without changing the claim's statement or mechanism")
        if job.kind == "salvage" and kind != "salvage":
            errors.append("this round must be a salvage revision (Section 7)")
        if proposed_verdict not in VERDICTS:
            errors.append(f"proposed_verdict must be one of {list(VERDICTS)}")
        if kind == "salvage" and proposed_verdict == "PROVED":
            errors.append("a salvage revision sets mathematical_verdict to UNRESOLVED or REFUTED")
        if not isinstance(summary, str) or not summary.strip():
            errors.append("summary must state the result in a few sentences")
        path = self.ws.root / expected
        if not path.is_file() or not path.read_text(encoding="utf-8", errors="replace").strip():
            errors.append(f"write the revision file {expected} before submitting")
        evidence = list(dict.fromkeys([expected] + list(evidence_paths or [])))
        for rel in evidence:
            try:
                abs_path = self.ws.abs(rel)
            except ValueError:
                errors.append(f"evidence path leaves the workspace: {rel}")
                continue
            if not is_under(rel, f"artifacts/{node_id}") or is_under(rel, f"artifacts/{node_id}/check"):
                errors.append(f"evidence must lie in artifacts/{node_id}/ outside check/: {rel}")
            elif not abs_path.is_file():
                errors.append(f"evidence file not found: {rel}")
        source_errors, sources = self._external_source_errors(node_id, external_sources)
        errors += source_errors
        citations_rel = citations_file(node_id, revision) if sources else None
        if citations_rel:
            evidence = list(dict.fromkeys(evidence + [citations_rel]
                                          + [p for s in sources for p in (s["copy_path"], s["transcription_path"])]))
        if revision > 1:
            state = self.node_state().get(node_id, {})
            check_paths = [r["check_path"] for r in state.get("revisions", []) if r.get("check_path")]
            addressed = objections_addressed or []
            if not addressed:
                errors.append("a repair or salvage revision must state which objection each change answers (objections_addressed)")
            head = path.read_text(encoding="utf-8", errors="replace")[:6000] if path.is_file() else ""
            for item in addressed:
                if not isinstance(item, dict) or not all(isinstance(item.get(k), str) and item[k].strip()
                                                         for k in ("check_report", "objection", "change")):
                    errors.append("objections_addressed entries need check_report, objection, and change")
                elif item["check_report"] not in check_paths:
                    errors.append(f"{item['check_report']} is not a check report of {node_id}")
            for check_path in check_paths:
                if Path(check_path).name not in head:
                    errors.append(f"the top of {expected} must state which objection of {check_path} each change answers")
        if errors:
            raise TransitionError(errors)
        with self._transition("construction_submitted", actor=job.identity, job_id=job_id,
                              node_id=node_id, revision=revision) as ctx:
            if citations_rel:
                target = self.ws.root / citations_rel
                if target.exists():
                    raise TransitionError(f"{citations_rel} already exists; citation lists are never overwritten")
                ctx.tx.mkdir(target.parent)
                ctx.tx.write_text(target, render_citations(node_id, revision, sources))
            job.submission = {"revision_path": expected, "evidence_paths": evidence,
                              "proposed_verdict": proposed_verdict, "summary": summary.strip(),
                              "revision_kind": kind, "objections_addressed": objections_addressed or [],
                              "external_sources": sources, "citations_path": citations_rel}
            job.submitted_at = utc_now()
            self._save_job(ctx, job)
            errors = self._rehearse(ctx, job_id, construction_texts(summary, external_sources))
            if errors:
                raise TransitionError(errors)
            ctx.freeze_dirs.append((f"artifacts/{node_id}", (f"artifacts/{node_id}/check",)))
            ctx.data.update(proposed_verdict=proposed_verdict, revision_kind=kind,
                            external_sources=[s["copy_path"] for s in sources])
        return {"submitted": True, "revision_path": expected, "evidence_paths": evidence,
                "next": "Your assignment is complete. Stop now; your files are frozen and will be checked independently."}

    def submit_check(self, job_id: str, token: str, *, recommendation: str, body: str,
                     accepted_conclusions: List[str], scope: str, contribution: str,
                     remaining_obligations: List[str], objections: Optional[List[str]] = None,
                     established_bounds: Optional[List[Dict[str, str]]] = None,
                     claim_change_required: bool = False,
                     source_checks: Optional[List[Dict[str, str]]] = None) -> Dict[str, Any]:
        job = self._authorize(job_id, token, kinds=("check",))
        if job.submission:
            raise TransitionError("this check already submitted; check reports are never edited")
        errors: List[str] = []
        if recommendation not in ("CREDIBLE", "NOT_CREDIBLE"):
            errors.append("recommendation must be exactly CREDIBLE or NOT_CREDIBLE")
        if not isinstance(body, str) or not body.strip():
            errors.append("the report body (the refutation-first examination) must not be empty")
        for name, value in (("scope", scope), ("contribution", contribution)):
            if not isinstance(value, str) or not value.strip():
                errors.append(f"{name} must be stated (Section 7: the report identifies scope and actual contribution)")
        if not isinstance(accepted_conclusions, list) or not isinstance(remaining_obligations, list):
            errors.append("accepted_conclusions and remaining_obligations must be lists")
        if recommendation == "CREDIBLE" and not accepted_conclusions:
            errors.append("a CREDIBLE recommendation identifies the exact accepted conclusions")
        if recommendation == "NOT_CREDIBLE" and not objections:
            errors.append("a NOT_CREDIBLE recommendation lists the objections the repair must answer")
        bounds = established_bounds or []
        pack = self.pack
        for item in bounds:
            if not isinstance(item, dict) or item.get("name") not in [b.name for b in pack.bounds] \
                    or not str(item.get("value", "")).strip() or not str(item.get("statement", "")).strip():
                errors.append(f"established_bounds entries need name (one of {[b.name for b in pack.bounds]}), value, statement")
        if bounds and recommendation != "CREDIBLE":
            errors.append("only a CREDIBLE check can establish a bound")
        state = self.node_state().get(job.target, {})
        rev = self._revision(state, job.revision)
        source_errors, checked_sources = self._source_check_errors(rev, recommendation, source_checks)
        errors += source_errors
        if errors:
            raise TransitionError(errors)
        report_rel = check_file(job.target, job.revision)
        with self._transition("check_submitted", actor=job.identity, job_id=job_id,
                              node_id=job.target, revision=job.revision,
                              recommendation=recommendation) as ctx:
            meta = {"node_id": job.target, "checker": job.identity, "constructor": rev["identity"],
                    "construction_path": rev["path"], "recommendation": recommendation}
            summary = ["", "## Structured summary (recorded by the engine from the submission)", "",
                       f"Recommendation: **{recommendation}**.", "",
                       "Accepted conclusions:", *(f"- {c}" for c in accepted_conclusions or ["none"]), "",
                       f"Scope: {scope.strip()}", "", f"Contribution relative to cited prior work: {contribution.strip()}", "",
                       "Remaining obligations:", *(f"- {o}" for o in remaining_obligations or ["none"])]
            if objections:
                summary += ["", "Objections:", *(f"- {o}" for o in objections)]
            if bounds:
                summary += ["", "Established bounds:", *(f"- {b['name']} = {b['value']}: {b['statement']}" for b in bounds)]
            if checked_sources:
                cited = {s["id"]: s for s in rev.get("external_sources") or []}
                summary += ["", "External sources cited directly (RESEARCH_PROMPT.md, Section 2):",
                            *(f"- {c['source_id']} ({cited[c['source_id']]['reference']['authors']}, "
                              f"*{cited[c['source_id']]['reference']['title']}*): {c['verdict']}. {c['note']}"
                              for c in checked_sources)]
            if claim_change_required:
                summary += ["", "The checker judges that the objections cannot be met without changing the claim's statement or mechanism."]
            ctx.tx.mkdir(self.ws.check_dir(job.target))
            target = self.ws.root / report_rel
            if target.exists():
                raise TransitionError(f"{report_rel} already exists; check reports are never overwritten")
            ctx.tx.write_text(target, render_check_report(meta, body.strip() + "\n" + "\n".join(summary)))
            job.submission = {"report_path": report_rel, "recommendation": recommendation,
                              "accepted_conclusions": accepted_conclusions, "scope": scope,
                              "contribution": contribution, "remaining_obligations": remaining_obligations,
                              "objections": objections or [], "established_bounds": bounds,
                              "claim_change_required": bool(claim_change_required),
                              "source_checks": checked_sources}
            job.submitted_at = utc_now()
            self._save_job(ctx, job)
            errors = self._rehearse(ctx, job_id, check_texts(
                body, accepted_conclusions=accepted_conclusions, scope=scope, contribution=contribution,
                remaining_obligations=remaining_obligations, objections=objections or [],
                established_bounds=bounds, source_checks=source_checks or []))
            if errors:
                raise TransitionError(errors)
            ctx.freeze_files.append(report_rel)
        return {"submitted": True, "report_path": report_rel,
                "next": "Your assignment is complete. Stop now."}

    def process_job(self, job_id: str, *, actor: str = "root") -> Dict[str, Any]:
        job = self.job(job_id)
        if job.state == JOB_PROCESSED:
            raise TransitionError(f"{job_id} was already processed")
        if job.state not in (JOB_RUNNING, JOB_EXITED):
            raise TransitionError(f"{job_id} is {job.state}; only a returned result can be processed")
        if not job.submission:
            raise TransitionError(f"{job_id} has no persisted submission; assign the same task to a fresh child with reassign_job")
        if job.kind == "setup":
            raise TransitionError(f"{job_id} drafted the problem pack; the user reviews it (ramulus review)")
        if job.kind == "selector":
            return self._process_selector(job, actor)
        if job.kind in CONSTRUCTION_KINDS:
            return self._process_construction(job, actor)
        return self._process_check(job, actor)

    def _apply_result(self, ctx: TxContext, job: Job) -> Dict[str, Any]:
        if job.kind == "selector":
            return self._apply_selector_report(ctx, job, self._report_contract(job))
        if job.kind in CONSTRUCTION_KINDS:
            return self._record_construction(ctx, job)
        return self._record_check(ctx, job)

    def _process_selector(self, job: Job, actor: str) -> Dict[str, Any]:
        contract = self._report_contract(job)
        rec = contract["control_recommendations"][0]
        target = job.target
        errors, _ = self._validate_selector_contract(job, contract)
        if errors:
            with self._transition("selector_report_stale", actor=actor, job_id=job.job_id, errors=errors) as ctx:
                job.state, job.processed_at = JOB_PROCESSED, utc_now()
                job.result = {"applied": False, "errors": errors}
                self._save_job(ctx, job)
                follow = None
                target_node = self.nodes().get(target)
                if self.config.get("closed"):
                    pass
                elif target != "N0000" and target_node is not None and target_node.is_open:
                    follow = self._queue_selector_in(
                        ctx, target, f"{job.selector_id} could not be applied to the current tree").job_id
                else:
                    follow = self._maybe_requeue_root_selection(ctx)
            return {"applied": False, "errors": errors, "follow_up_selector": follow}

        with self._transition("selector_report_applied", actor=actor, job_id=job.job_id,
                              selector_id=job.selector_id, target=target,
                              decision=rec["decision"]) as ctx:
            result = self._apply_selector_report(ctx, job, contract)
            ctx.data.update(result=result)
        return result

    def _apply_selector_report(self, ctx: TxContext, job: Job, contract: Dict[str, Any]) -> Dict[str, Any]:
        report_rel = job.submission["report_path"]
        rec = contract["control_recommendations"][0]
        routes = contract["candidate_routes"]
        target = job.target
        result: Dict[str, Any] = {"applied": True, "decision": rec["decision"], "target": target}
        nodes = self.nodes()
        config = self.config
        if target == "N0000":
            if rec["decision"] == "TERMINATE":
                result["route"], result["termination_kind"] = None, rec["termination_kind"]
            elif sum(1 for n in nodes.values() if n.is_open) >= self.limits["max_open_nodes"] and not ctx.rehearsal:
                config["held_reports"] = list(config.get("held_reports", [])) + [job.job_id]
                ctx.tx.write_json(self.ws.campaign_json, config)
                result["held"] = True
            else:
                result["created"] = self._create_route_node(ctx, routes[0], report_rel, "N0000", "EXPAND")
        else:
            self._complete_node(ctx, nodes[target], rec, contract, report_rel, job.selector_id)
            if rec["decision"] in ("EXPAND", "BACKTRACK"):
                parent = target if rec["decision"] == "EXPAND" else rec["backtrack_to"]
                result["created"] = self._create_route_node(ctx, routes[0], report_rel, parent, rec["decision"])
            else:
                result["closed_route"] = rec["closed_ancestors"]
        job.state, job.processed_at, job.result = JOB_PROCESSED, utc_now(), result
        self._save_job(ctx, job)
        self._clear_next_action(ctx)
        self._apply_held_reports(ctx)
        result["follow_up_selector"] = self._maybe_requeue_root_selection(ctx)
        return result

    def _complete_node(self, ctx: TxContext, node: Node, rec: Dict[str, Any],
                       contract: Dict[str, Any], report_rel: str, selector_id: str) -> None:
        node.meta.update({
            "status": "COMPLETED", "decision": rec["decision"],
            "backtrack_to": rec["backtrack_to"] if rec["decision"] == "BACKTRACK" else None,
            "termination_kind": rec["termination_kind"] if rec["decision"] == "TERMINATE" else None,
            "completed_at_utc": utc_now(), "control_selector_report_path": report_rel,
        })
        extra = ""
        if rec["decision"] == "TERMINATE":
            extra = f"Ground: {rec['termination_kind']}. Closed route: {', '.join(rec['closed_ancestors'])}."
        elif rec["decision"] == "BACKTRACK":
            extra = f"Backtrack to {rec['backtrack_to']}."
        node.sections["Control decision and justification"] = cards.decision_section(
            rec["decision"], report_rel, rec["rationale"], extra)
        rejected = [f"{c['candidate']}: {c['reason']}" for c in contract.get("rejected_candidates", [])]
        routes = [f"{r['route_key']} (child route recommended in `{report_rel}`)" for r in contract["candidate_routes"]]
        node.sections["Untried alternatives or child claims"] = cards._bullets(routes + rejected)
        ctx.tx.write_text(self.ws.node_path(node.node_id), node.render())
        state = self.node_state()
        entry = state.setdefault(node.node_id, {})
        entry["phase"] = "completed"
        if rec["decision"] == "TERMINATE":
            for closed in rec["closed_ancestors"]:
                state.setdefault(closed, {})["closed_by"] = selector_id
        ctx.tx.write_json(self.ws.node_state, state)
        ctx.freeze_dirs.append((f"artifacts/{node.node_id}", ()))

    def _create_route_node(self, ctx: TxContext, route: Dict[str, Any], report_rel: str,
                           parent: str, decision: str) -> str:
        nodes = self.nodes()
        open_count = sum(1 for n in nodes.values() if n.is_open)
        if open_count >= self.limits["max_open_nodes"] and not ctx.rehearsal:
            raise TransitionError(f"{open_count} open frontier nodes already (the cap); the expansion must wait in the queue")
        node_id = ids.allocate(self.ws, "node")
        ctx.tx.mkdir(self.ws.artifact_dir(node_id))
        output = revision_file(node_id, 1)
        job = self._new_job(ctx, kind="construction", target=node_id, revision=1,
                            reason=f"route {route['route_key']} from {report_rel}",
                            deliverable=output, writable=[f"artifacts/{node_id}"])
        card = cards.route_card(node_id=node_id, route=route, report_path=report_rel, parent=parent,
                                decision=decision, owner=job.identity, assigned_output=output)
        ctx.tx.write_text(self.ws.node_path(node_id), card.render())
        state = self.node_state()
        state[node_id] = {
            "phase": "constructing", "failed_repair_rounds": 0, "closed_by": None,
            "base_obligations": card.sections["Result and obligation checklist"],
            "revisions": [{"revision": 1, "kind": "construction", "job": job.job_id,
                           "identity": job.identity, "path": None, "evidence_paths": []}],
        }
        ctx.tx.write_json(self.ws.node_state, state)
        ctx.data.setdefault("nodes_created", []).append(node_id)
        return node_id

    def _apply_held_reports(self, ctx: TxContext) -> None:
        config = self.config
        held = list(config.get("held_reports", []))
        while held and sum(1 for n in self.nodes().values() if n.is_open) < self.limits["max_open_nodes"]:
            job = self.job(held.pop(0))
            config["held_reports"] = held
            ctx.tx.write_json(self.ws.campaign_json, config)
            contract = self._report_contract(job)
            errors, _ = self._validate_selector_contract(job, contract)
            if errors:
                job.result = {**(job.result or {}), "held": False, "applied": False, "errors": errors}
            else:
                node_id = self._create_route_node(ctx, contract["candidate_routes"][0],
                                                  job.submission["report_path"], "N0000", "EXPAND")
                job.result = {**(job.result or {}), "held": False, "created": node_id}
            self._save_job(ctx, job)

    def _maybe_requeue_root_selection(self, ctx: TxContext) -> Optional[str]:
        config = self.config
        if config.get("closed") or not config.get("initialized"):
            return None
        open_count = sum(1 for n in self.nodes().values() if n.is_open)
        floor = config["limits"]["min_open_nodes"]
        if open_count >= floor or config.get("held_reports") or (open_count and config.get("paused")):
            return None
        if self._pending_selector_for("N0000"):
            return None
        reason = ("open frontier is empty before closure (Section 4.2)" if not open_count else
                  f"{open_count} open frontier node{'s' if open_count > 1 else ''}, below the floor of "
                  f"{floor} (Section 4.2)")
        return self._queue_selector_in(ctx, "N0000", reason).job_id

    def _process_construction(self, job: Job, actor: str) -> Dict[str, Any]:
        with self._transition("construction_recorded", actor=actor, job_id=job.job_id, node_id=job.target,
                              revision=job.revision) as ctx:
            result = self._record_construction(ctx, job)
        return result

    def _record_construction(self, ctx: TxContext, job: Job) -> Dict[str, Any]:
        sub = job.submission
        node_id = job.target
        nodes = self.nodes()
        node = nodes[node_id]
        if not node.is_open:
            raise TransitionError(f"{node_id} is no longer open")
        state = self.node_state()
        entry = state[node_id]
        rev = self._revision(entry, job.revision)
        rev.update({"kind": sub["revision_kind"], "job": job.job_id, "identity": job.identity,
                    "path": sub["revision_path"], "evidence_paths": sub["evidence_paths"],
                    "proposed_verdict": sub["proposed_verdict"], "summary": sub["summary"],
                    "external_sources": sub.get("external_sources") or [],
                    "citations_path": sub.get("citations_path")})
        check_rel = check_file(node_id, job.revision)
        check = self._new_job(ctx, kind="check", target=node_id, revision=job.revision,
                              reason=f"independent refutation-first check of {sub['revision_path']}",
                              deliverable=check_rel, writable=[])
        rev.update({"check_job": check.job_id, "check_identity": check.identity})
        entry["phase"] = "checking"
        node.meta.update({"owner": job.identity, "evidence_paths": sub["evidence_paths"],
                          "mathematical_verdict": sub["proposed_verdict"],
                          "credibility": "NOT_CREDIBLE", "check_owner": None})
        pending = f"Independent check assigned to `{check.identity}`. Assigned output: `{check_rel}`."
        node.sections["Evidence bundle"] = cards.evidence_section(entry["revisions"], pending)
        node.sections["Result and obligation checklist"] = cards.checklist_section(entry.get("base_obligations", ""), rev)
        ctx.tx.write_text(self.ws.node_path(node_id), node.render())
        ctx.tx.write_json(self.ws.node_state, state)
        job.state, job.processed_at = JOB_PROCESSED, utc_now()
        job.result = {"check_job": check.job_id}
        self._save_job(ctx, job)
        self._clear_next_action(ctx)
        return {"recorded": True, "node_id": node_id, "check_job": check.job_id}

    def _process_check(self, job: Job, actor: str) -> Dict[str, Any]:
        with self._transition("check_recorded", actor=actor, job_id=job.job_id, node_id=job.target,
                              revision=job.revision, recommendation=job.submission["recommendation"]) as ctx:
            result = self._record_check(ctx, job)
            ctx.data.update(result=result)
        return result

    def _record_check(self, ctx: TxContext, job: Job) -> Dict[str, Any]:
        sub = job.submission
        node_id = job.target
        result: Dict[str, Any] = {"node_id": node_id, "recommendation": sub["recommendation"]}
        nodes = self.nodes()
        node = nodes[node_id]
        state = self.node_state()
        entry = state[node_id]
        rev = self._revision(entry, job.revision)
        rev.update({"check_path": sub["report_path"], "recommendation": sub["recommendation"],
                    "check": {**{k: sub[k] for k in ("accepted_conclusions", "remaining_obligations", "objections")},
                              "source_checks": sub.get("source_checks") or []}})
        checks = list(node.get("independent_check_paths") or []) + [sub["report_path"]]
        node.meta.update({"independent_check_paths": checks, "check_owner": job.identity})
        pending = None
        if sub["recommendation"] == "CREDIBLE":
            node.meta.update({"credibility": "CREDIBLE", "mathematical_verdict": rev["proposed_verdict"]})
            entry["phase"] = "awaiting_selection"
            result["bounds"] = self._apply_bounds(ctx, node, sub.get("established_bounds") or [])
        else:
            if rev["kind"] == "salvage" or sub.get("claim_change_required"):
                next_kind = "salvage"
            elif rev["kind"] == "repair":
                entry["failed_repair_rounds"] = entry.get("failed_repair_rounds", 0) + 1
                next_kind = "salvage" if entry["failed_repair_rounds"] >= MAX_FAILED_REPAIR_ROUNDS else "repair"
            else:
                next_kind = "repair"
            number = job.revision + 1
            output = revision_file(node_id, number)
            follow = self._new_job(ctx, kind=next_kind, target=node_id, revision=number,
                                   reason=f"{next_kind} after NOT_CREDIBLE check {sub['report_path']}",
                                   deliverable=output, writable=[f"artifacts/{node_id}"])
            entry["revisions"].append({"revision": number, "kind": next_kind, "job": follow.job_id,
                                       "identity": follow.identity, "path": None, "evidence_paths": []})
            entry["phase"] = "salvaging" if next_kind == "salvage" else "repairing"
            pending = f"{next_kind.capitalize()} revision assigned to `{follow.identity}`. Assigned output: `{output}`."
            result["follow_up"] = {"kind": next_kind, "job": follow.job_id}
        node.sections["Evidence bundle"] = cards.evidence_section(entry["revisions"], pending)
        node.sections["Result and obligation checklist"] = cards.checklist_section(entry.get("base_obligations", ""), rev)
        ctx.tx.write_text(self.ws.node_path(node_id), node.render())
        ctx.tx.write_json(self.ws.node_state, state)
        job.state, job.processed_at, job.result = JOB_PROCESSED, utc_now(), result
        self._save_job(ctx, job)
        self._clear_next_action(ctx)
        if sub["recommendation"] == "CREDIBLE" and not self._pending_selector_for(node_id) \
                and not self.config.get("closed"):
            selector = self._queue_selector_in(ctx, node_id, "credible evidence permits a control decision (Section 8, step 7)")
            result["selector_job"] = selector.job_id
        return result

    def _apply_bounds(self, ctx: TxContext, node: Node, bounds: List[Dict[str, str]]) -> List[Dict[str, Any]]:
        applied = []
        current = self.bounds()
        pack = self.pack
        evidence = (node.get("evidence_paths") or [None])[0]
        for item in bounds:
            spec = pack.bound(item["name"])
            old = current.get(spec.name, {}).get("value")
            better = spec.improves(str(item["value"]), old) if old is not None else True
            if better is False:
                applied.append({**item, "recorded": False, "reason": f"does not improve {spec.name} = {old}"})
                continue
            current[spec.name] = {"name": spec.name, "value": str(item["value"]), "statement": item["statement"],
                                  "evidence_path": evidence, "node_id": node.node_id, "updated_at": utc_now()}
            applied.append({**item, "recorded": True})
        if any(a["recorded"] for a in applied):
            ctx.tx.write_json(self.ws.bounds_json, current)
        return applied

    def record_bound(self, name: str, value: str, node_id: str, evidence_path: str, statement: str,
                     *, actor: str = "root") -> Dict[str, Any]:
        pack = self.pack
        spec = pack.bound(name)
        nodes = self.nodes()
        node = nodes.get(node_id)
        if node is None or node.get("credibility") != "CREDIBLE" or node.is_root:
            raise TransitionError(f"{node_id} is not a CREDIBLE mathematical node")
        if evidence_path not in (node.get("evidence_paths") or []):
            raise TransitionError(f"{evidence_path} is not registered evidence of {node_id}")
        if not str(statement).strip():
            raise TransitionError("state the proved bound")
        old = self.bounds().get(name, {}).get("value")
        if old is not None and spec.improves(str(value), old) is False:
            raise TransitionError(f"{name} = {value} does not improve the accepted {name} = {old}")
        with self._transition("bound_recorded", actor=actor, name=name, value=str(value), node_id=node_id) as ctx:
            current = self.bounds()
            current[name] = {"name": name, "value": str(value), "statement": str(statement).strip(),
                             "evidence_path": evidence_path, "node_id": node_id, "updated_at": utc_now()}
            ctx.tx.write_json(self.ws.bounds_json, current)
        return current[name]

    def reassign_job(self, job_id: str, reason: str, *, actor: str = "root") -> Job:
        old = self.job(job_id)
        if old.submission:
            raise TransitionError(f"{job_id} has a persisted submission; process it instead")
        if old.state == JOB_RUNNING and self._runner_alive(old):
            raise TransitionError(f"{job_id} is still running; the root does not intervene merely because a child is slow")
        if old.state not in (JOB_EXITED, JOB_BLOCKED, JOB_RUNNING):
            raise TransitionError(f"{job_id} is {old.state}; nothing to reassign")
        if not str(reason).strip():
            raise TransitionError("state why the task is reassigned")
        with self._transition("job_reassigned", actor=actor, old_job=job_id, reason=reason) as ctx:
            job = self._replace_job(ctx, old, f"reassigned from {job_id}: {reason}")
            ctx.data.update(new_job=job.job_id)
        return job

    def _replace_job(self, ctx: TxContext, old: Job, reason: str) -> Job:
        selector_id, deliverable, writable = old.selector_id, old.deliverable, old.writable
        if old.kind == "selector" and old.state == JOB_CANCELLED:
            selector_id = self._reserve_selector(ctx)
            deliverable = self.ws.rel(self.ws.report_path(selector_id))
            writable = [self.ws.rel(self.ws.selector_dir(selector_id))]
        job = self._new_job(ctx, kind=old.kind, target=old.target, revision=old.revision,
                            selector_id=selector_id, deliverable=deliverable, writable=writable,
                            reason=reason, supersedes=old.job_id)
        old.state, old.superseded_by = JOB_SUPERSEDED, job.job_id
        old.ended_at = old.ended_at or utc_now()
        self._save_job(ctx, old)
        if old.kind == "setup" or old.target == "N0000":
            return job
        state = self.node_state()
        entry = state[old.target]
        if old.kind == "selector":
            entry["selector_job"] = job.job_id
        else:
            rev = self._revision(entry, old.revision)
            node = load_node(self.ws.node_path(old.target))
            if old.kind == "check":
                rev.update({"check_job": job.job_id, "check_identity": job.identity})
                task = "Independent check"
            else:
                rev.update({"job": job.job_id, "identity": job.identity})
                if old.kind == "construction":
                    node.meta["owner"] = job.identity
                task = "Construction" if old.kind == "construction" else f"{old.kind.capitalize()} revision"
            pending = f"{task} assigned to `{job.identity}`. Assigned output: `{job.deliverable}`."
            node.sections["Evidence bundle"] = (pending if old.kind == "construction" else
                                                 cards.evidence_section(entry["revisions"], pending))
            ctx.tx.write_text(self.ws.node_path(old.target), node.render())
        ctx.tx.write_json(self.ws.node_state, state)
        return job

    def set_next_action(self, text: str, *, actor: str = "root") -> str:
        text = " ".join(str(text).split())
        if not text:
            raise TransitionError("next action must not be empty")
        if len(re.findall(r"[.!?](?:\s|$)", text)) > 2:
            raise TransitionError("Next control action: at most two sentences (Section 3)")
        with self._transition("next_action_set", actor=actor, text=text) as ctx:
            config = self.config
            config["next_action"] = text
            ctx.tx.write_json(self.ws.campaign_json, config)
        return text

    def _clear_next_action(self, ctx: TxContext) -> None:
        config = self.config
        if config.get("next_action"):
            config["next_action"] = None
            ctx.tx.write_json(self.ws.campaign_json, config)

    def close_campaign(self, node_id: str, closure_statement: str, *, actor: str = "root") -> Dict[str, Any]:
        pack = self.pack
        statements = {s["id"]: s["summary"] for s in pack.closure_statements}
        if closure_statement not in statements:
            raise TransitionError(f"closure_statement must be one of {sorted(statements)}")
        node = self.nodes().get(node_id)
        if (node is None or node.get("status") != "COMPLETED" or node.get("mathematical_verdict") != "PROVED"
                or node.get("credibility") != "CREDIBLE" or node.get("claim_key") != pack.closure_claim_key):
            raise TransitionError(f"closure needs a COMPLETED + PROVED + CREDIBLE node with claim_key {pack.closure_claim_key}")
        with self._transition("campaign_closed", actor=actor, node_id=node_id,
                              closure_statement=closure_statement) as ctx:
            config = self.config
            config.update({"closed": True, "closure_node": node_id,
                           "closure_statement": f"{closure_statement}: {statements[closure_statement]}",
                           "next_action": "Campaign closed; report the result to the user. Launch no further route."})
            ctx.tx.write_json(self.ws.campaign_json, config)
            for job in self.store.all():
                if job.state == JOB_QUEUED:
                    job.state, job.ended_at = JOB_CANCELLED, utc_now()
                    job.notes.append("cancelled: campaign closed (Section 10)")
                    self._save_job(ctx, job)
        return {"closed": True, "closure_node": node_id}

    def set_paused(self, paused: bool, *, actor: str = "operator") -> None:
        with self._transition("campaign_paused" if paused else "campaign_unpaused", actor=actor) as ctx:
            config = self.config
            if not paused and config.get("renew_on_unpause"):
                if self.actor != "operator" or actor != "operator":
                    raise AuthorizationError("only the operator may renew assignments")
                if self.store.pending() or self.protocol_drift():
                    raise TransitionError("resolve pending jobs or protocol drift before renewing assignments")
                jobs = [self.job(jid) for jid in config.pop("renew_on_unpause")]
                self._check_renewal(config, jobs, JOB_CANCELLED)
                ctx.data["replacements"] = {old.job_id: self._replace_job(ctx, old, old.reason).job_id
                                            for old in jobs}
                config["next_action"] = None
            config["paused"] = bool(paused)
            ctx.tx.write_json(self.ws.campaign_json, config)
            if not paused:
                self._maybe_requeue_root_selection(ctx)

    def checkpoint(self, *, actor: str = "root") -> Dict[str, Any]:
        with self._transition("checkpoint", actor=actor) as ctx:
            pass
        nodes = self.nodes()
        initializing = set(nodes) <= {"N0000"}
        code, output = run_validator_subprocess(self.ws, initializing)
        return {"validator_exit": code, "validator_output": output, "initializing_mode": initializing,
                "warnings": ctx.warnings}

    def _require_active_campaign(self) -> None:
        config = self.config
        if not config.get("initialized"):
            raise TransitionError("the campaign is not initialized")
        if config.get("closed"):
            raise TransitionError("the campaign is closed; launch no further route (Section 10)")

    def _runner_alive(self, job: Job) -> bool:
        return _pid_alive(job.runner_pid)

    def reap(self, *, actor: str = "engine") -> List[str]:
        reaped = []
        for job in self.store.all():
            if job.state == JOB_RUNNING and job.runner_pid and not self._runner_alive(job):
                _kill_group(job.codex_pid)
                self.job_finished(job.job_id, "submitted" if job.submission else "no_submission",
                                  note="runner process no longer exists", actor=actor)
                reaped.append(job.job_id)
        return reaped

    def tick(self, spawn: Optional[Callable[["Engine", Job], int]] = None, *, actor: str = "engine") -> List[str]:
        launched: List[str] = []
        with campaign_lock(self.ws.lock):
            self.reap(actor=actor)
            config = self.config
            if config.get("closed") or config.get("paused"):
                return launched
            from ..execution.homes import prepare_home
            if spawn is None:
                from ..execution.runner import spawn_detached as spawn
            active = len(self.store.active())
            now = time.time()
            for job in self.store.all():
                if active >= config["limits"]["max_children"]:
                    break
                if job.state != JOB_QUEUED or (job.retry_after and job.retry_after > now):
                    continue
                if not config.get("initialized") and job.kind != "setup":
                    continue
                with self._transition("job_launched", actor=actor, job_id=job.job_id) as ctx:
                    prepare_home(self, job, ctx.tx)
                    job.state, job.launched_at = JOB_RUNNING, utc_now()
                    self._save_job(ctx, job)
                try:
                    pid = spawn(self, job)
                except Exception as exc:
                    with self._transition("job_launch_failed", actor=actor, job_id=job.job_id, error=str(exc)) as ctx:
                        job = self.job(job.job_id)
                        job.state, job.retry_after = JOB_QUEUED, time.time() + 60
                        job.notes.append(f"launch failed: {exc}")
                        self._save_job(ctx, job)
                    continue
                job = self.job(job.job_id)
                job.runner_pid = pid
                self.store.save(job)
                launched.append(job.job_id)
                active += 1
        return launched

    def job_update(self, job_id: str, **fields: Any) -> Job:
        with campaign_lock(self.ws.lock):
            job = self.job(job_id)
            for key, value in fields.items():
                if key == "attempt":
                    job.attempts.append(value)
                elif key == "note":
                    job.notes.append(value)
                else:
                    setattr(job, key, value)
            self.store.save(job)
            return job

    def job_finished(self, job_id: str, outcome: str, *, note: str = "", actor: str = "runner") -> Job:
        with self._transition("job_exited", actor=actor, job_id=job_id, outcome=outcome) as ctx:
            job = self.job(job_id)
            if job.state not in (JOB_RUNNING, JOB_QUEUED):
                return job
            if outcome in BLOCKING_OUTCOMES:
                job.state = JOB_BLOCKED
            else:
                job.state = JOB_EXITED
            job.outcome = "submitted" if job.submission else outcome
            job.ended_at = utc_now()
            if note:
                job.notes.append(note)
            self._save_job(ctx, job)
        if job.kind == "setup":
            self._setup_job_finished(job, actor)
            job = self.job(job_id)
        return job

    def job_event(self, job_id: str, event: str, **data: Any) -> None:
        with campaign_lock(self.ws.lock):
            journal.append(self.ws.journal, event, "runner", job_id=job_id, **data)

    def record_violation(self, job_id: str, kind: str, evidence: List[str]) -> None:
        with campaign_lock(self.ws.lock):
            job = self.job(job_id)
            job.violations.append({"at": utc_now(), "kind": kind, "evidence": evidence[:10]})
            self.store.save(job)
            journal.append(self.ws.journal, "child_violation", "runner", job_id=job_id, kind=kind,
                           identity=job.identity, evidence=evidence[:3])

    def retry_blocked(self, job_id: str, *, actor: str = "operator") -> Job:
        with self._transition("job_retry", actor=actor, job_id=job_id) as ctx:
            job = self.job(job_id)
            if job.state != JOB_BLOCKED:
                raise TransitionError(f"{job_id} is {job.state}, not blocked")
            job.state, job.retry_after = JOB_QUEUED, None
            job.notes.append(f"operator retry after {job.outcome} (same model)")
            self._save_job(ctx, job)
        return job

    def stop_job(self, job_id: str, *, actor: str = "operator") -> Job:
        job = self.job(job_id)
        for pid in (job.runner_pid, job.codex_pid):
            _kill_group(pid)
        return self.job_finished(job_id, "no_submission", note=f"stopped by {actor}", actor=actor)

    def resume(self, *, actor: str = "root") -> Dict[str, Any]:
        self.reap(actor=actor)
        processed, reassigned, kept = [], [], []
        for job in self.store.all():
            if job.state in (JOB_RUNNING, JOB_EXITED) and job.submission:
                if job.state == JOB_RUNNING and self._runner_alive(job):
                    kept.append(job.job_id)
                    continue
                self.process_job(job.job_id, actor=actor)
                processed.append(job.job_id)
            elif job.state == JOB_EXITED:
                new = self.reassign_job(job.job_id, "output not persisted and complete when resuming (Section 9)", actor=actor)
                reassigned.append((job.job_id, new.job_id))
            elif job.state in (JOB_RUNNING, JOB_QUEUED, JOB_BLOCKED):
                kept.append(job.job_id)
        return {"processed": processed, "reassigned": reassigned, "kept": kept}

    def _authorize(self, job_id: str, token: str, *, kinds: Tuple[str, ...]) -> Job:
        try:
            job = self.job(job_id)
        except KeyError as exc:
            raise AuthorizationError(str(exc)) from exc
        if not token or token != job.token:
            raise AuthorizationError("job token mismatch")
        if job.kind not in kinds:
            raise AuthorizationError(f"{job_id} is a {job.kind} job; this action needs {kinds}")
        if job.state != JOB_RUNNING:
            raise AuthorizationError(f"{job_id} is {job.state}; only a running assignment can submit")
        return job

    @staticmethod
    def _revision(entry: Dict[str, Any], number: Optional[int]) -> Dict[str, Any]:
        for rev in entry.get("revisions", []):
            if rev["revision"] == number:
                return rev
        raise TransitionError(f"no revision {number} recorded")

    def _frontier_lines(self, nodes: Dict[str, Node]) -> List[Dict[str, str]]:
        state = self.node_state()
        jobs = self.store.all()
        renew = set(self.config.get("renew_on_unpause", []))
        deferred = {j.target for j in jobs if j.job_id in renew}
        out = []
        phases = {"constructing": "construction", "checking": "independent check", "repairing": "repair revision",
                  "salvaging": "salvage revision", "awaiting_selection": "route selection",
                  "selecting": "route selection"}
        for node_id, node in sorted(nodes.items()):
            if not node.is_open:
                continue
            phase = state.get(node_id, {}).get("phase", "constructing")
            mine = [j for j in jobs if j.is_pending and j.target == node_id]
            empty = "fresh assignment on unpause" if node_id in deferred else "unassigned"
            job_text = ", ".join(f"{j.job_id} {j.state}" for j in mine) or empty
            out.append({"node_id": node_id,
                        "state": f"{node.get('status')}, {node.get('credibility')}, {node.get('mathematical_verdict')}",
                        "next": f"{phases.get(phase, phase)} ({job_text})"})
        return out

    def _pending_lines(self, *, for_registry: bool = False) -> List[Dict[str, Any]]:
        out = []
        tasks = {"selector": "route selection for {t}", "construction": "construction of {t}",
                 "repair": "repair of {t}", "salvage": "salvage of {t}", "check": "independent check of {t}",
                 "setup": "drafting the problem pack"}
        for job in self.store.all():
            if not job.is_pending:
                continue
            state = job.state
            if job.state == JOB_EXITED:
                state = "returned, awaiting processing" if job.submission else f"ended without output ({job.outcome})"
            if job.state == JOB_BLOCKED:
                if for_registry:
                    state = "pending"
                else:
                    state = ("blocked: model capacity unavailable (report to the user)" if job.outcome == "capacity_blocked"
                             else f"blocked: {job.outcome} (report to the user)")
            out.append({"job_id": job.job_id, "identity": job.identity,
                        "task": tasks[job.kind].format(t=job.target) + (f" rev {job.revision}" if job.revision else ""),
                        "state": state, "output": job.deliverable or ", ".join(job.writable)})
            if job.selection_mode and not for_registry:
                out[-1].update(selection_mode=job.selection_mode, route_position=job.route_position)
        return out

    def _importable(self, nodes: Dict[str, Node]) -> List[Dict[str, str]]:
        seen, out = set(), []
        for node in nodes.values():
            if not node.is_open:
                continue
            for dep in node.get("cross_dependencies") or []:
                key = (dep["node_id"], dep["evidence_path"], dep["result"])
                if key not in seen:
                    seen.add(key)
                    out.append(dep)
        return out

    def _render_registry(self, nodes: Dict[str, Node]) -> str:
        config = self.config
        pack = self.pack
        bounds = self.bounds()
        bound_list = [bounds[spec.name] for spec in pack.bounds if spec.name in bounds]
        next_action = config.get("next_action") or self._auto_next_action(nodes)
        return render_registry(completed=bool(config.get("closed")), closure_node=config.get("closure_node"),
                               closure_statement=config.get("closure_statement"), bounds=bound_list,
                               importable=self._importable(nodes), frontier=self._frontier_lines(nodes),
                               pending=self._pending_lines(for_registry=True), next_action=next_action)

    def _auto_next_action(self, nodes: Dict[str, Node]) -> str:
        actions = [a for a in self.next_actions(nodes) if a["kind"] not in ("report_blocker", "dispatch")]
        if not actions:
            return "Await the running children." if self.store.active() else "Await the pending assignments."
        first = actions[0]["action"]
        return first if first.endswith(".") else first + "."

    def next_actions(self, nodes: Optional[Dict[str, Node]] = None) -> List[Dict[str, Any]]:
        nodes = nodes if nodes is not None else self.nodes()
        config = self.config
        actions: List[Dict[str, Any]] = []
        if config.get("closed"):
            return [{"action": "Campaign closed; report the result to the user", "kind": "closed"}]
        if config.get("renew_on_unpause"):
            count = len(config["renew_on_unpause"])
            return [{"action": f"Paused. Wait for the operator to unpause and renew {count} frontier assignments",
                     "kind": "paused"}]
        setup = self.setup_state()
        if setup == "review":
            actions.append({"action": "The user reviews the drafted problem pack (`ramulus review`), then approves it "
                                      "(`ramulus approve`) or asks for a revision (`ramulus revise --feedback`)",
                            "kind": "setup_review"})
        elif setup == "drafting" and not any(j.kind == "setup" and j.state in (JOB_QUEUED, JOB_RUNNING)
                                             for j in self.store.all()):
            actions.append({"action": "The setup child stopped without a draft; ask for a new draft with "
                                      "`ramulus revise --feedback`", "kind": "setup_revise"})
        elif setup == "approved" and not config.get("initialized"):
            actions.append({"action": "The problem pack is approved; start the root (`ramulus root`), which "
                                      "initializes the research", "kind": "initialize"})
        for job in self.store.all():
            if job.kind == "setup":
                if job.state == JOB_BLOCKED:
                    actions.append({"action": f"Setup job {job.job_id} is blocked ({job.outcome}); retry it with "
                                              "`ramulus retry`", "kind": "report_blocker", "job_id": job.job_id})
                continue
            if job.state in (JOB_EXITED, JOB_RUNNING) and job.submission:
                actions.append({"action": f"Process returned result {job.job_id} ({job.kind} of {job.target}) with process_job",
                                "kind": "process", "job_id": job.job_id})
            elif job.state == JOB_EXITED:
                actions.append({"action": f"Assign {job.job_id}'s task ({job.kind} of {job.target}) to a fresh child with reassign_job",
                                "kind": "reassign", "job_id": job.job_id})
            elif job.state == JOB_BLOCKED:
                what = {"capacity_blocked": "model capacity is unavailable",
                        "launch_error": "codex could not be started",
                        "fatal_error": "codex failed with an error no retry can fix (for example authentication)",
                        }.get(job.outcome, f"the job is blocked ({job.outcome})")
                actions.append({"action": f"Report to the user that {what} for {job.job_id}; leave it pending",
                                "kind": "report_blocker", "job_id": job.job_id})
        queued = [j.job_id for j in self.store.all() if j.state == JOB_QUEUED]
        if queued and not config.get("paused"):
            free = config["limits"]["max_children"] - len(self.store.active())
            actions.append({"action": f"{len(queued)} queued assignment(s) wait for a child slot ({max(free, 0)} free); "
                                      "await_events dispatches them", "kind": "dispatch", "job_ids": queued})
        for node_id, node in sorted(nodes.items()):
            if node.is_open and node.get("credibility") == "CREDIBLE" and not self._pending_selector_for(node_id):
                actions.append({"action": f"Launch a route selector for {node_id}", "kind": "select", "node_id": node_id})
        open_count = sum(1 for n in nodes.values() if n.is_open)
        if config.get("initialized") and not self._pending_selector_for("N0000") \
                and open_count < config["limits"]["max_open_nodes"] \
                and not config.get("held_reports"):
            actions.append({"action": f"Optional: if the open frontier ({open_count} open) is too small or too repetitive, "
                                      "launch a selector targeting N0000", "kind": "consider_root_selector"})
        return actions

    def status(self) -> Dict[str, Any]:
        nodes = self.nodes()
        config = self.config
        jobs = self.store.all()
        return {
            "campaign": {**{k: config.get(k) for k in ("pack_id", "title", "initialized", "paused", "closed",
                                                       "closure_node", "closure_statement", "held_reports")},
                         "setup": self.setup_state()},
            "bounds": self.bounds(),
            "open_frontier": self._frontier_lines(nodes),
            "nodes": {n: {k: node.get(k) for k in ("parent_id", "status", "decision", "credibility",
                                                   "mathematical_verdict", "route_key", "research_direction", "owner")}
                      for n, node in sorted(nodes.items())},
            "active_children": [j.job_id for j in jobs if j.is_active],
            "pending_jobs": self._pending_lines(),
            "next_actions": self.next_actions(nodes),
            "limits": {"max_active_children": config["limits"]["max_children"],
                       "max_open_nodes": config["limits"]["max_open_nodes"],
                       "min_open_nodes": config["limits"]["min_open_nodes"]},
        }

    def audit(self) -> Dict[str, Any]:
        with campaign_lock(self.ws.lock):
            self.ledger.reload()
            violations = [v.as_dict() for v in self.ledger.audit(OWNED_GLOBS)]
            chain = journal.verify_chain(self.ws.journal)
            nodes = self.nodes()
            errors = run_validator(self.ws, set(nodes) <= {"N0000"}) if self.ws.registry.exists() else []
            return {"violations": violations, "journal_errors": chain, "validator_errors": errors,
                    "identities_issued": len(ids.issued_identities(self.ws))}

    def wait_for_events(self, cursor: Optional[int], timeout: float, *, poll: float = 2.0,
                        spawn: Optional[Callable[["Engine", Job], int]] = None) -> Dict[str, Any]:
        interesting = {"job_exited", "selector_report_submitted", "construction_submitted",
                       "check_submitted", "integrity_violation", "job_capacity_wait", "job_blocked"}
        events = list(journal.read(self.ws.journal))
        start = len(events) if cursor is None else int(cursor)
        deadline = time.time() + max(0.0, float(timeout))
        while True:
            self.tick(spawn=spawn)
            events = list(journal.read(self.ws.journal))
            new = [e for e in events[start:] if e.get("event") in interesting]
            if new or time.time() >= deadline:
                return {"cursor": len(events), "events": new, "next_actions": self.next_actions()}
            time.sleep(poll)


def _pid_alive(pid: Optional[int]) -> bool:
    if not pid:
        return False
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    try:
        stat = Path(f"/proc/{pid}/stat").read_text()
        return stat.rsplit(")", 1)[1].split()[0] != "Z"
    except (OSError, IndexError):
        return True


def _kill_group(pid: Optional[int]) -> None:
    if not pid or not _pid_alive(pid):
        return
    try:
        if os.getpgid(pid) == pid and pid != os.getpgrp():
            os.killpg(pid, signal.SIGTERM)
        else:
            os.kill(pid, signal.SIGTERM)
    except (ProcessLookupError, PermissionError):
        pass
