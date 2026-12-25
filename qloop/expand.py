"""Question expansions and inner-engine run summaries."""
from __future__ import annotations

import fcntl
import hashlib
import os
import re
from pathlib import Path
from types import SimpleNamespace
from typing import Any, Callable, Dict, List, Optional, Tuple

from . import __version__, config, inner, inner_fmt, inner_status
from .config import ConfigError
from .util import now_iso, read_json, write_json, write_text

SCOPE = "expand"
LOCKS = ".locks"
EXPANSION = "expansion.json"
CLOSED_LOOP = "closed_loop.md"
HUMAN_LOG = "HUMAN_LOG.md"
TAG = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_-]{0,39}$")
MODES = ("continue", "fresh", "closed_in_probe")
MODE_LABELS = {
    "continue": "continue probe campaign",
    "fresh": "fresh campaign",
    "closed_in_probe": "campaign already closed during probe",
}
OUTCOME_LABELS = dict(inner_fmt.OUTCOME_LABELS, PROVED="proved", REFUTED="refuted")
NO_RECORD = "None: the question has no exploration record yet."
PROGRAM_HEAD = "## Recorded by Ramulus"
HUMAN_TEMPLATE = """# Human Contribution Log: {qid} {title}

This log is maintained by the human researchers involved. For each entry, record who acted, when, what was done, and on what basis. Do not record actions that were not taken.

## Recorded by Ramulus
(Automatically appended: problem setup reviews, revision feedback, baseline documents specified, pauses, stops, and resumptions.)

## Question Selection
Why this question was selected from the leaderboard, who selected it, and whether the problem statement was modified.

## Interventions During Execution
Any additional hints, materials, or instructions provided to the system; any configuration changes, task stops, or restarts.

## Verification
Which conclusions were verified (include node IDs), who verified them, how they were verified (line-by-line proof review, recomputation, external review), the outcome, and how any discovered issues were resolved.

## Writing
In any resulting write-up or manuscript, which portions came from system outputs and which were written or revised by humans.
"""
END_PARAGRAPH = (
    "All conclusions above were produced and checked by automated models and have not yet been verified "
    "by a human; see HUMAN_LOG.md for the record of human involvement."
)


class FileLock:
    def __init__(self, path: Path, busy_text: str):
        self.path, self.busy_text, self.fd = Path(path), busy_text, None

    def __enter__(self):
        from .cli import Busy
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.fd = os.open(self.path, os.O_RDWR | os.O_CREAT, 0o644)
        try:
            fcntl.flock(self.fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            os.close(self.fd)
            self.fd = None
            raise Busy(self.busy_text)
        return self

    def __exit__(self, *exc):
        if self.fd is not None:
            fcntl.flock(self.fd, fcntl.LOCK_UN)
            os.close(self.fd)
            self.fd = None
        return False


def held(path: Path) -> bool:
    path = Path(path)
    if not path.exists():
        return False
    try:
        fd = os.open(path, os.O_RDONLY)
    except OSError:
        return False
    try:
        fcntl.flock(fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
    except BlockingIOError:
        return True
    except OSError:
        return False
    else:
        fcntl.flock(fd, fcntl.LOCK_UN)
        return False
    finally:
        os.close(fd)


def expansion_locks(run_dir: Path) -> List[Path]:
    root = Path(run_dir) / "inner" / SCOPE
    if not root.is_dir():
        return []
    return sorted(root.glob("*/.lock")) + sorted((root / LOCKS).glob("*.lock"))


def folder_name(qid: str, tag: Optional[str]) -> str:
    if tag is None:
        return qid
    if not TAG.match(tag):
        raise ConfigError(
            f"--tag must use only ASCII letters, digits, hyphens, and underscores "
            f"(starting with a letter or digit, up to 40 characters): {tag!r}"
        )
    return f"{qid}-{tag}"


def probe_dir_of(run_dir: Path, qid: str) -> Path:
    return Path(run_dir) / "inner" / "loop" / qid


AUTO_SRC = "setting inner.expand_auto_approve or --auto-approve"


def probe_approver(pj: Optional[Dict[str, Any]]) -> Optional[str]:
    for r in reversed((pj or {}).get("reviews") or []):
        if r.get("action") == "approve" and not r.get("refused"):
            return r.get("by") or "(unnamed reviewer)"
    return None


def expansions(run_dir: Path) -> List[Path]:
    root = Path(run_dir) / "inner" / SCOPE
    if not root.is_dir():
        return []
    return sorted(p.parent for p in root.glob(f"*/{EXPANSION}"))


def _rel(run_dir: Path, p: Path) -> str:
    try:
        return Path(p).resolve().relative_to(Path(run_dir).resolve()).as_posix()
    except ValueError:
        return str(p)


def _sha_file(p: Path) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def expansion_config(cfg: Dict[str, Any], rcfg: Dict[str, Any],
                     run_dir: Optional[Path] = None) -> Tuple[Dict[str, Any], str]:
    from .loop import older_package
    out = dict(rcfg)
    source = "run"
    if not isinstance(rcfg.get("inner"), dict) or (run_dir is not None and older_package(run_dir)):
        out["inner"] = dict(cfg.get("inner") or {})
        source = "package"
    budget = dict(out.get("budget") or {})
    if "expand_max_usd" not in budget:
        budget["expand_max_usd"] = (cfg.get("budget") or {}).get("expand_max_usd")
    out["budget"] = budget
    prices = {m: dict(v) for m, v in (rcfg.get("prices_usd_per_million_tokens") or {}).items()}
    for m, v in (cfg.get("prices_usd_per_million_tokens") or {}).items():
        if m in prices:
            est = dict(prices[m].get("task_estimate_usd") or {})
            for k in ("inner_setup", "inner_job", "inner_report"):
                if k not in est and k in (v.get("task_estimate_usd") or {}):
                    est[k] = v["task_estimate_usd"][k]
            prices[m]["task_estimate_usd"] = est
    out["prices_usd_per_million_tokens"] = prices
    config.check(out)
    return out, source


def inner_prompts(cfg: Dict[str, Any], run_dir: Path):
    from .loop import older_package
    from .templates import InnerPrompts, TemplateError
    from .topic import read_pack, run_pack
    pack, topic_from = run_pack(run_dir), "run"
    if pack is None:
        pack, topic_from = read_pack(config.topic_dir(cfg)), "package"
    own = Path(run_dir) / "prompts"
    root, prompts_from = ((own, "run") if (own / "inner").is_dir() and not older_package(run_dir)
                          else (config.prompts_dir(cfg), "package"))
    ip = InnerPrompts.load(root, topic=pack)
    problems = ip.problems()
    if problems:
        raise TemplateError("Inner prompt template errors:\n  - " + "\n  - ".join(problems))
    return ip, {"prompts_from": prompts_from, "prompts_dir": str(root), "prompts_version": "p" + ip.version(),
                "topic_from": topic_from, "topic": pack.name, "topic_version": pack.version}


def lineage_chain(store, q: Dict[str, Any]) -> List[Dict[str, Any]]:
    chain, cur, seen = [], q, set()
    while cur is not None and cur["qid"] not in seen:
        seen.add(cur["qid"])
        made_by = None
        if cur.get("parent"):
            for rv in store.revisions(cur["parent"]):
                if cur["qid"] in (rv.get("children") or []):
                    made_by = {"round": rv.get("round"), "action": rv.get("action"), "diagnosis": rv.get("diagnosis")}
        chain.append({"qid": cur["qid"], "title": cur.get("title"), "round": cur.get("round"),
                      "origin": cur.get("origin"), "parent": cur.get("parent"),
                      "change_note": cur.get("change_note") or "", "revision": made_by})
        cur = store.get(cur["parent"]) if cur.get("parent") else None
    return list(reversed(chain))


def provenance(run_dir: Path, store, q: Dict[str, Any]) -> Dict[str, Any]:
    from .report import loop_modes
    meta = read_json(Path(run_dir) / "run.json", {}) or {}
    modes = loop_modes(run_dir)
    k = q.get("loop")
    return {"run": meta.get("name") or Path(run_dir).name, "run_created_at": meta.get("created_at"),
            "qloop_version_of_run": meta.get("qloop_version"), "topic": meta.get("topic"),
            "loop": k, "free_loop": (modes.get(int(k)) == "free") if k is not None else None,
            "origin": q.get("origin"), "round": q.get("round"), "lineage": q.get("lineage"),
            "from_candidate": q.get("from_candidate"), "screen_view": q.get("screen_view"),
            "chain": lineage_chain(store, q)}


def scoring(run_dir: Path, store, q: Dict[str, Any], expl: Optional[Dict[str, Any]]) -> Dict[str, Any]:
    from .judge import deliverable_text, veto_text, vetoed
    meta = read_json(Path(run_dir) / "run.json", {}) or {}
    version = meta.get("scoring_version")
    s = store.scores(q["qid"], version) if version else None
    if not s:
        return {"version": version, "scored": False}
    return {"version": version, "scored": True, "score": s.get("score"), "dims": s.get("dims"),
            "gates_failed": s.get("gates_failed"), "vetoed": bool(vetoed(s)), "veto": veto_text(s) if vetoed(s) else "",
            "deliverable": deliverable_text(s, expl), "status_at_scoring": s.get("status")}


def exploration_summary(expl: Optional[Dict[str, Any]]) -> Dict[str, Any]:
    from .explore import status_label
    if not expl:
        return {"complete": False}
    sc = expl.get("scout") or {}
    rows = []
    for e in expl.get("explorers") or []:
        rows.append({k: e.get(k) for k in ("name", "outcome", "summary", "answer", "check", "check_reason", "audit",
                                           "audit_reason", "audit_skip", "task", "check_task", "audit_task", "problem")})
        if inner_fmt.has_inner(e):
            rows[-1]["inner"] = inner_fmt.short(e)
    return {"complete": bool(expl.get("complete")), "status": expl.get("status"),
            "status_label": status_label(expl.get("status"), expl), "scout_verdict": sc.get("verdict"),
            "scout_summary": sc.get("summary"), "skipped_exploration": bool(expl.get("skipped_exploration")),
            "rows": rows}


def probe_summary(run_dir: Path, pdir: Path) -> Optional[Dict[str, Any]]:
    pj = read_json(pdir / "probe.json", None)
    if not isinstance(pj, dict):
        return None
    row = read_json(pdir / "row.json", None) or {}
    d = row.get("inner") or {}
    return {"dir": _rel(run_dir, pdir), "state": pj.get("state"), "end_reason": pj.get("end_reason"),
            "closed": bool(pj.get("closed")), "counts": pj.get("counts"), "seconds": pj.get("seconds"),
            "usage_usd": (pj.get("usage") or {}).get("usd"), "pack_sha256": (pj.get("pack") or {}).get("sha256"),
            "accepted_nodes": pj.get("accepted_nodes"), "outcome": row.get("outcome"),
            "pack_fidelity": d.get("pack_fidelity"), "pack_note": d.get("pack_note"),
            "downgraded_from": d.get("downgraded_from"), "check": row.get("check"), "audit": row.get("audit")}


def human_log_path(xdir: Path) -> Path:
    return Path(xdir) / HUMAN_LOG


def start_human_log(xdir: Path, qid: str, title: str) -> None:
    p = human_log_path(xdir)
    if not p.exists():
        write_text(p, HUMAN_TEMPLATE.format(qid=qid, title=title))


def program_line(xdir: Path, text: str) -> None:
    p = human_log_path(xdir)
    try:
        body = p.read_text(encoding="utf-8")
    except OSError:
        body = ""
    line = f"- {now_iso()} {text}"
    lines = body.split("\n")
    head = next((i for i, x in enumerate(lines) if x.strip() == PROGRAM_HEAD), None)
    if head is None:
        body = body.rstrip("\n") + f"\n\n{PROGRAM_HEAD} (restored)\n{line}\n"
    else:
        end = next((i for i in range(head + 1, len(lines)) if lines[i].startswith("## ")), len(lines))
        last = end
        while last > head + 1 and not lines[last - 1].strip():
            last -= 1
        lines.insert(last, line)
        body = "\n".join(lines)
    write_text(p, body if body.endswith("\n") else body + "\n")


def load(xdir: Path) -> Optional[Dict[str, Any]]:
    rec = read_json(Path(xdir) / EXPANSION, None)
    return rec if isinstance(rec, dict) else None


def save(xdir: Path, rec: Dict[str, Any]) -> None:
    rec["updated_at"] = now_iso()
    write_json(Path(xdir) / EXPANSION, rec)


def pack_text(pack: Dict[str, Any], fidelity: Optional[str] = None, note: Optional[str] = None) -> List[str]:
    out = [
        f"Title: {pack.get('title') or '-'}",
        f"Objective: {pack.get('objective') or '(specified in problem pack slots)'}",
        "Closure statements:",
    ]
    out += [f"  - {c.get('id')}: {c.get('summary')}" for c in pack.get("closure_statements") or [] if isinstance(c, dict)]
    bounds = pack.get("bounds") or []
    out.append(
        "Bounds: " + ("; ".join(
            f"{b.get('name')} = {b.get('initial')}"
            + (f" ({b.get('initial_statement')})" if b.get("initial_statement") else "")
            for b in bounds if isinstance(b, dict)
        ) or "none")
    )
    dirs = [d.get("label") for d in pack.get("research_directions") or [] if isinstance(d, dict)]
    out.append("Research directions: " + (", ".join(str(d) for d in dirs if d) or "-"))
    for key, label in (("definitions", "Definitions"), ("known_implications", "Known implications")):
        val = pack.get(key)
        if val:
            out.append(f"{label}: {val if isinstance(val, str) else val!r}")
    out += ["", "Problem setup notes (NOTES.md):", (pack.get("notes") or "(none)").rstrip()]
    if fidelity is not None:
        out += [
            "",
            "Reporting agent's fidelity assessment (problem pack vs. original question): "
            + inner_fmt.FIDELITY_LABELS.get(fidelity or "", fidelity or "not stated")
            + (f". Note: {note}" if note else ""),
        ]
    if pack.get("path"):
        out.append(f"Problem pack file: {pack['path']} (SHA-256 {pack.get('sha256') or '-'})")
    return out


class Expansion:
    def __init__(self, cfg: Dict[str, Any], args, *, log: Callable[[str], None], confirm: Callable[[str, bool], bool]):
        from .cli import find_run
        from .loop import load_run_config
        from .questions import Store
        self.args, self.log, self.confirm = args, log, confirm
        self.run_dir = find_run(cfg, args.name).resolve()
        self.store = Store(self.run_dir)
        self.q = self.store.get(args.qid)
        if self.q is None:
            raise ConfigError(f"Question '{args.qid}' not found in run '{self.run_dir.name}'")
        self.qid = self.q["qid"]
        self.name = folder_name(self.qid, args.tag)
        self.dir = self.run_dir / "inner" / SCOPE / self.name
        self.task_base = f"{SCOPE}/{self.name}"
        self.pkg_cfg = cfg
        self.cfg, self.settings_from = expansion_config(cfg, load_run_config(self.run_dir), self.run_dir)
        self.settings = inner.settings(self.cfg)
        self.expl = self.store.exploration(self.qid)
        self.pdir = probe_dir_of(self.run_dir, self.qid)
        self.pj = read_json(self.pdir / "probe.json", None)
        self.rec = load(self.dir)

    def choose_mode(self) -> Tuple[str, str]:
        if self.args.fresh:
            return "fresh", "--fresh was specified"
        pj = self.pj
        if not isinstance(pj, dict):
            return "fresh", "no probe exists for this question"
        st = pj.get("state")
        if st in ("setup_failed", "setup_blocked"):
            return "fresh", f"the probe ended with {inner_fmt.END_LABELS.get(st, st)}, leaving no campaign to continue"
        if st != "reported":
            raise ConfigError(
                f"Probe for {self.qid} is not finished yet (state: {st}): wait for the run to complete it, "
                "or pass --fresh to start a new campaign"
            )
        if not (self.expl or {}).get("complete"):
            raise ConfigError(
                f"Exploration record for {self.qid} is not complete yet (checks still running): wait for the run "
                "to complete it, or pass --fresh to start a new campaign"
            )
        if not pj.get("pack"):
            return "fresh", "the probe has no approved problem pack"
        for other in expansions(self.run_dir):
            r = load(other) or {}
            if other.name != self.name and r.get("mode") == "continue" and r.get("continues") == _rel(self.run_dir, self.pdir):
                raise ConfigError(
                    f"The probe's campaign is already continued by expansion '{other.name}': use its --tag "
                    f"(directory {_rel(self.run_dir, other)}) to inspect or resume it, or pass --fresh to start a new campaign"
                )
        if pj.get("closed"):
            return "closed_in_probe", "the probe campaign already closed"
        return "continue", "a completed unclosed probe exists for this question"

    def auto(self) -> bool:
        if self.rec is not None:
            return bool(self.rec.get("auto_approve"))
        flag = getattr(self.args, "auto_approve", None)
        return bool(self.settings.get("expand_auto_approve")) if flag is None else bool(flag)

    def check_args(self, mode: str) -> None:
        a = self.args
        flag = getattr(a, "auto_approve", None)
        if self.rec is not None and flag is not None and bool(flag) != bool(self.rec.get("auto_approve")):
            raise ConfigError(
                f"Expansion '{self.name}' was created with "
                + ("automatic approval" if self.rec.get("auto_approve") else "manual review")
                + " and cannot change this setting; start a new expansion with a different --tag"
            )
        if self.auto() and (a.approve or a.revise is not None):
            raise ConfigError(
                "This expansion is configured for automatic approval (inner.expand_auto_approve or --auto-approve); "
                "--approve and --revise are not applicable"
            )
        if a.approve and not (a.by or "").strip():
            raise ConfigError("--approve requires --by <name> so reviewer attribution can be recorded")
        if sum(bool(x) for x in (a.review, a.approve, a.revise is not None)) > 1:
            raise ConfigError("At most one of --review, --approve, or --revise may be given at a time")
        if mode != "fresh":
            if a.revise is not None:
                raise ConfigError(
                    "The probe's problem setup is already approved and cannot be revised; use --fresh to start a new campaign"
                )
            if a.baseline:
                raise ConfigError(
                    "--baseline is only valid for fresh campaigns (--fresh); a continued campaign keeps its original baselines"
                )
        if self.rec is not None and a.baseline:
            given = sorted(_sha_file(Path(b)) for b in a.baseline)
            had = sorted(b.get("sha256") for b in self.rec.get("baselines") or [])
            if given != had:
                raise ConfigError(
                    "Baseline documents cannot be changed after an expansion is created; use a different --tag to start a new expansion"
                )

    def command(self) -> int:
        a = self.args
        qlock = FileLock(self.run_dir / "inner" / SCOPE / LOCKS / f"{self.qid}.lock",
                         f"{self.qid} is already being expanded by another command; only one expansion per question may run at a time")
        with qlock:
            if self.rec is not None:
                mode = self.rec["mode"]
                if a.fresh and mode != "fresh":
                    raise ConfigError(
                        f"Expansion '{self.name}' already exists with mode '{MODE_LABELS[mode]}'; "
                        "use a different --tag for a fresh campaign"
                    )
            else:
                mode, why = self.choose_mode()
                if not a.fresh and mode == "fresh":
                    self.log(f"Starting a fresh campaign ({why}).")
            self.check_args(mode)
            for b in a.baseline or []:
                if not Path(b).is_file():
                    raise ConfigError(f"Baseline document not found: {b}")
            self.check_engine(mode)
            if mode == "fresh":
                return self.fresh()
            return self.continued(mode)

    def check_engine(self, mode: str) -> None:
        if mode == "closed_in_probe":
            return
        if mode == "continue":
            camp = self.pdir / "campaign"
            own = read_json(self.dir / "probe.json", None) or {}
            built = own.get("campaign_engine") or (self.pj or {}).get("engine")
        else:
            camp = self.dir / "campaign"
            own = read_json(self.dir / "probe.json", None) or {}
            built = own.get("engine") or (self.rec or {}).get("engine")
        if not (camp / ".ramulus").is_dir():
            return
        tag = " --tag <new-tag>" if self.rec is not None or (self.dir / EXPANSION).exists() else ""
        where = (f"this run's configuration ({self.run_dir / 'config.json'})" if self.settings_from == "run"
                 else f"the package configuration ({config.config_path()})")
        change = inner.engine_change(
            self.cfg, built,
            what=f"{self.qid} " + ("probe" if mode == "continue" else f"expansion {self.name}"),
            camp=camp, where=where,
            fresh_hint=f"./qloop.sh expand --name {self.run_dir.name} --qid {self.qid} --fresh{tag}",
        )
        if change is not None:
            self.log("Note: " + change["note"])
            if self.rec is not None:
                done = self.rec.setdefault("engine_changes", [])
                if not done or done[-1].get("to") != change.get("to"):
                    done.append(change)
                    save(self.dir, self.rec)

    def show_probe_pack(self, mode: str) -> None:
        pj = self.pj or {}
        row = read_json(self.pdir / "row.json", {}) or {}
        d = row.get("inner") or {}
        self.log(f"# Expansion for {self.qid}: {MODE_LABELS[mode]}\n")
        by = probe_approver(pj)
        self.log(
            "Below is the engine's problem statement from the probe. "
            + (f"It was previously reviewed and approved by {by}; "
               if by else "It was auto-approved without human review; ")
            + "please review it before continuing.\n"
        )
        for line in pack_text(pj.get("pack") or {}, d.get("pack_fidelity"), d.get("pack_note")):
            self.log(line)
        tag = f" --tag {self.args.tag}" if self.args.tag else ""
        self.log("")
        if mode == "closed_in_probe":
            self.log(
                "The campaign already closed during the probe: after approval, no new tasks will run; "
                "expansion.json, closed_loop.md, and HUMAN_LOG.md will be generated from the probe's report and checks."
            )
        else:
            lim = self.settings["expand_limits"]
            n = self.args.tasks if self.args.tasks is not None else self.settings["expand_tasks"]
            self.log(
                f"After approval: concurrency limits will be updated to max_children={lim['max_children']}, "
                f"max_open_nodes={lim['max_open_nodes']} (min_open_nodes={lim['min_open_nodes']}), "
                + ("no research-task cap" if n is None else f"research-task budget {n}")
                + ", running until the campaign closes, becomes stuck, or is stopped."
            )
        self.log(
            f"To approve: ./qloop.sh expand --name {self.run_dir.name} --qid {self.qid}{tag} --approve --by <your-name>\n"
            "If the problem statement is unsuitable: an approved setup cannot be edited; use --fresh to start a new "
            "campaign with manual setup review."
        )

    def continued(self, mode: str) -> int:
        a = self.args
        rec = self.rec
        auto = self.auto()
        if rec is None and not a.approve and not auto:
            self.show_probe_pack(mode)
            return 0
        if rec is None:
            pack = (self.pj or {}).get("pack") or {}
            what = (
                "generate the three summary files without running any tasks"
                if mode == "closed_in_probe"
                else "continue the probe's campaign"
                + (", no research-task cap" if self._tasks() is None else f", research-task budget {self._tasks()}")
                + f", spend cap: {config.cap_text(self._cap())}"
            )
            who = (
                f"Auto-approving the probe's problem setup without review ({AUTO_SRC})"
                if auto else f"Approving the probe's problem setup as {a.by}"
            )
            if mode != "closed_in_probe" and not self.confirm(f"{who}; will {what}. Continue?", a.yes):
                return 2
            rec = self.new_record(mode)
            rec["continues"] = _rel(self.run_dir, self.pdir)
            self.rec = rec
            if auto:
                self.review("auto", by=None, pack_sha=pack.get("sha256"))
            else:
                self.review("approve", by=a.by, pack_sha=pack.get("sha256"))
        elif a.approve and not self.has_approval():
            self.review("approve", by=a.by, pack_sha=((self.pj or {}).get("pack") or {}).get("sha256"))
        if mode == "closed_in_probe":
            return self.finish_closed_in_probe()
        if a.review and rec.get("state") not in ("reported",):
            self.show_probe_pack(mode)
            return 0
        return self.drive()

    def fresh(self) -> int:
        a = self.args
        if self.rec is None:
            if a.approve or a.revise is not None or a.review:
                raise ConfigError(
                    f"Expansion '{self.name}' has not been created yet: run without --review/--approve/--revise first "
                    "so the setup task can draft the problem statement"
                )
            from .probe import estimate
            est = estimate(self.cfg, 0, setup=True)
            if self.auto():
                ask = (
                    f"Create a fresh engine campaign for {self.qid}: problem setup will be auto-approved without "
                    f"review ({AUTO_SRC}), then research will proceed ("
                    + ("no research-task cap" if self._tasks() is None else f"research-task budget {self._tasks()}")
                    + f"; spend cap: {config.cap_text(self._cap())}). Continue?"
                )
            else:
                ask = (
                    f"Create a fresh engine campaign for {self.qid} and run the setup task to draft the problem "
                    f"statement (~${est:.2f} USD), then pause for human review. Continue?"
                )
            if not self.confirm(ask, a.yes):
                return 2
            self.rec = self.new_record("fresh")
            for b in self.rec["baselines"]:
                if b.get("statement"):
                    program_line(
                        self.dir,
                        "No baseline documents specified: supplied question statement as problem-statement.md "
                        f"(no external literature; SHA-256 {str(b.get('sha256'))[:16]}...)",
                    )
                else:
                    program_line(self.dir, f"Specified baseline document {b['name']} (SHA-256 {b['sha256'][:16]}...)")
            if self.rec.get("auto_approve"):
                self.review("auto", by=None, pack_sha=None)
        p = self.make_probe()
        if p.state == "new" and not (self.dir / "question.md").is_file():
            self.prepare_fresh(p)
        stp = inner.setup_state(p.camp) if (p.camp / ".ramulus").is_dir() else None
        if self.rec.get("auto_approve") and not a.review:
            return self.drive(p)
        if a.review:
            if p.state in ("new", "drafting") and stp != "review":
                self.log("No draft is ready for review yet: re-run without flags to wait for drafting to complete.")
                return 0
            return self.print_review(p)
        if a.revise is not None:
            if stp != "review":
                raise ConfigError("No draft is currently awaiting review; run --review to check status")
            text = _text_or_file(a.revise)
            cand = (inner.campaign_json(p.camp).get("setup") or {}).get("candidate")
            pr = inner.pack_for_review(p.camp) or {}
            if not p.cli.revise(text):
                raise ConfigError("Engine rejected the revision feedback:\n" + _errors(p))
            self.review("revise", by=(a.by or "").strip() or None, pack_sha=pr.get("sha256"), feedback=text,
                        candidate=cand)
            p.save()
        elif a.approve:
            if p.state == "drafting" and stp == "review":
                pr = inner.pack_for_review(p.camp) or {}
                cand = (inner.campaign_json(p.camp).get("setup") or {}).get("candidate")
                ok = p.cli.approve()
                self.review("approve", by=a.by, pack_sha=pr.get("sha256"), candidate=cand,
                            refused=None if ok else _errors(p))
                p.save()
                if not ok:
                    self.log(
                        "Engine rejected this draft (validation failed):\n" + _errors(p)
                        + "\nUse --revise to provide feedback for a redraft."
                    )
                    return 2
            elif p.state in ("new", "drafting"):
                self.log("No draft is ready for approval yet: re-run without flags to wait for drafting to complete.")
                return 0
        elif p.state in ("approved", "running") and not self.has_approval():
            raise ConfigError("No human approval recorded for this expansion: run with --approve --by <name>")
        if p.state in ("new", "drafting") and not a.approve and stp == "review" and a.revise is None:
            return self.print_review(p)
        return self.drive(p)

    def prepare_fresh(self, p) -> None:
        from .explore import record_text, scout_brief
        from .questions import card
        from .probe import CONTEXT_NAME, title_of, type_line
        ip, info = inner_prompts(self.pkg_cfg, self.run_dir)
        q, expl = self.q, self.expl
        prev = self.previous_attempts()
        record = record_text(expl, suggestions=True) if (expl or {}).get("complete") else NO_RECORD
        if not (expl or {}).get("complete"):
            self.log("Note: this question does not yet have a complete exploration record; context will note that no record exists.")
        title = title_of(q)
        qtext = ip.question(title, q["statement"], type_line(q), CONTEXT_NAME)
        ctext = ip.render("context.md", {"title": title, "question": card(q), "scout_report": scout_brief((expl or {}).get("scout")),
                                         "proposer_notes": self.store.notes_prompt(self.qid), "previous_attempts": prev,
                                         "exploration_record": record})
        statement = None
        if any(b.get("statement") for b in self.rec["baselines"]):
            statement = ip.baseline(title, q["statement"], type_line(q))
        p.prepare(qtext, ctext, inner_version=info["prompts_version"], overrides=inner.overrides(self.cfg, "expand", self.run_dir),
                  baselines=[Path(b["path"]) for b in self.rec["baselines"] if not b.get("statement")],
                  statement=statement)
        self.rec["baselines"] = [dict(b) for b in p.st.get("baselines") or []]
        self.rec["templates"] = info
        save(self.dir, self.rec)

    def previous_attempts(self) -> str:
        from .explore import Explorer
        if not ((self.cfg.get("loop") or {}).get("explorer_sees_previous_attempts", True)):
            return "Not shown."
        ex = Explorer(SimpleNamespace(store=self.store, cfg=self.cfg))
        return ex.previous_attempts(self.q)

    def print_review(self, p) -> int:
        ok, out = p.cli.run("review", str(p.camp))
        self.log(out.rstrip() if ok else "(no output from engine review command:\n" + _errors(p) + ")")
        tag = f" --tag {self.args.tag}" if self.args.tag else ""
        base = f"./qloop.sh expand --name {self.run_dir.name} --qid {self.qid}{tag}"
        self.log(
            "\nAbove is the setup draft produced by the engine. Do not invoke `ramulus approve` or `ramulus revise` "
            "directly, or reviewer attribution will not be recorded.\n"
            f"Approve: {base} --approve --by <your-name>\n"
            f"Request revision: {base} --revise \"<feedback>\" (or a path to a file containing feedback) [--by <your-name>]"
        )
        self.rec["state"] = "review"
        save(self.dir, self.rec)
        return 0

    def _tasks(self) -> Optional[int]:
        from .cli import cap_value
        if self.args.tasks is not None:
            return cap_value(self.args.tasks)
        if self.rec is not None and "tasks" in self.rec:
            return self.rec["tasks"]
        return self.settings["expand_tasks"]

    def _cap(self) -> Optional[float]:
        from .cli import cap_value
        if self.args.max_usd is not None:
            return cap_value(self.args.max_usd)
        if self.rec is not None and "max_usd" in self.rec:
            return self.rec["max_usd"]
        return (self.cfg.get("budget") or {}).get("expand_max_usd")

    def new_record(self, mode: str) -> Dict[str, Any]:
        from .questions import card
        if self.dir.exists() and any(self.dir.iterdir()):
            raise ConfigError(
                f"Expansion directory {_rel(self.run_dir, self.dir)} is non-empty and has no {EXPANSION}; "
                "refusing to overwrite it -- choose a different --tag"
            )
        self.dir.mkdir(parents=True, exist_ok=True)
        baselines = []
        for b in self.args.baseline or []:
            bp = Path(b).resolve()
            baselines.append({"name": bp.name, "path": str(bp), "sha256": _sha_file(bp)})
        if mode == "fresh" and not baselines:
            baselines.append({"name": inner.STATEMENT_FILE, "path": str(self.dir / inner.STATEMENT_FILE),
                              "sha256": self._statement_sha(), "statement": True})
        rec = {"qid": self.qid, "name": self.name, "tag": self.args.tag, "mode": mode, "state": "new",
               "created_at": now_iso(), "updated_at": None, "qloop_version": __version__,
               "card": {"text": card(self.q), "title": self.q.get("title"), "statement": self.q.get("statement"),
                        "type": self.q.get("type") or ""},
               "provenance": provenance(self.run_dir, self.store, self.q),
               "scores": scoring(self.run_dir, self.store, self.q, self.expl),
               "exploration": exploration_summary(self.expl),
               "probe": probe_summary(self.run_dir, self.pdir), "continues": None,
               "baselines": baselines, "reviews": [], "auto_approve": self.auto(), "settings_from": self.settings_from,
               "inner_settings": self.settings, "templates": None, "engine": inner.engine_info(self.cfg),
               "overrides": None, "limits": None, "tasks": self._tasks(), "max_usd": self._cap(),
               "end_reason": None, "closed": None, "probe_json": None, "report": None, "checks": None,
               "status": None, "status_label": None, "usage": None, "seconds": None,
               "files": {"closed_loop": CLOSED_LOOP, "human_log": HUMAN_LOG}}
        save(self.dir, rec)
        start_human_log(self.dir, self.qid, _title(self.q))
        return rec

    def _statement_sha(self) -> Optional[str]:
        from .probe import title_of, type_line
        try:
            ip, _ = inner_prompts(self.pkg_cfg, self.run_dir)
            return hashlib.sha256(ip.baseline(title_of(self.q), self.q["statement"], type_line(self.q))
                                  .encode("utf-8")).hexdigest()
        except Exception:  # noqa: BLE001
            return None

    def has_approval(self) -> bool:
        return any((r.get("action") == "approve" and not r.get("refused")) or r.get("action") == "auto"
                   for r in (self.rec or {}).get("reviews") or [])

    def approved_by_person(self) -> bool:
        if any(r.get("action") == "approve" and not r.get("refused") for r in (self.rec or {}).get("reviews") or []):
            return True
        return (self.rec or {}).get("mode") != "fresh" and probe_approver(self.pj) is not None

    def review(self, action: str, *, by: Optional[str], pack_sha: Optional[str], feedback: Optional[str] = None,
               candidate: Optional[str] = None, refused: Optional[str] = None) -> None:
        entry = {"action": action, "by": by, "at": now_iso(), "pack_sha256": pack_sha, "candidate": candidate}
        if feedback is not None:
            entry["feedback"] = feedback
        if refused:
            entry["refused"] = refused
        self.rec.setdefault("reviews", []).append(entry)
        save(self.dir, self.rec)
        sha = f" (problem pack SHA-256 {pack_sha[:16]}...)" if pack_sha else ""
        if action == "auto":
            program_line(self.dir, f"Problem setup auto-approved without human review ({AUTO_SRC}){sha}")
        elif action == "approve":
            program_line(
                self.dir,
                f"{by} reviewed problem setup: "
                + (f"attempted approval, rejected by engine ({refused[:200]})" if refused else "approved")
                + sha,
            )
        else:
            program_line(
                self.dir,
                f"{by or '(unnamed reviewer)'} reviewed problem setup and requested revision{sha}: "
                + _one_line(feedback or "", 300) + " (full text in expansion.json)",
            )

    def make_probe(self):
        from .probe import Probe
        rec = self.rec
        lim = dict(self.settings["expand_limits"])
        continues = rec.get("continues")
        camp = self.pdir / "campaign" if rec["mode"] == "continue" else None
        since = int((self.pj or {}).get("journal_lines") or 0) if rec["mode"] == "continue" else 0
        p = Probe(cfg=self.cfg, run_dir=self.run_dir, runner=self.runner(), owner=self.dir,
                  task_id=f"{self.task_base}/campaign", kind="expand", qid=self.qid, scope=SCOPE, budget=self._tasks(),
                  limits=lim, at_budget=self.settings["at_budget"], auto_approve=bool(rec.get("auto_approve")),
                  camp=camp, since=since,
                  continues=continues, log=self.log, estimate_usd=0.0, label=f"{self.qid} (expansion {self.name})")
        if p.state not in ("cut", "reported") and p.st.get("probe_tasks") != p.budget:
            p.st["probe_tasks"] = p.budget
            p._event("budget", f"research-task budget {p.budget}")
            if (self.dir / "probe.json").is_file():
                p.save()
        return p

    def runner(self):
        if getattr(self, "_runner", None) is None:
            from .codex import Runner
            from .ledger import Ledger
            self.ledger = Ledger(self.cfg, self.run_dir, f"{SCOPE}/{self.name}", self._cap(), None,
                                 name=f"expansion {self.name} ")
            self._runner = Runner(self.cfg, self.run_dir, self.ledger, log=self.log)
        return self._runner

    def start_continue(self, p) -> None:
        pj = self.pj or {}
        pack = dict(pj.get("pack") or {})
        appr = [r for r in self.rec.get("reviews") or [] if r.get("action") == "approve" and not r.get("refused")]
        pack["approved_by_person"] = {"by": appr[-1]["by"], "at": appr[-1]["at"]} if appr else None
        ov = dict(pj.get("overrides") or {})
        ov["limits"] = dict(self.settings["expand_limits"])
        p.st.update(question_sha256=pj.get("question_sha256"), context_sha256=pj.get("context_sha256"),
                    inner_prompts_version=pj.get("inner_prompts_version"), overrides=ov, pack=pack,
                    baselines=pj.get("baselines") or [], probe_tasks=p.budget, campaign_engine=pj.get("engine"),
                    warnings=list(pj.get("warnings") or []))
        p._set("approved", "continues the probe's campaign, approved by a person")

    def drive(self, p=None) -> int:
        from .ledger import BudgetStop, FatalStop, Interrupted
        from .probe import CUT_STATES, SETUP_ENDS
        p = p or self.make_probe()
        rec = self.rec
        if rec["mode"] == "continue" and p.state == "new":
            self.start_continue(p)
        if p.state in ("approved", "running") and not p.st.get("limits_applied"):
            if p.cli.limits(self.settings["expand_limits"]):
                p.st["limits_applied"] = dict(self.settings["expand_limits"])
                p.save()
        if p.state == "running" and (p.st.get("paused_by") or p.st.get("root_starts")) and not p.st.get("cutting"):
            program_line(self.dir, "Resumed expansion via expand command")
        rec.update(overrides=p.st.get("overrides"), limits=p.st.get("limits_applied") or p.limits, state=p.state,
                   tasks=p.budget, max_usd=self._cap())
        save(self.dir, rec)
        if p.state not in CUT_STATES + SETUP_ENDS:
            self.log(
                f"Expansion {self.name}: {MODE_LABELS[rec['mode']]}, "
                + ("no research-task cap" if p.budget is None else f"research-task budget {p.budget}")
                + f", spend cap: {config.cap_text(self._cap())}. "
                f"To stop and generate the report: ./qloop.sh stop-task {self.task_base}/campaign --name {self.run_dir.name}"
            )
        try:
            state = p.drive()
        except BudgetStop as exc:
            self._halted(p, "budget")
            self.log(f"\nPaused: {exc}\nRaise the cap (--max-usd, or 'none' for unbounded) and re-run the same command to resume.")
            return 3
        except FatalStop as exc:
            self._halted(p, "fatal")
            self.log(f"\nStopped: {exc}\nResolve the issue and re-run the same command to resume.")
            return 4
        except (KeyboardInterrupt, Interrupted):
            self.runner().kill_all()
            self._halted(p, "interrupted")
            self.log("\nInterrupted. Re-run the same command to resume.")
            return 130
        if state is None:
            self.log("\nStopped. Re-run the same command to resume.")
            return 130
        rec["state"] = p.state
        save(self.dir, rec)
        if state == "review":
            return self.print_review(p)
        if state in SETUP_ENDS:
            rec.update(end_reason=p.st.get("end_reason") or state, closed=False, probe_json=p.st)
            save(self.dir, rec)
            self.log(
                f"Expansion {self.name} problem setup did not succeed ({inner_fmt.END_LABELS.get(state, state)}). "
                f"See {_rel(self.run_dir, self.dir)}/probe.json for details."
            )
            return 1
        if p.st.get("end_reason") == "stopped_by_user" and not rec.get("stop_logged"):
            program_line(self.dir, "Expansion stopped via stop-task (proceeding to report and verification checks)")
            rec["stop_logged"] = True
        try:
            done = self.report_and_checks(p)
        except BudgetStop as exc:
            self.log(f"\nPaused: {exc}\nRaise the cap (--max-usd) and re-run the same command to complete reporting and checks.")
            return 3
        except FatalStop as exc:
            self.log(f"\nStopped: {exc}\nResolve the issue and re-run the same command to complete reporting and checks.")
            return 4
        except (KeyboardInterrupt, Interrupted):
            self.runner().kill_all()
            self.log("\nInterrupted. Re-run the same command to complete reporting and checks.")
            return 130
        if not done:
            self.log("\nStopped. Re-run the same command to complete reporting and checks.")
            return 130
        self.write_files()
        self.log(
            f"\nExpansion {self.name} complete: {rec['status_label']}. "
            f"Record: {_rel(self.run_dir, self.dir)}/{EXPANSION}; "
            f"Closed-loop report: {_rel(self.run_dir, self.dir)}/{CLOSED_LOOP}; "
            f"Human log: {_rel(self.run_dir, self.dir)}/{HUMAN_LOG} (please fill in human contributions)."
        )
        return 0

    def _halted(self, p, kind: str) -> None:
        self.rec["state"] = p.state
        self.rec["paused_by"] = kind
        save(self.dir, self.rec)

    def report_and_checks(self, p) -> bool:
        from .explore import CLAIMS, Explorer, parse_audit, parse_check, record_text, scout_brief, status, status_label
        from .codex import answer_text
        from .probe import inner_row, report_spec, with_evidence
        from .questions import card
        from .topic import run_prompts
        rec = self.rec
        runner = self.runner()
        ip, info = inner_prompts(self.pkg_cfg, self.run_dir)
        rec["report_templates"] = info
        summary = p.summary(approved_by_person=self.approved_by_person())
        row = read_json(self.dir / "row.json", None)
        if not isinstance(row, dict):
            spec = report_spec(p, task_id=f"{self.task_base}/report", prompts=ip, q_card=card(self.q),
                               scout_report=scout_brief((self.expl or {}).get("scout")), summary=summary,
                               meta={"qid": self.qid, "explorer": "ramulus", "expansion": self.name})
            res = runner.run(spec)
            if res is None:
                return False
            row = inner_row(p, res=res, summary=summary, evidence_dir=self.dir / "evidence")
            write_json(self.dir / "row.json", row)
        check_claims = bool((self.cfg.get("loop") or {}).get("check_claims", True))
        ps = run_prompts(self.run_dir, (self.cfg.get("loop") or {}).get("explorers"))
        ex = Explorer(SimpleNamespace(cfg=self.cfg, prompts=ps, store=self.store, runner=runner, scope=SCOPE,
                                      dir=self.run_dir))
        qcard = card(self.q)
        if check_claims and row.get("outcome") in CLAIMS and "check" not in row:
            spec = with_evidence(ex._spec(f"{self.task_base}/check", "checker", "checker.md",
                                          {"question": qcard, "claim_outcome": row["outcome"],
                                           "claim_answer": row.get("answer") or "(none stated)",
                                           "claim_summary": row.get("summary", ""),
                                           "claim_evidence": row.get("evidence") or "(none given)"},
                                          check=lambda t: parse_check(t) is not None,
                                          meta={"qid": self.qid, "explorer": "ramulus"}), self.run_dir, row)
            r = runner.run(spec)
            if r is None:
                return False
            c = parse_check(answer_text(r)) if r.get("usable") else None
            row.update(check=c["check"] if c else None, check_reason=c["reason"] if c else "", check_task=r["task_id"])
            write_json(self.dir / "row.json", row)
        if row.get("outcome") == "SETTLED" and row.get("check") == "CONFIRMED" and "audit" not in row:
            if self.q.get("type") == "E" or not config.loop_switch(self.cfg, "second_check") or "auditor.md" not in ps.files:
                row.update(audit=None, audit_reason="", audit_skip="empirical" if self.q.get("type") == "E" else "off")
            else:
                spec = with_evidence(ex._spec(f"{self.task_base}/audit", "checker", "auditor.md",
                                              {"question": qcard, "claim_answer": row.get("answer") or "(none stated)",
                                               "claim_summary": row.get("summary", ""),
                                               "claim_evidence": row.get("evidence") or "(none given)"},
                                              check=lambda t: parse_audit(t) is not None,
                                              meta={"qid": self.qid, "explorer": "ramulus"}, kind="auditor"),
                                     self.run_dir, row)
                r = runner.run(spec)
                if r is None:
                    return False
                au = parse_audit(answer_text(r)) if r.get("usable") else None
                row.update(audit=au["audit"] if au else None, audit_reason=au["reason"] if au else "",
                           audit_skip=None if au else "failed", audit_task=r["task_id"])
            write_json(self.dir / "row.json", row)
        own = {"explorers": [row], "checks_on": check_claims}
        st = status(own, check_claims)
        own["status"] = st
        t = self.ledger.totals()
        p.st["usage_expansion"] = {"usd": t["usd"], "engine_usd": t["inner_usd"], "tasks": t["tasks"]}
        p._set("reported", "report and checks written")
        rec.update(state="reported", end_reason=p.st.get("end_reason"), closed=bool(p.st.get("closed")),
                   probe_json=p.st, report=row, record_text=record_text(own, parts=("exploration",)),
                   checks={k: row.get(k) for k in ("check", "check_reason", "check_task", "audit", "audit_reason",
                                                   "audit_skip", "audit_task")},
                   status=st, status_label=status_label(st, own),
                   usage={"usd": t["usd"], "engine_usd": t["inner_usd"], "report_and_checks_usd": round(t["usd"] - t["inner_usd"], 4),
                          "tasks": t["tasks"], "by_role": t["by_role"]},
                   seconds=row.get("seconds"))
        save(self.dir, rec)
        return True

    def finish_closed_in_probe(self) -> int:
        from .explore import record_text, status, status_label
        rec = self.rec
        if rec.get("state") == "reported":
            self.log(f"Expansion {self.name} is already complete: {_rel(self.run_dir, self.dir)}/{CLOSED_LOOP}")
            return 0
        row = next((e for e in (self.expl or {}).get("explorers") or [] if e.get("name") == "ramulus"), None) \
            or read_json(self.pdir / "row.json", {}) or {}
        check_claims = bool((self.cfg.get("loop") or {}).get("check_claims", True))
        own = {"explorers": [row], "checks_on": check_claims}
        st = status(own, check_claims)
        own["status"] = st
        pj = self.pj or {}
        rec.update(
            state="reported", end_reason=pj.get("end_reason"), closed=True, probe_json=None, report=row,
            record_text=record_text(own, parts=("exploration",)),
            checks={k: row.get(k) for k in ("check", "check_reason", "check_task", "audit", "audit_reason",
                                            "audit_skip", "audit_task")},
            status=st, status_label=status_label(st, own),
            usage={"usd": 0.0, "engine_usd": 0.0, "report_and_checks_usd": 0.0, "tasks": 0}, seconds=0.0,
            note="The campaign already closed during the probe; no new tasks were run and the report and checks "
                 "are reused from the probe (see report.task and checks).",
        )
        save(self.dir, rec)
        self.write_files()
        self.log(
            f"Expansion {self.name}: campaign already closed during probe; wrote "
            f"{_rel(self.run_dir, self.dir)}/{EXPANSION}, {CLOSED_LOOP}, and {HUMAN_LOG} "
            "(please fill in human contributions)."
        )
        return 0

    def write_files(self) -> None:
        write_text(self.dir / CLOSED_LOOP, closed_loop_md(self.run_dir, self.dir, self.rec, self.q, self.expl, self.pdir))
        start_human_log(self.dir, self.qid, _title(self.q))


def _title(q: Dict[str, Any]) -> str:
    from .probe import title_of
    return title_of(q)


def _errors(p) -> str:
    errs = p.st.get("errors") or []
    return (errs[-1].get("output") or "").strip() if errs else "(no output)"


def _one_line(text: str, n: int) -> str:
    t = " ".join(str(text).split())
    return t if len(t) <= n else t[:n] + "..."


def _text_or_file(value: str) -> str:
    p = Path(value).expanduser()
    if len(value) < 4096 and p.is_file():
        return p.read_text(encoding="utf-8")
    return value


def closed_loop_md(run_dir: Path, xdir: Path, rec: Dict[str, Any], q: Dict[str, Any], expl: Optional[Dict[str, Any]],
                   pdir: Path) -> str:
    from .explore import status_label
    from .questions import card_md
    from .report import candidate_lines
    from .util import fmt_score
    run_dir, xdir = Path(run_dir), Path(xdir)
    rel = lambda p: _rel(run_dir, p)  # noqa: E731
    xr = rel(xdir)
    prov = rec.get("provenance") or {}
    topic = prov.get("topic") or {}
    out = [
        f"# Closed-Loop Record: {q['qid']} {str(q.get('title') or '').strip()}",
        "",
        f"Run `{prov.get('run')}`, expansion `{rec.get('name')}` "
        f"({MODE_LABELS.get(rec.get('mode'), rec.get('mode'))}). Entries are presented in chronological order, "
        "citing their source files relative to the run directory.",
        "",
    ]
    out += ["## 1. Topic and Original Brief", ""]
    brief = run_dir / "topic" / "brief.md"
    if topic.get("name"):
        out.append(
            f"Topic pack `{topic.get('name')}` (version `{topic.get('pack_version') or '-'}`, from `run.json` `topic`). "
            "By convention, `brief.md` preserves the user's original topic statement; the full contents of "
            "`topic/brief.md` (including header comments describing its provenance) are reproduced verbatim below:"
        )
        try:
            out += ["", "```text", brief.read_text(encoding="utf-8").rstrip(), "```"]
        except OSError:
            out.append("(unable to read `topic/brief.md`)")
    else:
        out.append(
            "This run was created under a legacy layout without a topic pack or saved user brief "
            "(`topic` is absent from `run.json`); the topic was defined directly inside the run's `prompts/` directory."
        )
    out += ["", "## 2. Provenance, Candidates, and Revision History", ""]
    k = prov.get("loop")
    out.append(
        f"Run `{prov.get('run')}` (created `{prov.get('run_created_at') or '-'}`, qloop `{prov.get('qloop_version_of_run') or '-'}`; "
        "`run.json`). "
        + (f"Loop `L{int(k):02d}`" + (" (free loop: proposer worked without the domain map)" if prov.get("free_loop") else "") + "."
           if k is not None else "This question does not belong to a question loop (legacy round format or imported question).")
    )
    out += [x for x in candidate_lines(q)] + (
        [f"(see `from_candidate` and `screen_view` in `questions/{q['qid']}/question.json`)"]
        if candidate_lines(q) else []
    )
    for v in prov.get("chain") or []:
        made = v.get("revision") or {}
        line = (
            f"- `{v['qid']}`: "
            + ("initial proposal" if not v.get("parent") else f"revision {v.get('round')}, revised from `{v['parent']}`")
        )
        if v.get("change_note"):
            line += f"; change note: {v['change_note']}"
        if made.get("diagnosis"):
            line += f"; reviser diagnosis (`questions/{v['parent']}/revisions/`): {_one_line(made['diagnosis'], 600)}"
        out.append(line)
    out += ["", "## 3. Question Statement", "", f"(`questions/{q['qid']}/question.json`)", "", card_md(q).rstrip()]
    ex = rec.get("exploration") or {}
    out += ["", "## 4. Literature Scout Verdict", ""]
    if ex.get("scout_verdict"):
        out.append(
            f"{ex['scout_verdict']}: {ex.get('scout_summary') or '-'} "
            f"(`scout` in `questions/{q['qid']}/exploration.json`)"
        )
    else:
        out.append("No literature scout verdict recorded.")
    out += ["", "## 5. Preliminary Exploration (or Probe) and Independent Checks", ""]
    if not ex.get("complete"):
        out.append("This question does not yet have a complete exploration record.")
    else:
        if ex.get("skipped_exploration"):
            out.append("Literature scout determined the question was already answered; exploration was skipped per configuration.")
        for e in (expl or {}).get("explorers") or []:
            oc = e.get("outcome")
            who = f"{inner_fmt.what(e)} (ramulus)" if inner_fmt.has_inner(e) else f"Explorer {e.get('name')}"
            line = f"- {who}: outcome " + (f"{oc} ({OUTCOME_LABELS.get(oc, oc)})" if oc else "no report")
            if e.get("check") or e.get("check_task"):
                line += f"; first check: {e.get('check') or 'incomplete'}"
            if e.get("audit") or e.get("audit_skip"):
                line += f"; second check: {e.get('audit') or e.get('audit_skip')}"
            out.append(line + f" (task `{e.get('task') or '-'}`)")
            if inner_fmt.has_inner(e):
                out += ["  " + x for x in inner_fmt.lines(e, run_dir)]
        out.append(
            f"Post-exploration status: {ex.get('status_label') or '-'} "
            f"(`status` in `questions/{q['qid']}/exploration.json`)"
        )
    sc = rec.get("scores") or {}
    out += ["", "## 6. Scoring", ""]
    if sc.get("scored"):
        dims = ", ".join(f"{d} {fmt_score(x)}" for d, x in (sc.get("dims") or {}).items())
        out.append(
            f"Scoring version `{sc.get('version')}`: {fmt_score(sc.get('score'))} ({dims}); "
            f"deliverable: {sc.get('deliverable')}"
            + (f"; veto: {sc.get('veto')}" if sc.get("vetoed") else "")
            + f"; exploration status at scoring: {status_label(sc.get('status_at_scoring'))} "
            f"(`questions/{q['qid']}/scores/{sc.get('version')}.json`). Scores are not recalculated after expansion."
        )
    else:
        out.append(f"No score recorded under scoring version `{sc.get('version') or '-'}`.")
    out += ["", "## 7. Problem Setup Reviews", ""]
    reviews = rec.get("reviews") or []
    if rec.get("mode") in ("continue", "closed_in_probe"):
        pj0 = read_json(Path(pdir) / "probe.json", {}) or {}
        by = probe_approver(pj0)
        out.append(
            (f"The probe's problem setup was reviewed and approved by {by} ("
             if by else "The probe's problem setup was auto-approved by the engine without human review (")
            + f"`{rel(pdir)}/probe.json` `" + ("reviews" if by else "pack") + "`); "
            + ("no additional review occurred before expansion (auto-approved per configuration)."
               if rec.get("auto_approve") else "reviewed by a human prior to expansion:")
        )
    elif rec.get("auto_approve"):
        out.append("Problem setup for the fresh campaign was auto-approved per configuration without human review:")
    for r in reviews:
        if r.get("action") == "auto":
            out.append(
                f"- `{r.get('at')}`: auto-approved without human review (`inner.expand_auto_approve` or `--auto-approve`)"
                + (f"; problem pack SHA-256 `{r['pack_sha256']}`" if r.get("pack_sha256") else "")
            )
            continue
        what = (
            "approved" if r.get("action") == "approve" and not r.get("refused") else
            f"attempted approval, rejected by engine ({_one_line(r.get('refused') or '', 200)})"
            if r.get("action") == "approve" else
            f"requested revision: {_one_line(r.get('feedback') or '', 400)}"
        )
        out.append(
            f"- `{r.get('at')}`, {r.get('by') or '(unnamed reviewer)'}: {what}"
            + (f"; problem pack SHA-256 `{r['pack_sha256']}`" if r.get("pack_sha256") else "")
        )
    if not reviews:
        out.append("No review records.")
    out.append(f"(`reviews` in `{xr}/{EXPANSION}`)")
    for b in rec.get("baselines") or []:
        if b.get("statement"):
            out.append(
                f"Baseline: question statement only, no external literature "
                f"(generated `{b.get('name')}`, SHA-256 `{b.get('sha256') or '-'}`)"
            )
        else:
            out.append(f"User-specified baseline document: `{b['name']}` (SHA-256 `{b['sha256']}`)")
    out += ["", "## 8. Expansion Execution Summary (Tasks, Duration, and Cost)", ""]
    pj = rec.get("probe_json") or {}
    if rec.get("mode") == "closed_in_probe":
        out.append("The campaign already closed during the probe; the expansion ran no additional tasks and incurred $0.00.")
    else:
        c = pj.get("counts") or {}
        u = rec.get("usage") or {}
        out.append(
            f"Research tasks: {int(c.get('research_exits') or 0)} (expansion only); "
            f"active duration: {inner_fmt.duration_text(pj.get('seconds'))}; "
            f"estimated cost: ${float(u.get('usd') or 0):.2f} USD "
            f"(engine ${float(u.get('engine_usd') or 0):.2f}, report and checks ${float(u.get('report_and_checks_usd') or 0):.2f}); "
            f"end reason: {inner_fmt.END_LABELS.get(rec.get('end_reason') or '', rec.get('end_reason') or '-')} "
            f"(`{xr}/probe.json`, `usage` in `{xr}/{EXPANSION}`)."
        )
        sb = pj.get("stuck_by") or {}
        if sb.get("rule") == "fruitless_job_exits":
            out.append(
                f"Stuck trigger: {inner_fmt.KIND_LABELS.get(sb.get('kind'), sb.get('kind'))} job on node `{sb.get('target')}` "
                f"exited {sb.get('exits')} consecutive times without producing a result (`inner.fruitless_job_exits`), "
                f"causing the campaign to finalize as stuck; last log: `{sb.get('last_log') or '-'}` "
                f"(`stuck_by` in `{xr}/probe.json`)."
            )
    rc = inner_status.review_counts((pj or read_json(pdir / "probe.json", {}) or {}).get("nodes") or [])
    if rc["reviews"] or rc["trials"]:
        out.append(
            f"Trajectory reviews: {rc['reviews']} total ({rc['ADVANCED']} advanced, {rc['STALLED']} stalled); "
            f"trial criteria evaluated: {rc['trials']} ({rc['MET']} met, {rc['NOT_MET']} not met, {rc['UNRESOLVED']} unresolved) "
            f"(`nodes` in `{xr + '/probe.json' if pj else _rel(run_dir, pdir) + '/probe.json'}`; campaign-wide totals "
            "from periodic route reviews every 3rd node along a line)."
        )
    out += ["", "## 9. Conclusions Accepted by the Engine", ""]
    nodes = {x["node_id"]: x for x in (pj or read_json(pdir / "probe.json", {}) or {}).get("nodes") or []
             if isinstance(x, dict) and x.get("node_id")}
    acc = (pj or read_json(pdir / "probe.json", {}) or {}).get("accepted_nodes") or []
    src = f"{xr}/probe.json" if pj else f"{rel(pdir)}/probe.json"
    camp = (pj or {}).get("campaign_dir") or ((read_json(pdir / "probe.json", {}) or {}).get("campaign_dir"))
    if not acc:
        out.append(f"None (`accepted_nodes` in `{src}`).")
    for n in acc:
        x = nodes.get(n) or {}
        c = x.get("accepted_construction") or {}
        where = f"{camp}/{c['path']}" if c.get("path") and camp else f"{camp}/artifacts/{n}/"
        out.append(
            f"- `{n}` ({x.get('mathematical_verdict')}, {x.get('credibility')}): "
            f"{_one_line(x.get('claim') or '', 800)} File: `{where}`"
        )
    if acc:
        out.append(
            f"(`nodes` and `accepted_nodes` in `{src}`; 'accepted' means a proof or refutation judged credible "
            "by the campaign's internal independent checker and recorded by the engine.)"
        )
    out += ["", "## 10. Campaign Closure", ""]
    closed = rec.get("closed")
    closure = (pj or read_json(pdir / "probe.json", {}) or {}).get("closure")
    if isinstance(closure, dict):
        closure = ", ".join(x for x in (
            f"node {closure.get('node_id')}" if closure.get("node_id") else "",
            f"closure condition: {str(closure.get('statement')).rstrip('. ')}" if closure.get("statement") else "",
            f"at {closure.get('at')}" if closure.get("at") else "",
        ) if x)
    out.append(
        ("Closed" + (f" ({closure})" if closure else "") if closed else "Not closed")
        + f" (`closed`, `closure` in `{src}`)."
    )
    out += ["", "## 11. Post-Expansion Report and Independent Checks", ""]
    row = rec.get("report") or {}
    if row:
        oc = row.get("outcome")
        out.append(
            f"Reported outcome: {oc} ({OUTCOME_LABELS.get(oc, oc)}); "
            f"first check: {row.get('check') or 'not run'}"
            + (f" ({_one_line(row.get('check_reason') or '', 400)})" if row.get("check_reason") else "")
            + f"; second check: {row.get('audit') or row.get('audit_skip') or 'not run'}"
            + (f" ({_one_line(row.get('audit_reason') or '', 400)})" if row.get("audit_reason") else "")
            + f"; standalone row status: {rec.get('status_label') or '-'}."
        )
        if inner_fmt.has_inner(row):
            out += inner_fmt.lines(row, run_dir)
        out.append(
            f"(report task `{row.get('task') or '-'}`; check tasks `{row.get('check_task') or '-'}`, "
            f"`{row.get('audit_task') or '-'}`; `report` and `checks` in `{xr}/{EXPANSION}`)"
        )
        if rec.get("mode") == "closed_in_probe":
            out.append("This report and its checks are reused from the probe because the campaign had already closed.")
    else:
        out.append("No report yet.")
    out += ["", END_PARAGRAPH, ""]
    return "\n".join(out)


def _probe_rows(run_dir: Path) -> List[Dict[str, Any]]:
    from .explore import status, status_label
    from .questions import Store
    run_dir = Path(run_dir)
    stores = {"loop": Store(run_dir), "controls": Store(run_dir / "controls")}
    rows = []
    for scope_dir in sorted((run_dir / "inner").glob("*")) if (run_dir / "inner").is_dir() else []:
        if not scope_dir.is_dir() or scope_dir.name in ("bin",):
            continue
        store = stores.get(scope_dir.name, stores["loop"])
        for pj_path in sorted(scope_dir.glob("*/probe.json")):
            d = pj_path.parent
            pj = read_json(pj_path, {}) or {}
            kind = pj.get("kind") or "probe"
            xrec = load(d) if kind == "expand" else None
            qid = pj.get("qid") or d.name
            row = (xrec or {}).get("report") or {}
            if not row and kind == "probe":
                row = next((e for e in (store.exploration(qid) or {}).get("explorers") or [] if e.get("name") == "ramulus"),
                           None) or read_json(d / "row.json", None) or {}
            q = store.get(qid) or {}
            own = {"explorers": [row]} if row else None
            st = status(own) if own else None
            usage_usd = float((pj.get("usage") or {}).get("usd") or 0.0) + float((row.get("inner") or {}).get("report_usd") or 0.0)
            if xrec and xrec.get("usage"):
                usage_usd = float(xrec["usage"].get("usd") or 0.0)
            audit = pj.get("audit") or {}
            rows.append({"kind": kind, "scope": scope_dir.name, "qid": qid, "title": str(q.get("title") or "").strip(),
                         "dir": _rel(run_dir, d),
                         "state": pj.get("state"), "research_tasks": int((pj.get("counts") or {}).get("research_exits") or 0),
                         "seconds": pj.get("seconds") if pj.get("seconds") is not None else pj.get("active_seconds"),
                         "usd": round(usage_usd, 4), "end_reason": pj.get("end_reason"), "closed": bool(pj.get("closed")),
                         "outcome": row.get("outcome"), "status": st, "status_label": status_label(st, own) if st else "-",
                         "audit_violations": int(audit.get("violations") or 0), "mode": (xrec or {}).get("mode"),
                         "baselines": inner.baseline_label(pj.get("baselines") or [])})
    for d in expansions(run_dir):
        xrec = load(d) or {}
        if xrec.get("mode") == "closed_in_probe":
            row = xrec.get("report") or {}
            q = stores["loop"].get(xrec.get("qid")) or {}
            rows.append({"kind": "expand", "scope": SCOPE, "qid": xrec.get("qid"), "title": str(q.get("title") or "").strip(),
                         "dir": _rel(run_dir, d), "state": xrec.get("state"), "research_tasks": 0, "seconds": 0.0,
                         "usd": 0.0, "end_reason": xrec.get("end_reason"), "closed": True, "outcome": row.get("outcome"),
                         "status": xrec.get("status"), "status_label": xrec.get("status_label") or "-", "audit_violations": 0,
                         "mode": "closed_in_probe"})
    return rows


def summary(run_dir: Path) -> Dict[str, Any]:
    from collections import Counter
    rows = _probe_rows(run_dir)
    probes = [r for r in rows if r["kind"] == "probe" and r.get("scope") != "controls"]
    ctl = [r for r in rows if r["kind"] == "probe" and r.get("scope") == "controls"]
    exps = [r for r in rows if r["kind"] == "expand"]
    return {"run": Path(run_dir).name, "questions": len({r["qid"] for r in probes}), "probes": probes,
            "control_probes": ctl, "expansions": exps,
            "end_reasons": dict(Counter(r["end_reason"] or r["state"] for r in probes)),
            "outcomes": dict(Counter(r["outcome"] or "-" for r in probes)),
            "statuses": dict(Counter(r["status"] or "-" for r in probes)),
            "expanded": sorted({r["qid"] for r in exps}), "closed_in_expansion": sorted({r["qid"] for r in exps if r["closed"]}),
            "audit_flags": [r["dir"] for r in rows if r["audit_violations"]]}


def summary_md(s: Dict[str, Any]) -> str:
    from .explore import STATUS_LABELS
    from collections import Counter
    out = [
        f"# Inner Engine Summary: Run {s['run']}",
        "",
        f"Questions explored with the inner engine: {s['questions']} (one probe each).",
        "",
    ]
    bases = Counter(r.get("baselines") or "no baseline recorded" for r in s["probes"])
    if bases:
        out.insert(3, "Probe baselines: " + "; ".join(f"{k} ({v})" for k, v in sorted(bases.items())) + ".")
    if s["probes"]:
        out.append("Probe end reasons: " + ", ".join(
            f"{inner_fmt.END_LABELS.get(k, k)} ({v})" for k, v in sorted(s["end_reasons"].items())
        ))
        out.append("Reported outcomes: " + ", ".join(
            f"{k} ({OUTCOME_LABELS.get(k, k)}): {v}" for k, v in sorted(s["outcomes"].items())
        ))
        out.append("Post-check statuses (inner row only): " + ", ".join(
            f"{STATUS_LABELS.get(k, k)} ({v})" for k, v in sorted(s["statuses"].items())
        ))
    if s.get("control_probes"):
        out.append(
            f"Control probes run through the inner engine: {len(s['control_probes'])} "
            "(via inner.controls or `controls --inner`), included in the table below."
        )
    out.append(
        "Expanded questions: " + (", ".join(s["expanded"]) or "none")
        + "; closed in expansion: " + (", ".join(s["closed_in_expansion"]) or "none")
    )
    if s["audit_flags"]:
        out += [
            "",
            "**Engine audit reported policy violations (write-scope enforcement relies on audit when sandboxing is unavailable):** "
            + ", ".join(f"{d}/engine_audit.json" for d in s["audit_flags"]),
        ]
    out += [
        "",
        "| Kind | QID | Title | Research Tasks | Duration | Cost (USD) | End Reason | Outcome | Status | Directory |",
        "|" + "---|" * 10,
    ]
    for r in s["probes"] + (s.get("control_probes") or []) + s["expansions"]:
        kind = (
            ("control probe" if r.get("scope") == "controls" else "probe")
            if r["kind"] == "probe"
            else ("expansion (closed in probe)" if r.get("mode") == "closed_in_probe" else "expansion")
        )
        out.append(
            f"| {kind} | {r['qid']} | {r['title'].replace('|', '/')[:80]} | {r['research_tasks']} | "
            f"{inner_fmt.duration_text(r['seconds'] or 0)} | {r['usd']:.2f} | "
            f"{inner_fmt.END_LABELS.get(r['end_reason'] or '', r['end_reason'] or r['state'] or '-')} | "
            f"{r['outcome'] or '-'} | {r['status_label']} | {r['dir']}"
            + (" [AUDIT VIOLATION]" if r["audit_violations"] else "") + " |"
        )
    return "\n".join(out) + "\n"


def campaigns(run_dir: Path) -> List[Tuple[Path, Path]]:
    run_dir = Path(run_dir)
    out, seen = [], set()
    for pj_path in sorted((run_dir / "inner").glob("*/*/probe.json")) if (run_dir / "inner").is_dir() else []:
        pj = read_json(pj_path, {}) or {}
        camp = run_dir / pj["campaign_dir"] if pj.get("campaign_dir") else pj_path.parent / "campaign"
        if (camp / ".ramulus").is_dir() and camp.resolve() not in seen:
            seen.add(camp.resolve())
            out.append((pj_path.parent, camp))
    return out


READ_ONLY_COMMANDS = ("review", "status", "report", "audit", "doctor")


def engine_command(cfg: Dict[str, Any], run_dir: Path, project: str, args: List[str],
                   log: Callable[[str], None]) -> int:
    from .loop import load_run_config
    from .report import run_busy
    import sys as _sys
    run_dir = Path(run_dir)
    rel = project.strip().strip("/")
    owner = run_dir / "inner" / rel
    pj = read_json(owner / "probe.json", None) if rel and ".." not in Path(rel).parts else None
    if not isinstance(pj, dict):
        found = [_rel(run_dir / "inner", d) for d, _ in campaigns(run_dir)]
        raise ConfigError(
            f"`inner/{rel}` in run '{run_dir.name}' is not a valid campaign owner (missing probe.json). "
            f"Available campaigns: {', '.join(found) or 'none'} "
            "(use `loop/<QID>`, `controls/<QID>`, or `expand/<folder>`)"
        )
    if not args:
        raise ConfigError(
            "Provide an engine command after `--`, e.g. "
            "`./qloop.sh inner --name RUN --engine loop/Q003 -- sync-protocol --renew-queued`. "
            f"Available commands: {', '.join(inner.PASSTHROUGH_COMMANDS)}"
        )
    cmd, rest = args[0], list(args[1:])
    if cmd in ("approve", "revise"):
        raise ConfigError(
            f"`ramulus {cmd}` cannot be passed through directly because reviewer attribution must be recorded. "
            f"For probes use `./qloop.sh inner --name {run_dir.name} --{cmd} <QID>`; "
            "for expansions use `./qloop.sh expand ... --approve/--revise`"
        )
    if cmd not in inner.PASSTHROUGH_COMMANDS:
        raise ConfigError(
            f"'{cmd}' is not an allowed passthrough engine command. "
            f"Available commands: {', '.join(inner.PASSTHROUGH_COMMANDS)}"
        )
    camp = run_dir / pj["campaign_dir"] if pj.get("campaign_dir") else owner / "campaign"
    if not (camp / ".ramulus").is_dir():
        raise ConfigError(f"Campaign for inner/{rel} has not been initialized yet (missing .ramulus/ in {_rel(run_dir, camp)})")
    if cmd not in READ_ONLY_COMMANDS:
        busy = run_busy(run_dir) if pj.get("kind") != "expand" else held(owner / ".lock")
        if busy:
            log(
                f"inner/{rel} is currently active ({'run' if pj.get('kind') != 'expand' else 'expansion'} lock held): "
                f"`ramulus {cmd}` mutates campaign state and cannot run concurrently. Stop the active process first "
                f"(via stop-task or Ctrl-C). Read-only commands ({', '.join(READ_ONLY_COMMANDS)}) may be run now."
            )
            return 5
    rcfg, _ = expansion_config(cfg, load_run_config(run_dir), run_dir)
    change = inner.engine_change(
        rcfg, pj.get("campaign_engine") or pj.get("engine"), what=f"inner/{rel}", camp=camp,
        fresh_hint=f"./qloop.sh expand --name {run_dir.name} --qid {pj.get('qid') or '<QID>'} --fresh"
        + (" --tag <new-tag>" if pj.get("kind") == "expand" else ""),
    )
    if change is not None:
        log("Note: " + change["note"])
    line = ["ramulus", cmd, _rel(run_dir, camp), *rest]
    try:
        r = inner.call([_sys.executable, "-m", "ramulus", cmd, str(camp), *rest],
                       env=inner.engine_env(rcfg, run_dir, owner), cwd=owner)
        code, text = r.returncode, ((r.stdout or "") + (r.stderr or "")).rstrip()
    except (OSError, TimeoutError) as exc:
        code, text = None, str(exc)
    except Exception as exc:  # noqa: BLE001
        code, text = None, f"{type(exc).__name__}: {exc}"
    if text:
        log(text)
    pj = read_json(owner / "probe.json", {}) or {}
    pj.setdefault("events", []).append({"at": now_iso(), "what": "engine_command",
                                        "note": " ".join(line) + f" (exit {code}; by `qloop inner --engine`)"})
    if change is not None:
        pj.setdefault("engine_changes", []).append(change)
    write_json(owner / "probe.json", pj)
    if pj.get("kind") == "expand" and (owner / HUMAN_LOG).exists() and cmd not in READ_ONLY_COMMANDS:
        program_line(owner, "Executed via `inner --engine`: " + " ".join(line) + f" (exit {code})")
    log(f"({' '.join(line)}: exit {code}; recorded in inner/{rel}/probe.json events)")
    return 0 if code == 0 else 1


def stop_all(cfg: Dict[str, Any], run_dir: Path, log: Callable[[str], None]) -> int:
    from .loop import load_run_config
    from .report import run_busy
    run_dir = Path(run_dir)
    if run_busy(run_dir):
        log(
            f"Run '{run_dir.name}' is currently active (run lock held); that process manages its own probes. "
            f"To stop one probe, use `./qloop.sh stop-task <task> --name {run_dir.name}` (`status` lists active tasks); "
            "to stop the entire run, press Ctrl-C in its terminal."
        )
        return 5
    busy = [p for p in expansion_locks(run_dir) if held(p)]
    if busy:
        log(
            "Active expansion lock(s) detected: "
            + ", ".join(_rel(run_dir, p.parent) if p.name == ".lock" else p.stem for p in busy)
            + f". Stop an expansion with `./qloop.sh stop-task expand/<folder>/campaign --name {run_dir.name}` "
            "or press Ctrl-C in its terminal."
        )
        return 5
    rcfg, _ = expansion_config(cfg, load_run_config(run_dir), run_dir)
    found = campaigns(run_dir)
    if not found:
        log(f"Run '{run_dir.name}' has no inner-engine campaigns.")
        return 0
    n_stopped = 0
    skipped = 0
    for owner, camp in found:
        pj0 = read_json(owner / "probe.json", {}) or {}
        try:
            change = inner.engine_change(rcfg, pj0.get("campaign_engine") or pj0.get("engine"),
                                         what=_rel(run_dir, owner), camp=camp)
        except inner.EngineChanged as exc:
            log(f"{_rel(run_dir, camp)}: skipped. {exc}")
            skipped += 1
            continue
        if change is not None:
            log("Note: " + change["note"])
        cli = inner.EngineCLI(rcfg, run_dir, owner, camp)
        paused = True
        if not inner.is_closed(camp):
            paused = cli.pause()
        stopped = []
        for jid in inner.live_jobs(camp):
            if cli.stop(jid):
                stopped.append(jid)
        n_stopped += len(stopped)
        pj_path = owner / "probe.json"
        pj = read_json(pj_path, None)
        if isinstance(pj, dict) and pj.get("state") not in ("cut", "reported", "setup_failed", "setup_blocked"):
            pj.setdefault("events", []).append({"at": now_iso(), "what": "inner_stop",
                                                "note": f"paused by `inner --stop`; stopped {', '.join(stopped) or 'no job'}"})
            pj["paused_by"] = {"kind": "inner_stop", "at": now_iso()}
            pj.setdefault("halt_stopped", []).extend(j for j in stopped if j not in (pj.get("halt_stopped") or []))
            write_json(pj_path, pj)
        if pj and pj.get("kind") == "expand" and (owner / HUMAN_LOG).exists():
            program_line(
                owner,
                "Paused campaign via `inner --stop`" + (f"; stopped running jobs {', '.join(stopped)}" if stopped else ""),
            )
        log(
            f"{_rel(run_dir, camp)}: "
            + ("paused" if paused else f"pause failed (see errors in {_rel(run_dir, owner)}/probe.json)")
            + (f"; stopped running jobs {', '.join(stopped)}" if stopped else "; no running jobs")
        )
        if cli.errors and isinstance(pj, dict):
            pj = read_json(pj_path, {}) or {}
            pj.setdefault("errors", []).extend(cli.errors)
            write_json(pj_path, pj)
    log(
        f"Stopped {n_stopped} running job(s) in total. Re-run `run` (or `expand`) to resume; "
        "the system will run resume, unpause, and restart the root controller."
        + (f" Skipped {skipped} campaign(s) created by another engine version (see above); "
           "stop them with `inner --stop` in the package that created them." if skipped else "")
    )
    return 0
