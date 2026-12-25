"""Inner probe: handing a single question from the outer loop to the Ramulus engine as a compact campaign."""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import socket
import subprocess
import threading
import time
from dataclasses import replace
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional

from . import config, inner, inner_fmt, inner_status, inner_usage, usage
from .config import ConfigError
from .codex import SALVAGE_ON, TaskSpec, answer_text
from .inner_fmt import END_LABELS, KIND_LABELS
from .ledger import BudgetStop, Crashed, FatalStop, Stop
from .templates import network_rule
from .util import last_json, now_iso, read_json, write_json, write_text
from .watch import STOP_FILE, GroupActivity, engine_internal

RUNNING_FILE = "running.json"

STATES = ("new", "drafting", "approved", "running", "cut", "reported", "setup_failed", "setup_blocked")
SETUP_ENDS = ("setup_failed", "setup_blocked")
CUT_STATES = ("cut", "reported")
END_REASONS = ("closed", "budget", "stopped_by_user", "stuck", "root_failed")
CONTEXT_NAME = inner.CONTEXT_FILE
FIRST_ATTEMPT = "None: this is the first attempt at the question."
FIDELITY = ("same", "narrower", "broader", "different")
SUBMITTED_WAIT = 300
ROOT_STOP_WAIT = 40
APPROVAL_WAIT = 60
REVIEW_FILE = "SETUP_REVIEW.md"
REVIEW_REQUEST = "review/request.json"
AUTO_REDRAFT = ("The previous problem_setup child did not leave a draft of the problem pack that passes validation. "
                "Draft the problem pack from the research question as your role contract asks, and submit it only "
                "once its check reports no problems.")
RESTART_DRAFT = ("The previous problem_setup child was stopped from outside before it finished. Draft the problem "
                 "pack from the research question as your role contract asks.")
STATE_LABELS = {
    "new": "preparing briefing files",
    "drafting": "drafting problem statement",
    "approved": "problem statement approved",
    "running": "researching",
    "cut": "finalized",
    "reported": "reported",
    "setup_failed": "setup failed",
    "setup_blocked": "setup blocked by capacity",
    "review": "draft awaiting review",
}
NODE_ID = re.compile(r"^N?0*(\d{1,6})$")


def _sha(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _one_line(text: Any, n: int = 300) -> str:
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= n else s[: n - 1] + "..."


def _strs(x: Any) -> List[str]:
    if isinstance(x, list):
        return [str(v).strip() for v in x if str(v).strip()]
    return [str(x).strip()] if isinstance(x, str) and x.strip() else []


def node_id(x: Any) -> str:
    s = str(x).strip().upper()
    m = NODE_ID.match(s)
    return f"N{int(m.group(1)):04d}" if m else s


def halt_kind(exc: Optional[BaseException]) -> str:
    if isinstance(exc, BudgetStop):
        return "budget"
    if isinstance(exc, FatalStop):
        return "fatal"
    if isinstance(exc, Crashed):
        return "crashed"
    return "interrupted"


_active: Dict[str, "Probe"] = {}
_active_lock = threading.Lock()
_slots: Dict[int, threading.BoundedSemaphore] = {}


def halt_all(exc: Optional[BaseException]) -> None:
    with _active_lock:
        items = list(_active.values())
    for p in items:
        try:
            p.halt(exc)
        except Exception:  # noqa: BLE001
            pass


def active() -> List["Probe"]:
    with _active_lock:
        return list(_active.values())


def _slot(runner, n: int) -> threading.BoundedSemaphore:
    with _active_lock:
        key = id(runner)
        if key not in _slots:
            _slots[key] = threading.BoundedSemaphore(max(1, int(n)))
        return _slots[key]


def estimate(cfg: Dict[str, Any], budget: Optional[int], *, setup: bool = True) -> float:
    def one(kind: str, role: str) -> float:
        try:
            return config.task_estimate(cfg, kind, config.inner_model(cfg, role))
        except config.ConfigError:
            return config.task_estimate(cfg, kind)
    n = 15 if budget is None else int(budget)
    return (one("inner_setup", "problem_setup") if setup else 0.0) + n * one("inner_job", "constructor")


class Probe:
    def __init__(self, *, cfg: Dict[str, Any], run_dir: Path, runner, owner: Path, task_id: str, kind: str,
                 qid: str, scope: str, budget: Optional[int], limits: Dict[str, int], at_budget: str,
                 auto_approve: bool = True, camp: Optional[Path] = None, since: int = 0,
                 continues: Optional[str] = None, log: Callable[[str], None] = print, ledger=None,
                 estimate_usd: float = 0.0, label: Optional[str] = None):
        self.cfg = cfg
        self.settings = inner.settings(cfg)
        self.run_dir = Path(run_dir).resolve()
        self.runner = runner
        self.ledger = ledger if ledger is not None else getattr(runner, "ledger", None)
        self.dir = Path(owner).resolve()
        self.camp = Path(camp).resolve() if camp is not None else self.dir / "campaign"
        self.task_id = task_id
        self.task_dir = self.run_dir / "tasks" / task_id
        self.kind, self.qid, self.scope = kind, qid, scope
        self.budget = None if budget is None else int(budget)
        self.limits, self.at_budget = dict(limits), at_budget
        self.auto_approve = auto_approve
        self.log = log
        self.estimate_usd = float(estimate_usd)
        self.label = label or qid
        self.poll_s = max(0.2, float(self.settings["poll_seconds"]))
        self.stuck_m = config.stuck_minutes(cfg)
        self.st = read_json(self.dir / "probe.json", None) or self._fresh(since, continues)
        self.since = int(self.st.get("since") or 0)
        self.cli = inner.EngineCLI(cfg, self.run_dir, self.dir, self.camp, errors=self.st.setdefault("errors", []))
        self.proc: Optional[subprocess.Popen] = None
        self.proc_log = None
        self.halted = False
        self._halt_lock = threading.Lock()
        self.t_active = time.time()
        self.session_started = now_iso()
        self.reserved = False
        self.whole: Optional[GroupActivity] = None
        self.whole_last = time.monotonic()
        self.jw: Dict[str, List[Any]] = {}
        self.err_marks = self._error_marks()
        self.journal_mark = len(inner.journal(self.camp))
        self._review_seen: Dict[str, float] = {}

    def _rel(self, p: Path) -> str:
        try:
            return Path(p).resolve().relative_to(self.run_dir).as_posix()
        except ValueError:
            return str(p)

    def _fresh(self, since: int, continues: Optional[str]) -> Dict[str, Any]:
        return {"qid": self.qid, "scope": self.scope, "kind": self.kind, "state": "new", "created_at": now_iso(),
                "ended_at": None, "end_reason": None, "seconds": None, "paused_by": None, "errors": [], "events": [],
                "question_sha256": None, "context_sha256": None, "inner_prompts_version": None,
                "engine": inner.engine_info(self.cfg), "overrides": None, "probe_tasks": self.budget,
                "limits": self.limits, "at_budget": self.at_budget, "auto_approve": self.auto_approve,
                "campaign_dir": self._rel(self.camp), "continues": continues, "since": int(since or 0),
                "baselines": [], "pack": None, "counts": {}, "nodes": [], "accepted_nodes": [], "bounds": [],
                "closed": False, "closure": None, "campaign_status": None, "frontier": [], "audit": None,
                "usage": None, "journal_lines": None, "stuck_jobs": [], "root_starts": 0, "root_restarts": 0,
                "restarts_in_a_row": 0, "exits_at_root_start": None, "active_seconds": 0.0, "cutting": None,
                "owned_jobs": None, "unprocessed_at_cut": [], "processed_by_operator": [], "auto_redrafts": 0,
                "setup_restarts": 0, "halt_stopped": [], "approve_tried": [], "reviews": []}

    @property
    def state(self) -> str:
        return self.st["state"]

    def save(self) -> None:
        write_json(self.dir / "probe.json", self.st)

    def _event(self, what: str, note: str = "") -> None:
        self.st.setdefault("events", []).append({"at": now_iso(), "what": what, "note": note})

    def _set(self, state: str, note: str = "") -> None:
        self.st["state"] = state
        self._event(state, note)
        self.save()

    def _add_active(self) -> None:
        now = time.time()
        self.st["active_seconds"] = round(float(self.st.get("active_seconds") or 0) + (now - self.t_active), 1)
        self.t_active = now

    def say(self, text: str) -> None:
        try:
            self.log(f"  {self.task_id}: {text}")
        except Exception:  # noqa: BLE001
            pass

    def prepare(self, question: str, context: str, *, inner_version: str, overrides: Dict[str, Any],
                baselines: Optional[List[Path]] = None, note: str = "", context_as_baseline: bool = False,
                statement: Optional[str] = None) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        write_text(self.dir / "question.md", question)
        write_text(self.dir / "context.md", context)
        bases = []
        if statement is not None:
            write_text(self.dir / inner.STATEMENT_FILE, statement)
            bases.append({"path": str(self.dir / inner.STATEMENT_FILE), "sha256": _sha(statement),
                          "name": inner.STATEMENT_FILE, "statement": True})
        bases += [{"path": str(b), "sha256": _path_sha(b), "name": Path(b).name} for b in baselines or []]
        if context_as_baseline:
            bases.append({"path": str(self.dir / "handover" / CONTEXT_NAME), "sha256": _sha(context), "name": CONTEXT_NAME,
                          "context": True})
        self.st.update(question_sha256=_sha(question), context_sha256=_sha(context), inner_prompts_version=inner_version,
                       overrides=overrides, note=note, baselines=bases, context_as_baseline=bool(context_as_baseline))
        self._set("new", "briefing files written")

    def _build(self) -> None:
        if (self.camp / ".ramulus" / "campaign.json").is_file():
            self._set("drafting", "the campaign was already built")
            return
        if self.camp.exists() and any(self.camp.iterdir()):
            aside = self.camp.with_name(f"campaign.incomplete-{time.strftime('%Y%m%d-%H%M%S')}")
            self.camp.rename(aside)
            self.st["errors"].append({"at": now_iso(), "command": "build", "returncode": None,
                                      "output": f"an incomplete campaign folder was moved to {aside.name}"})
        handover = self.dir / "handover"
        handover.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(self.dir / "context.md", handover / CONTEXT_NAME)
        bases = [Path(b["path"]) for b in self.st.get("baselines") or []]
        ctx: Optional[Path] = handover / CONTEXT_NAME
        if self.st.get("context_as_baseline"):
            ctx = None
        self.cli.new(self.dir / "question.md", self.st["overrides"], context=ctx,
                     baselines=bases, auto_approve=self.auto_approve, start=True, note=self.st.get("note") or "")
        self.say("Created engine campaign; setup task is drafting the problem statement")
        self._set("drafting", "campaign built")

    def _run_stopping(self) -> bool:
        return self.runner is not None and self.runner.stop_exc is not None

    def stop_requested(self) -> bool:
        return (self.task_dir / STOP_FILE).exists()

    def _sleep(self, seconds: float) -> None:
        end = time.monotonic() + seconds
        while time.monotonic() < end:
            if self._run_stopping() or self.stop_requested() or self.halted:
                return
            time.sleep(min(0.5, max(0.0, end - time.monotonic())))

    def exits(self) -> int:
        return inner.research_exits(self.camp, self.since)

    def _logs(self) -> List[Path]:
        r = self.camp / ".ramulus"
        return sorted(r.glob("jobs/J*/logs/attempt*.jsonl")) + sorted(r.glob("root/turn*.jsonl"))

    def _error_marks(self) -> Dict[str, Any]:
        out = {}
        for p in self._logs():
            s = usage.read_exec_log(p)
            out[str(p)] = (len(s["model_errors"]), len(s["fatal_errors"]))
        for p in self._stderr_logs():
            out[str(p)] = len(self._launcher_failures(p))
        return out

    def _stderr_logs(self) -> List[Path]:
        r = self.camp / ".ramulus"
        return sorted(r.glob("jobs/J*/logs/attempt*.stderr")) + sorted(r.glob("root/turn*.stderr"))

    @staticmethod
    def _launcher_failures(p: Path) -> List[str]:
        try:
            text = p.read_text(encoding="utf-8", errors="replace")
        except OSError:
            return []
        return [line.strip() for line in text.splitlines() if inner.LAUNCHER_FAILURE in line]

    def _check_fatal(self) -> None:
        why = None
        for p in self._logs():
            s = usage.read_exec_log(p)
            m0, f0 = self.err_marks.get(str(p), (0, 0))
            if len(s["model_errors"]) > m0:
                why = (f"Model unavailable (Codex error in engine task): {s['model_errors'][-1]}", p)
                break
            if len(s["fatal_errors"]) > f0:
                why = (f"Non-retryable Codex error (e.g., invalid API key, quota exhausted, or spend limit reached): "
                       f"{s['fatal_errors'][-1]}", p)
                break
        if why is None:
            for p in self._stderr_logs():
                lines = self._launcher_failures(p)
                if len(lines) > int(self.err_marks.get(str(p), 0) or 0):
                    why = ("Engine launcher failed to start Codex: " + lines[-1]
                           + ". Resolve the cause (e.g., verify codex_bin exists and is executable) and re-run the same command",
                           p)
                    break
        if why is not None:
            text = f"Inner probe {self.label}: {why[0]} (log: {self._rel(why[1])})"
            self.halt(FatalStop(text))
            raise FatalStop(text)
        J = inner.journal(self.camp)
        meta = inner.job_map(self.camp)
        for e in J[self.journal_mark:]:
            ev, out = e.get("event"), e.get("outcome")
            if ev == "job_exited" and out in inner.FATAL_OUTCOMES:
                j = meta.get(e.get("job_id"), {})
                what = ("could not launch Codex" if out == "launch_error"
                        else "encountered a non-retryable error (e.g., invalid API key, quota exhausted, or unknown model)")
                text = (f"Inner probe {self.label}: engine job {e.get('job_id')} ({j.get('kind')}) {what}. "
                        "Stopping the run; resolve the cause and re-run the same command to retry blocked jobs.")
                self.halt(FatalStop(text))
                raise FatalStop(text)
            if (ev == "job_exited" and out == inner.CAPACITY_OUTCOME) or ev == "root_capacity_blocked":
                who = f"job {e.get('job_id')}" if ev == "job_exited" else "root controller"
                text = (f"Inner probe {self.label}: engine {who} was blocked due to model capacity "
                        "(after 20 engine backoff retries). Probe paused and run stopped; once capacity recovers, "
                        "re-run the same command to run `ramulus retry` on blocked jobs and continue.")
                self.halt(FatalStop(text))
                raise FatalStop(text)

    def _check_caps(self) -> None:
        if self.ledger is None:
            return
        try:
            why = self.ledger.problem()
        except Stop as exc:
            self.halt(exc)
            raise
        if why:
            exc = BudgetStop(why)
            self.halt(exc)
            raise exc

    def _job_paths(self, j: Dict[str, Any]) -> List[Path]:
        paths = [self.camp / ".ramulus" / "jobs" / j["job_id"]]
        for w in j.get("writable") or []:
            p = self.camp / str(w)
            if p.exists():
                paths.append(p)
        sid = j.get("session_id")
        if sid and self.ledger is not None:
            try:
                paths += list(self.ledger.rollouts.files(sid))
            except Exception:  # noqa: BLE001
                pass
        return paths

    def _job_activity(self, jid: str) -> GroupActivity:
        def roots():
            j = inner.job_map(self.camp).get(jid, {})
            return [(j.get("codex_pid"), True)]

        def paths():
            j = inner.job_map(self.camp).get(jid) or {"job_id": jid}
            return self._job_paths(j)
        return GroupActivity(roots, paths, prune=engine_internal)

    def _whole_activity(self) -> GroupActivity:
        def roots():
            out = [(self.proc.pid, False)] if self.proc is not None and self.proc.poll() is None else []
            for j in inner.jobs(self.camp):
                if j.get("state") == "running":
                    out.append((j.get("codex_pid"), True))
            return out

        def paths():
            r = self.camp / ".ramulus"
            out = [r / "journal.jsonl", r / "root", r / "jobs"]
            for j in inner.jobs(self.camp):
                if j.get("state") == "running":
                    out += self._job_paths(j)
            return out
        return GroupActivity(roots, paths, prune=engine_internal)

    def _check_stuck(self) -> Optional[str]:
        if self.stuck_m is None:
            return None
        limit = self.stuck_m * 60
        now = time.monotonic()
        running = [j for j in inner.jobs(self.camp) if j.get("state") == "running"]
        ids = {j["job_id"] for j in running}
        for jid in list(self.jw):
            if jid not in ids:
                del self.jw[jid]
        for j in running:
            jid = j["job_id"]
            w = self.jw.get(jid)
            if w is None:
                self.jw[jid] = [self._job_activity(jid), now]
                continue
            if w[0].changed():
                w[1] = now
            elif now - w[1] >= limit and self.settings["stop_stuck_jobs"]:
                self.cli.stop(jid)
                del self.jw[jid]
                rec = {"job_id": jid, "kind": j.get("kind"), "target": j.get("target"), "at": now_iso(),
                       "idle_minutes": round((now - w[1]) / 60, 1)}
                self.st["stuck_jobs"].append(rec)
                self._event("stuck_job_stopped", f"{jid} ({j.get('kind')} of {j.get('target')})")
                self.save()
                self.say(f"Engine job {jid} ({j.get('kind')}, node {j.get('target')}) showed no activity for "
                         f"{self.stuck_m:g} minutes; stopped so root can reassign it")
                same = [s for s in self.st["stuck_jobs"] if s["kind"] == j.get("kind") and s["target"] == j.get("target")]
                if j.get("kind") != "setup" and len(same) >= int(self.settings["stuck_job_stops"]):
                    return "stuck"
        if self.whole is None:
            self.whole, self.whole_last = self._whole_activity(), now
        elif self.whole.changed():
            self.whole_last = now
        elif now - self.whole_last >= limit:
            return "stuck"
        return None

    def _check_fruitless(self) -> Optional[str]:
        n = self.settings.get("fruitless_job_exits")
        if n is None:
            return None
        for s in inner.fruitless_streaks(self.camp, self.since):
            if s["count"] >= int(n):
                last = s["jobs"][-1]
                logs = sorted((self.camp / ".ramulus" / "jobs" / last / "logs").glob("attempt*.jsonl"))
                rec = {"rule": "fruitless_job_exits", "kind": s["kind"], "target": s["target"], "exits": s["count"],
                       "limit": int(n), "jobs": s["jobs"], "at": now_iso(),
                       "last_log": self._rel(logs[-1]) if logs else self._rel(self.camp / ".ramulus" / "jobs" / last)}
                self.st["stuck_by"] = rec
                self._event("stuck_fruitless", f"{s['kind']} of {s['target']}: {s['count']} exits in a row without a result")
                self.save()
                self.say(f"Engine job ({KIND_LABELS.get(s['kind'], s['kind'])} for node {s['target']}) exited "
                         f"{s['count']} consecutive times without producing a result "
                         f"(inner.fruitless_job_exits = {n}); finalizing as stuck; last log: {rec['last_log']}")
                return "stuck"
        return None

    def heartbeat(self, stage: Optional[str] = None) -> None:
        try:
            jobs = [{"job_id": j["job_id"], "kind": j.get("kind"), "target": j.get("target"), "state": j.get("state"),
                     "launched_at": j.get("launched_at")}
                    for j in inner.jobs(self.camp) if j.get("state") in ("running", "queued", "blocked")]
            usd = None
            if self.ledger is not None:
                usd = round(sum(r["total_usd"] for r in inner_usage.owner_records(self.ledger, self.run_dir, self.dir)), 2)
            idle = round(time.monotonic() - self.whole_last) if self.whole is not None else 0
            write_json(self.task_dir / RUNNING_FILE, {
                "task_id": self.task_id, "role": "explorer", "kind": "probe" if self.kind == "probe" else "expand",
                "attempt": 1, "pid": os.getpid(), "host": socket.gethostname(), "started_at": self.session_started,
                "updated_at": now_iso(), "running_seconds": round(time.time() - self.t_active
                                                                  + float(self.st.get("active_seconds") or 0)),
                "idle_seconds": idle, "limit_minutes": None, "stuck_minutes": self.stuck_m,
                "probe": {"state": stage or self.state, "research_tasks": self.exits(), "budget": self.budget,
                          "jobs": jobs, "usd": usd, "dir": self._rel(self.dir), "cutting": self.st.get("cutting"),
                          "baselines": inner.baseline_label(self.st.get("baselines") or [])}})
        except Exception:  # noqa: BLE001
            pass

    def _clear_heartbeat(self) -> None:
        (self.task_dir / RUNNING_FILE).unlink(missing_ok=True)

    def _record_pack(self, auto: bool) -> None:
        pr = inner.pack_for_review(self.camp) or {}
        pack = dict(pr.get("pack") or {})
        keep = {k: pack.get(k) for k in ("pack_id", "title", "objective", "closure_statements", "bounds",
                                         "research_directions", "definitions", "known_implications")}
        setup_jobs = [j for j in inner.jobs(self.camp) if j.get("kind") == "setup"]
        keep.update(notes=pr.get("notes") or "", auto_approved=auto, redrafts=int(self.st.get("auto_redrafts") or 0),
                    drafts=len(setup_jobs), sha256=pr.get("sha256"), path=self._rel(Path(pr["path"])) if pr.get("path") else None)
        self.st["pack"] = keep
        self.save()

    def statement_only(self) -> bool:
        bases = self.st.get("baselines") or []
        return bool(bases) and all(b.get("statement") for b in bases)

    def _statement_bounds(self) -> None:
        if not self.statement_only():
            return
        names = [str(b.get("name")) for b in (self.st.get("pack") or {}).get("bounds") or []
                 if isinstance(b, dict) and str(b.get("initial_evidence") or "").startswith("baseline:")]
        if not names:
            return
        warns = self.st.setdefault("warnings", [])
        if not any(w.get("kind") == "bounds_from_statement" for w in warns if isinstance(w, dict)):
            warns.append({"kind": "bounds_from_statement", "at": now_iso(), "bounds": names,
                          "note": "the approved problem statement takes these starting bounds from the statement of the "
                                  "question (initial_evidence baseline:...), which proves nothing"})
            self._event("bounds_from_statement", ", ".join(names))
            self.say("Warning: problem setup cited the question statement itself as evidence for starting bounds "
                     + ", ".join(names) + " (the statement proves nothing); recorded in probe.json warnings for "
                     "the reporting agent and judges")
        self.save()

    def statement_bounds(self) -> List[str]:
        for w in self.st.get("warnings") or []:
            if isinstance(w, dict) and w.get("kind") == "bounds_from_statement":
                return [str(x) for x in w.get("bounds") or []]
        return []

    def _setup_failure_text(self) -> str:
        errs = []
        for e in inner.journal(self.camp)[::-1]:
            if e.get("event") == "setup_auto_approve_failed":
                errs = e.get("errors") or []
                break
        if isinstance(errs, str):
            errs = [errs]
        if not errs:
            return ""
        return " The engine could not approve the last submitted draft: " + "; ".join(str(x) for x in errs[:10]) + "."

    def _setup_end(self, state: str, note: str) -> None:
        self._add_active()
        self.st.update(end_reason=self.st.get("end_reason") or state, ended_at=now_iso(),
                       seconds=self.st["active_seconds"], counts=self.counts(),
                       owned_jobs=inner_usage.owned_jobs(self.camp), journal_lines=len(inner.journal(self.camp)))
        self._set(state, note)
        if self.ledger is not None:
            inner_usage.freeze(self.ledger, self.run_dir, self.dir)
            self.st["usage"] = inner_usage.summarize(inner_usage.owner_records(self.ledger, self.run_dir, self.dir))
            self.save()

    def _engine_approval_over(self, cand: str) -> bool:
        if any(e.get("event") == "setup_auto_approve_failed" and e.get("job_id") == cand for e in inner.journal(self.camp)):
            return True
        if inner.job_map(self.camp).get(cand, {}).get("state") != "processed":
            return False
        first = self._review_seen.setdefault(cand, time.monotonic())
        return time.monotonic() - first >= APPROVAL_WAIT

    def _redraft(self, why: str) -> Optional[str]:
        if int(self.st.get("auto_redrafts") or 0) >= int(self.settings["setup_redrafts"]):
            self._setup_end("setup_failed", why)
            self.say(f"Problem setup failed to produce a valid draft after {self.st.get('auto_redrafts')} redrafts; "
                     "marking probe as setup_failed (not falling back to single explorer)")
            return "setup_failed"
        self.st["auto_redrafts"] = int(self.st.get("auto_redrafts") or 0) + 1
        self._event("auto_redraft", why)
        self.save()
        if not self.cli.revise(AUTO_REDRAFT + self._setup_failure_text()):
            if inner.setup_state(self.camp) == "approved":
                self.st["auto_redrafts"] = int(self.st["auto_redrafts"]) - 1
                self.st["events"].pop()
                self.save()
                return None
            self._setup_end("setup_failed", "ramulus revise failed")
            return "setup_failed"
        self.say(f"Problem setup draft failed validation; requested redraft #{self.st['auto_redrafts']}")
        return None

    def wait_setup(self) -> Optional[str]:
        for j in inner.jobs(self.camp):
            if j.get("kind") == "setup" and j.get("state") == "blocked" and j.get("outcome") in inner.FATAL_OUTCOMES:
                if self.cli.retry(j["job_id"]):
                    self.st.setdefault("retried", []).append(j["job_id"])
                    self.save()
        while True:
            if self._run_stopping():
                self.halt(self.runner.stop_exc)
                return None
            stp = inner.setup_state(self.camp)
            if stp == "approved":
                self._record_pack(auto=bool(self.auto_approve and not self.st.get("reviews")))
                self._statement_bounds()
                self._set("approved", "problem statement approved")
                return "approved"
            sj = [j for j in inner.jobs(self.camp) if j.get("kind") == "setup"]
            live = [j for j in sj if j.get("state") in ("queued", "running")]
            if self.stop_requested():
                for j in live:
                    if j.get("state") == "running":
                        self.cli.stop(j["job_id"])
                self.st["end_reason"] = "stopped_by_user"
                self._setup_end("setup_failed", "stopped by the user while the problem statement was being drafted")
                return "setup_failed"
            for j in sj:
                if j.get("state") == "blocked" and j.get("outcome") in inner.FATAL_OUTCOMES:
                    text = (f"Inner probe {self.label}: setup job {j['job_id']} encountered a non-retryable error "
                            f"({j.get('outcome')}). Stopping the run; resolve the cause and re-run the same command "
                            "to retry blocked jobs.")
                    self.halt(FatalStop(text))
                    raise FatalStop(text)
            self._check_fatal()
            self._check_caps()
            if live:
                running = [j for j in live if j.get("state") == "running"]
                if self.stuck_m is not None:
                    now = time.monotonic()
                    for j in running:
                        w = self.jw.get(j["job_id"])
                        if w is None:
                            self.jw[j["job_id"]] = [self._job_activity(j["job_id"]), now]
                        elif w[0].changed():
                            w[1] = now
                        elif now - w[1] >= self.stuck_m * 60:
                            self.cli.stop(j["job_id"])
                            self.jw.pop(j["job_id"], None)
                            self.st["stuck_jobs"].append({"job_id": j["job_id"], "kind": "setup", "target": j.get("target"),
                                                          "at": now_iso(), "idle_minutes": round((now - w[1]) / 60, 1)})
                            self._event("stuck_job_stopped", f"{j['job_id']} (setup)")
                            self.save()
                            self.say(f"Setup job {j['job_id']} showed no activity for {self.stuck_m:g} minutes; stopped")
            else:
                last = sj[-1] if sj else None
                if last is not None and last["job_id"] in (self.st.get("halt_stopped") or []) and stp != "review":
                    self.st["setup_restarts"] = int(self.st.get("setup_restarts") or 0) + 1
                    self.st["halt_stopped"] = [x for x in self.st["halt_stopped"] if x != last["job_id"]]
                    self._event("setup_restarted", "the setup child was stopped with the run")
                    self.save()
                    self.cli.revise(RESTART_DRAFT)
                elif stp == "review":
                    if not self.auto_approve:
                        return "review"
                    cand = (inner.campaign_json(self.camp).get("setup") or {}).get("candidate")
                    if cand and not self._engine_approval_over(cand):
                        pass
                    else:
                        tried = self.st.setdefault("approve_tried", [])
                        if cand and cand not in tried:
                            tried.append(cand)
                            self.save()
                            if self.cli.approve():
                                continue
                        if inner.setup_state(self.camp) == "approved":
                            continue
                        r = self._redraft("the submitted draft could not be approved")
                        if r:
                            return r
                elif any(j.get("state") == "blocked" and j.get("outcome") == inner.CAPACITY_OUTCOME for j in sj[-1:]):
                    self._setup_end("setup_blocked", f"{sj[-1]['job_id']}: capacity_blocked")
                    self.say("Setup job was blocked by the engine due to model capacity; marking probe as setup_blocked"
                             + (" (inner.setup_fallback is enabled: falling back to single explorer)"
                                if self.kind == "probe" and self.settings.get("setup_fallback")
                                else " (not falling back to single explorer)"))
                    return "setup_blocked"
                else:
                    r = self._redraft("the setup child stopped without a draft that passes validation")
                    if r:
                        return r
            self.heartbeat("drafting")
            self._sleep(self.poll_s)

    def _review_page(self, cand: Optional[str], note: str = "") -> str:
        ok, out = self.cli.run("review", str(self.camp))
        run, qid = self.run_dir.name, self.qid
        return (
            f"# Probe {self.task_id}: Problem Setup Awaiting Review\n\n"
            "`inner.probe_auto_approve` is `false`: the problem setup draft must be reviewed and approved before "
            f"research begins. Below is the draft produced by the engine setup task (candidate `{cand or '-'}`).\n\n"
            + (note + "\n\n" if note else "")
            + f"Approve: `./qloop.sh inner --name {run} --approve {qid} --by <your-name>`\n"
            f"Request revision: `./qloop.sh inner --name {run} --revise {qid} --feedback \"<feedback>\"` "
            "(or a path to a file containing feedback) `[--by <your-name>]`\n"
            "Do not call `ramulus approve` or `ramulus revise` directly, or reviewer attribution will not be recorded.\n\n```\n"
            + (out.rstrip() if ok else "(no output from engine review command)")
            + "\n```\n"
        )

    def wait_review(self) -> Optional[str]:
        cand = (inner.campaign_json(self.camp).get("setup") or {}).get("candidate")
        if self.st.get("awaiting_review") != cand or not (self.dir / REVIEW_FILE).is_file():
            write_text(self.dir / REVIEW_FILE, self._review_page(cand))
            self.st["awaiting_review"] = cand
            self._event("awaiting_review", cand or "")
            self.save()
            self.say(f"Problem setup draft awaiting review (inner.probe_auto_approve is false): "
                     f"./qloop.sh inner --name {self.run_dir.name} --review {self.qid}")
        req_path = self.dir / REVIEW_REQUEST
        self._add_active()
        waited_from = time.time()

        def back() -> None:
            now = time.time()
            self.st["review_wait_seconds"] = round(float(self.st.get("review_wait_seconds") or 0) + now - waited_from, 1)
            self.t_active = now

        while True:
            if self._run_stopping():
                back()
                self.halt(self.runner.stop_exc)
                return None
            if self.stop_requested():
                back()
                self.st["end_reason"] = "stopped_by_user"
                self._setup_end("setup_failed", "stopped by the user while the problem statement waited for a person")
                return "setup_failed"
            req = read_json(req_path, None)
            if isinstance(req, dict) and req.get("action") in ("approve", "revise"):
                pr = inner.pack_for_review(self.camp) or {}
                entry = {"action": req["action"], "by": req.get("by"), "at": req.get("at") or now_iso(),
                         "pack_sha256": pr.get("sha256"), "candidate": cand}
                if req["action"] == "approve":
                    ok = self.cli.approve()
                else:
                    entry["feedback"] = str(req.get("feedback") or "")
                    ok = self.cli.revise(entry["feedback"])
                if not ok:
                    entry["refused"] = (self.st["errors"][-1].get("output") if self.st.get("errors") else "") or "refused"
                self.st.setdefault("reviews", []).append(entry)
                done = self.dir / "review" / f"done-{len(self.st['reviews']):02d}.json"
                try:
                    req_path.replace(done)
                except OSError:
                    req_path.unlink(missing_ok=True)
                if ok:
                    back()
                    self.st["awaiting_review"] = None
                    self._event("reviewed", f"{entry['action']} by {entry.get('by') or '-'}")
                    self.save()
                    self.say(f"{entry.get('by') or '(unnamed reviewer)'} "
                             + ("approved the problem setup" if req["action"] == "approve"
                                else "submitted revision feedback; setup task is redrafting"))
                    return "again"
                self.save()
                write_text(self.dir / REVIEW_FILE, self._review_page(
                    cand, "The engine rejected the previous decision ("
                    + ("approval" if req["action"] == "approve" else "revision feedback") + "): "
                    + _one_line(entry["refused"], 600) + " Use `--revise` to provide feedback for a redraft."))
            self.heartbeat("review")
            self._sleep(self.poll_s)

    def _start_root(self, *, again: bool) -> None:
        if again:
            self.cli.resume()
        if inner.is_paused(self.camp):
            self.cli.unpause()
        self.proc_log = open(self.dir / "root_supervisor.log", "a", encoding="utf-8")
        self.proc_log.write(f"\n== {now_iso()} qloop starts the root ==\n")
        self.proc_log.flush()
        self.proc = subprocess.Popen(inner.root_command(self.camp), stdout=self.proc_log, stderr=subprocess.STDOUT,
                                     stdin=subprocess.DEVNULL, env=self.cli.env(), cwd=str(self.dir),
                                     start_new_session=True)
        self.st["root_starts"] = int(self.st.get("root_starts") or 0) + 1
        self.st["exits_at_root_start"] = self.exits()
        self._event("root_started", f"pid {self.proc.pid}; {self.st['exits_at_root_start']} research tasks so far")
        self.save()

    def _end_root(self, grace: float = 0.0) -> None:
        p = self.proc
        if p is not None:
            end = time.monotonic() + max(0.0, grace)
            while p.poll() is None and time.monotonic() < end and not self.halted:
                self.heartbeat()
                time.sleep(min(0.5, max(0.0, end - time.monotonic())))
            if p.poll() is None:
                try:
                    p.terminate()
                except OSError:
                    pass
                try:
                    p.wait(timeout=ROOT_STOP_WAIT)
                except subprocess.TimeoutExpired:
                    p.kill()
                    p.wait()
        if self.proc_log is not None:
            try:
                self.proc_log.close()
            except OSError:
                pass
        self.proc, self.proc_log = None, None

    def _resume_session(self) -> None:
        self.cli.resume()
        for j in inner.blocked_jobs(self.camp):
            if j.get("kind") != "setup" and j.get("outcome") in inner.FATAL_OUTCOMES + (inner.CAPACITY_OUTCOME,):
                if self.cli.retry(j["job_id"]):
                    self.st.setdefault("retried", []).append(j["job_id"])
        if self.st.get("paused_by"):
            self._event("resumed", f"after {self.st['paused_by'].get('kind')}")
            self.st["paused_by"] = None
        self.save()
        self._start_root(again=False)

    def _root_exited(self) -> Optional[str]:
        code = self.proc.returncode if self.proc is not None else None
        self._end_root()
        self._check_fatal()
        if inner.is_closed(self.camp):
            return "closed"
        if inner.is_paused(self.camp):
            self._event("paused_from_outside", "the campaign was paused by someone else; the probe is cut")
            return "stopped_by_user"
        n = self.exits()
        if n == self.st.get("exits_at_root_start"):
            self.st["restarts_in_a_row"] = int(self.st.get("restarts_in_a_row") or 0) + 1
        else:
            self.st["restarts_in_a_row"] = 0
        self._event("root_exited", f"exit {code}; {self.st['restarts_in_a_row']} in a row without a task finishing")
        self.save()
        if int(self.st["restarts_in_a_row"]) >= int(self.settings["root_restarts"]):
            return "root_failed"
        self.st["root_restarts"] = int(self.st.get("root_restarts") or 0) + 1
        self.say(f"Engine root exited (exit code {code}); restarting (restart #{self.st['root_restarts']})")
        self._start_root(again=True)
        return None

    def poll(self) -> Optional[str]:
        while True:
            if self._run_stopping():
                self.halt(self.runner.stop_exc)
                return None
            if inner.is_closed(self.camp):
                return "closed"
            if self.budget is not None and self.exits() >= self.budget:
                return "budget"
            if self.stop_requested():
                return "stopped_by_user"
            self._check_fatal()
            self._check_caps()
            why = self._check_stuck() or self._check_fruitless()
            if why:
                return why
            if self.proc is None or self.proc.poll() is not None:
                why = self._root_exited()
                if why:
                    return why
            self.heartbeat()
            self._sleep(self.poll_s)

    def _waiting(self) -> Optional[str]:
        if self._run_stopping():
            self.halt(self.runner.stop_exc)
            return "halt"
        if self.stop_requested():
            return "stop"
        self._check_fatal()
        self._check_caps()
        return None

    def _finish_running(self) -> Optional[str]:
        while inner.live_jobs(self.camp):
            w = self._waiting()
            if w:
                return w
            if self._check_stuck() == "stuck":
                return "stop"
            self.heartbeat()
            self._sleep(self.poll_s)
        return "done"

    def _stop_running(self) -> Optional[str]:
        for j in inner.jobs(self.camp):
            if j.get("state") == "running" and not j.get("submission"):
                self.cli.stop(j["job_id"])
        end = time.monotonic() + SUBMITTED_WAIT
        while inner.live_jobs(self.camp) and time.monotonic() < end:
            w = self._waiting()
            if w == "halt":
                return w
            self.heartbeat()
            self._sleep(min(self.poll_s, 5.0))
        for jid in inner.live_jobs(self.camp):
            self.cli.stop(jid)
        return "done"

    def cut(self, reason: str) -> Optional[str]:
        if not self.st.get("cutting"):
            self.st["cutting"] = reason
            self._event("cutting", reason)
            self.save()
        reason = self.st["cutting"]
        if not inner.is_closed(self.camp):
            self.cli.pause()
        finish = reason == "budget" and self.at_budget == "finish"
        if finish:
            r = self._finish_running()
            if r == "halt":
                return None
            if r == "stop":
                self._event("finish_cut_short", "stopped while the running jobs were finishing")
                finish = False
        if not finish:
            if self._stop_running() == "halt":
                return None
        self._end_root(grace=float(self.settings["root_grace_seconds"]))
        if self.halted:
            return None
        self.st["unprocessed_at_cut"] = inner.unprocessed(self.camp)
        if not inner.is_closed(self.camp):
            for jid in inner.unprocessed(self.camp):
                if self.cli.process(jid):
                    self.st["processed_by_operator"].append(jid)
        self.save()
        self.cli.checkpoint()
        audit = self.cli.audit()
        if audit is not None:
            write_json(self.dir / "engine_audit.json", audit)
        self.cli.report(self.dir / "engine_report.md")
        status = self.cli.status()
        if status is not None:
            write_json(self.dir / "engine_status.json", status)
        self._finalize(reason, audit)
        self._set("cut", reason)
        self.say(f"Finalized ({END_LABELS.get(reason, reason)}): "
                 f"{self.st['counts'].get('research_exits', 0)} research tasks, "
                 f"{len(self.st['accepted_nodes'])} accepted conclusions")
        return "cut"

    def counts(self, since: Optional[int] = None) -> Dict[str, Any]:
        since = self.since if since is None else since
        kinds = inner.counted_kinds(self.camp, since)
        root = 0
        for p in inner_usage.root_logs(self.camp):
            root += int(usage.read_exec_log(p)["completed"])
        return {"research_exits": inner.research_exits(self.camp, since),
                "by_kind": {k: int(kinds.get(k, 0)) for k in ("selector", "construction", "repair", "salvage", "check")},
                "not_counted": inner.not_counted_exits(self.camp, since),
                "setup_jobs": sum(1 for j in inner.jobs(self.camp) if j.get("kind") == "setup"),
                "root_turns": root, "root_restarts": int(self.st.get("root_restarts") or 0),
                "restarts_in_a_row": int(self.st.get("restarts_in_a_row") or 0),
                "stuck_stops": len(self.st.get("stuck_jobs") or []),
                "unprocessed_at_cut": len(self.st.get("unprocessed_at_cut") or []),
                "processed_by_operator": len(self.st.get("processed_by_operator") or [])}

    def _finalize(self, reason: str, audit: Optional[Dict[str, Any]]) -> None:
        self._add_active()
        rec = inner_status.replay(self.camp)
        if not self.st.get("pack"):
            self._record_pack(auto=bool(self.auto_approve))
        exclude = set()
        if self.st.get("continues"):
            base = read_json(self.run_dir / self.st["continues"] / "probe.json", {}) or {}
            exclude = set(base.get("owned_jobs") or [])
        self.st.update(end_reason=reason, ended_at=now_iso(), seconds=self.st["active_seconds"],
                       counts=self.counts(), nodes=rec["nodes"], accepted_nodes=rec["accepted_nodes"],
                       partial_nodes=rec["partial_nodes"], bounds=rec["bounds"], closed=rec["closed"],
                       closure=rec["closure"], campaign_status=rec["campaign_status"], frontier=rec["frontier"],
                       unchecked=rec["unchecked"], journal_lines=rec["journal_lines"],
                       owned_jobs=[j for j in inner_usage.owned_jobs(self.camp) if j not in exclude],
                       audit=None if audit is None else {
                           "violations": len(audit.get("violations") or []),
                           "journal_errors": len(audit.get("journal_errors") or []),
                           "validator_errors": len(audit.get("validator_errors") or []),
                           "file": "engine_audit.json"})
        self.save()
        if self.ledger is not None:
            inner_usage.freeze(self.ledger, self.run_dir, self.dir)
            self.st["usage"] = inner_usage.summarize(inner_usage.owner_records(self.ledger, self.run_dir, self.dir))
        write_text(self.dir / "digest.md", self.digest(rec))
        self.save()

    def digest(self, rec: Optional[Dict[str, Any]] = None) -> str:
        rec = rec or inner_status.replay(self.camp)
        counts = self.st.get("counts") or self.counts()
        if self.st.get("continues"):
            counts = dict(self.counts(since=0), root_restarts=counts.get("root_restarts", 0))
        return inner_status.digest(rec, notes=(self.st.get("pack") or {}).get("notes") or "", counts=counts,
                                   end_reason=self.st.get("end_reason"), budget=self.budget, stuck_m=self.stuck_m,
                                   stuck_by=self.st.get("stuck_by"))

    def halt(self, exc: Optional[BaseException]) -> None:
        with self._halt_lock:
            if self.halted:
                return
            self.halted = True
            kind = halt_kind(exc)
            stop_jobs = kind in ("interrupted", "fatal")
            try:
                st = self.state
                if st in ("new", "drafting") and (self.camp / ".ramulus").is_dir() and stop_jobs:
                    for j in inner.jobs(self.camp):
                        if j.get("kind") == "setup" and j.get("state") == "running":
                            self.cli.stop(j["job_id"])
                            self.st.setdefault("halt_stopped", []).append(j["job_id"])
                elif st in ("approved", "running"):
                    if (self.camp / ".ramulus").is_dir() and not inner.is_closed(self.camp):
                        self.cli.pause()
                    self._end_root()
                    if stop_jobs and (self.camp / ".ramulus").is_dir():
                        for jid in inner.running_jobs(self.camp):
                            self.cli.stop(jid)
                            self.st.setdefault("halt_stopped", []).append(jid)
                if st not in CUT_STATES + SETUP_ENDS:
                    self.st["paused_by"] = {"kind": kind, "why": str(exc or "")[:500], "at": now_iso()}
                    self._event("halted", kind)
                self._add_active()
                self.save()
            finally:
                self._release()
                self._clear_heartbeat()

    def _reserve(self) -> None:
        if self.ledger is not None and not self.reserved and self.estimate_usd > 0:
            self.ledger.reserve_inner(self.dir, self.estimate_usd)
            self.reserved = True

    def _release(self) -> None:
        if self.ledger is not None and self.reserved:
            self.ledger.release_inner(self.dir)
            self.reserved = False

    def built_by(self) -> Optional[Dict[str, Any]]:
        return self.st.get("campaign_engine") or self.st.get("engine")

    def check_engine(self, *, fresh_hint: str = "", where: str = "") -> None:
        if not (self.camp / ".ramulus").is_dir():
            return
        change = inner.engine_change(self.cfg, self.built_by(), what=f"{self.label} ({self._rel(self.dir)})",
                                     camp=self.camp, fresh_hint=fresh_hint, where=where)
        if change is None:
            return
        done = self.st.setdefault("engine_changes", [])
        if done and done[-1].get("to") == change.get("to") and done[-1].get("kind") == change.get("kind"):
            return
        done.append(change)
        self._event("engine_changed", change["kind"])
        self.save()
        self.say(change["note"])

    def drive(self) -> Optional[str]:
        if self.state in CUT_STATES + SETUP_ENDS:
            return self.state
        try:
            self.check_engine()
        except inner.EngineChanged as exc:
            raise FatalStop(str(exc)) from exc
        with _active_lock:
            _active[str(self.dir)] = self
        slot = _slot(self.runner, self.settings["parallel_probes"]) if self.runner is not None else None
        got = False
        try:
            if slot is not None:
                while not slot.acquire(timeout=0.5):
                    if self._run_stopping():
                        return None
                got = True
            self.t_active = time.time()
            self.heartbeat()
            self._reserve()
            if self.state == "new":
                self._build()
            if self.state == "drafting":
                while True:
                    r = self.wait_setup()
                    if r == "review" and self.kind == "probe":
                        if got:
                            slot.release()
                            got = False
                        r = self.wait_review()
                        if r == "again":
                            if slot is not None:
                                while not slot.acquire(timeout=0.5):
                                    if self._run_stopping():
                                        return None
                                got = True
                            continue
                    break
                if r != "approved":
                    return r
            if self.state == "approved":
                self._start_root(again=bool(self.st.get("continues")) or int(self.st.get("root_starts") or 0) > 0)
                self._set("running", "root started")
            elif self.state == "running" and not self.st.get("cutting"):
                self._resume_session()
            reason = self.st.get("cutting") or self.poll()
            if reason is None:
                return None
            return self.cut(reason)
        except BaseException as exc:
            self.halt(exc)
            raise
        finally:
            if self.proc is not None and not self.halted:
                self._end_root()
            self._release()
            self._clear_heartbeat()
            if got:
                slot.release()
            with _active_lock:
                _active.pop(str(self.dir), None)

    def seconds(self) -> float:
        return float(self.st.get("seconds") if self.st.get("seconds") is not None else self.st.get("active_seconds") or 0)

    def models(self) -> Dict[str, Dict[str, str]]:
        c = (self.st.get("overrides") or {}).get("codex") or {}
        return {"models": dict(c.get("models") or {}), "efforts": dict(c.get("efforts") or {})}

    def summary(self, *, approved_by_person: Optional[bool] = None) -> str:
        st = self.st
        if approved_by_person is None:
            approved_by_person = any(r.get("action") == "approve" and not r.get("refused") for r in st.get("reviews") or [])
        counts = st.get("counts") or {}
        seconds = self.seconds()
        if st.get("continues"):
            base = read_json(self.run_dir / st["continues"] / "probe.json", {}) or {}
            counts = dict(self.counts(since=0), root_restarts=int((base.get("counts") or {}).get("root_restarts") or 0)
                          + int(counts.get("root_restarts") or 0), stuck_stops=len(base.get("stuck_jobs") or [])
                          + int(counts.get("stuck_stops") or 0),
                          restarts_in_a_row=counts.get("restarts_in_a_row", 0))
            seconds += float(base.get("seconds") or 0)
        mm = self.models()
        pack = st.get("pack") or {}
        return inner_status.summary_line(
            counts=counts, seconds=seconds, end_reason=st.get("end_reason"), closed=bool(st.get("closed")),
            budget=self.budget, stuck_m=self.stuck_m,
            nodes_opened=sum(1 for x in st.get("nodes") or [] if x["node_id"] != "N0000"),
            accepted=len(st.get("accepted_nodes") or []), unchecked=len(st.get("unchecked") or []),
            redrafts=max(0, int(pack.get("drafts") or 1) - 1), approved_by_person=approved_by_person,
            models=mm["models"], efforts=mm["efforts"],
            baselines=[b.get("name") for b in st.get("baselines") or [] if not b.get("statement")],
            statement=any(b.get("statement") for b in st.get("baselines") or []),
            statement_bounds=self.statement_bounds(), stuck_by=st.get("stuck_by"))


def _path_sha(p: Path) -> Optional[str]:
    p = Path(p)
    if not p.is_dir():
        return _file_sha(p)
    h = hashlib.sha256()
    for f in sorted(x for x in p.rglob("*") if x.is_file()):
        h.update(f.relative_to(p).as_posix().encode("utf-8") + b"\0")
        try:
            h.update(f.read_bytes())
        except OSError:
            return None
        h.update(b"\0")
    return h.hexdigest()


def _file_sha(p: Path) -> Optional[str]:
    try:
        return hashlib.sha256(Path(p).read_bytes()).hexdigest()
    except OSError:
        return None


def make_view(camp: Path, view: Path, max_mb: Optional[float]) -> List[str]:
    camp, view = Path(camp), Path(view)
    if view.exists():
        shutil.rmtree(view)
    limit = None if max_mb is None else float(max_mb) * 1024 * 1024
    skipped: List[str] = []

    def ignore(d: str, names: List[str]) -> List[str]:
        out = []
        for n in names:
            p = Path(d) / n
            if Path(d) == camp and n == ".ramulus":
                out.append(n)
            elif p.is_symlink():
                out.append(n)
                skipped.append(f"{p.relative_to(camp).as_posix()} (a symbolic link)")
            elif limit is not None and p.is_file() and not p.is_symlink() and p.stat().st_size > limit:
                out.append(n)
                skipped.append(f"{p.relative_to(camp).as_posix()} ({p.stat().st_size} bytes)")
        return out
    shutil.copytree(camp, view, ignore=ignore)
    if skipped:
        (view / "SKIPPED.txt").write_text(
            "These files of the campaign were left out of this copy (larger than its limit, or symbolic links):\n"
            + "\n".join(f"- {s}" for s in skipped) + "\n", encoding="utf-8")
    return skipped


def parse_report(text: str) -> Optional[Dict[str, Any]]:
    from .explore import _text, parse_explorer
    e = parse_explorer(text)
    if e is None:
        return None
    obj = last_json(text)
    obj = obj if isinstance(obj, dict) else {}
    pf = str(obj.get("pack_fidelity") or "").strip().lower()
    e.update(supporting_nodes=[node_id(n) for n in _strs(obj.get("supporting_nodes"))],
             argument=_text(obj.get("argument")), pack_fidelity=pf if pf in FIDELITY else "",
             pack_note=_text(obj.get("pack_note")))
    return e


def _joined(items: List[str]) -> str:
    items = [str(x).strip() for x in items or [] if str(x).strip()]
    return "; ".join(items).rstrip(". ") if items else "none"


def engine_checks(st: Dict[str, Any], nodes: List[str]) -> List[Dict[str, Any]]:
    by = {x["node_id"]: x for x in st.get("nodes") or []}
    out = []
    for n in nodes:
        x = by.get(n)
        if not x:
            continue
        c = x.get("accepted_check") or (x["checks"][-1] if x.get("checks") else None)
        if not c:
            continue
        out.append({"node_id": n, "verdict": x.get("mathematical_verdict"), "credibility": x.get("credibility"),
                    "recommendation": c.get("recommendation"), "accepted_conclusions": c.get("accepted_conclusions") or [],
                    "remaining_obligations": c.get("remaining_obligations") or [],
                    "report": f"campaign/{c['path']}" if c.get("path") else None})
    return out


def check_lines(inner_d: Dict[str, Any]) -> List[str]:
    rows = inner_d.get("engine_checks") or []
    if not rows:
        return []
    out = ["Checks made inside the campaign by its own independent checker, before the checks reported below:"]
    for c in rows:
        out.append(f"- {c['node_id']} ({c.get('verdict') or 'no verdict'}): {c.get('recommendation') or 'no recommendation'}. "
                   f"Accepted: {_joined(c.get('accepted_conclusions'))}. Left open: {_joined(c.get('remaining_obligations'))}.")
    return out


def inner_row(probe: Probe, *, res: Optional[Dict[str, Any]], summary: str, evidence_dir: Path) -> Dict[str, Any]:
    st = probe.st
    parsed = parse_report(answer_text(res)) if res is not None and res.get("usable") else None
    eng = st.get("engine") or {}
    usd = float((st.get("usage") or {}).get("usd") or 0.0)
    d: Dict[str, Any] = {"backend": "ramulus", "kind": st.get("kind") or "probe", "probe_dir": probe._rel(probe.dir),
                         "campaign_dir": probe._rel(probe.camp), "end_reason": st.get("end_reason"),
                         "closed": bool(st.get("closed")), "campaign_status": st.get("campaign_status"),
                         "counts": st.get("counts") or {}, "pack_fidelity": "", "pack_note": "", "supporting_nodes": [],
                         "argument": "", "downgraded_from": None, "downgrade_reason": None, "claimed_answer": None,
                         "engine_checks": [], "reporter_missing": parsed is None, "summary_line": summary,
                         "usage_usd": round(usd, 4), "report_usd": round(float((res or {}).get("cost_usd") or 0), 4),
                         "engine": {"version": eng.get("version"), "tree_hash": eng.get("tree_hash"),
                                    "vendored": eng.get("vendored")},
                         "accepted_nodes": list(st.get("accepted_nodes") or []), "evidence_dir": None,
                         "baselines": [b.get("name") for b in st.get("baselines") or []],
                         "statement_baseline": any(b.get("statement") for b in st.get("baselines") or []),
                         "stuck_by": st.get("stuck_by"), "warnings": list(st.get("warnings") or [])}
    accepted = set(st.get("accepted_nodes") or [])
    require = bool(probe.settings.get("require_accepted", True))
    if parsed is not None:
        row = {k: v for k, v in parsed.items() if k not in ("supporting_nodes", "argument", "pack_fidelity", "pack_note")}
        sup = list(dict.fromkeys(parsed["supporting_nodes"]))
        d.update(pack_fidelity=parsed["pack_fidelity"], pack_note=parsed["pack_note"], supporting_nodes=sup,
                 argument=parsed["argument"])
        if row["outcome"] in ("SETTLED", "CONJECTURE_ONLY"):
            reason = None
            if not sup:
                reason = "no supporting node was named"
            else:
                bad = next((n for n in sup if n not in accepted), None)
                if bad:
                    reason = f"node {bad} does not carry a result that the campaign accepted"
            if reason and require:
                d.update(downgraded_from=row["outcome"], downgrade_reason=reason, claimed_answer=row.get("answer") or "")
                row["outcome"], row["answer"] = "PARTIAL", ""
            else:
                if reason:
                    d.update(unaccepted=[n for n in sup if n not in accepted], not_downgraded_reason=reason)
                make_evidence(probe, evidence_dir, sup)
                row["evidence"] = inner_status.evidence_text(probe.camp, _rec_of(st), sup, parsed["argument"],
                                                             parsed["pack_fidelity"], parsed["pack_note"],
                                                             unaccepted=d.get("unaccepted"))
                d["evidence_dir"] = probe._rel(evidence_dir)
        d["engine_checks"] = engine_checks(st, sup)
    else:
        partial = list(st.get("partial_nodes") or [])
        out = "PARTIAL" if accepted or partial else "NO_PROGRESS"
        by = {x["node_id"]: x for x in st.get("nodes") or []}
        results = [f"{n} ({by.get(n, {}).get('mathematical_verdict')}): {by.get(n, {}).get('claim') or ''}".rstrip()
                   for n in sorted(accepted)]
        for n in partial:
            if n in accepted:
                continue
            x = by.get(n, {})
            c = x.get("checks")[-1] if x.get("checks") else {}
            results.append(f"{n} ({x.get('mathematical_verdict') or 'UNRESOLVED'}; conclusions accepted by the campaign's "
                           f"check: {_joined(c.get('accepted_conclusions'))}): {x.get('claim') or ''}".rstrip())
        ways = [f"{n}: {by.get(n, {}).get('claim') or ''}".rstrip() for n in (st.get("frontier") or [])[:5]]
        row = {"outcome": out, "summary": "No report could be obtained from the reporting agent; what follows was "
                                          "assembled by the program from the campaign's records. " + summary,
               "answer": "", "conjecture": "", "experiment": "", "evidence": "", "for_the_problem": "",
               "progress_check": [], "partial_results": results, "experiments": [], "obstacles": [], "ways_in": ways,
               "difficulty": "", "suggestions": []}
    row.update(name="ramulus", task=(res or {}).get("task_id"), problem=(res or {}).get("problem") if res else "report_missing",
               violations=(res or {}).get("violations", []),
               seconds=round(probe.seconds() + float((res or {}).get("seconds") or 0), 1), inner=d)
    if parsed is not None and res.get("salvaged"):
        row.update(salvaged=True, salvage_reason=res.get("salvage_reason"))
    return row


def _rec_of(st: Dict[str, Any]) -> Dict[str, Any]:
    return {"nodes": st.get("nodes") or [], "pack": st.get("pack") or {}}


def make_evidence(probe: Probe, dst: Path, supporting: List[str]) -> Path:
    return inner_status.make_evidence(probe.camp, dst, _rec_of(probe.st), supporting)


def setup_row(probe: Probe) -> Dict[str, Any]:
    st = probe.st
    eng = st.get("engine") or {}
    return {"name": "ramulus", "task": probe.task_id, "problem": st["state"], "violations": [],
            "seconds": round(probe.seconds(), 1),
            "inner": {"backend": "ramulus", "kind": st.get("kind") or "probe", "probe_dir": probe._rel(probe.dir),
                      "campaign_dir": probe._rel(probe.camp), "end_reason": st.get("end_reason") or st["state"],
                      "closed": False, "campaign_status": None, "counts": probe.counts(), "pack_fidelity": "",
                      "pack_note": "", "supporting_nodes": [], "argument": "", "downgraded_from": None,
                      "downgrade_reason": None, "claimed_answer": None, "engine_checks": [], "reporter_missing": False,
                      "summary_line": None, "usage_usd": round(float((st.get("usage") or {}).get("usd") or 0.0), 4),
                      "engine": {"version": eng.get("version"), "tree_hash": eng.get("tree_hash"),
                                 "vendored": eng.get("vendored")},
                      "drafts": sum(1 for j in inner.jobs(probe.camp) if j.get("kind") == "setup"),
                      "accepted_nodes": [], "evidence_dir": None,
                      "baselines": [b.get("name") for b in st.get("baselines") or []],
                      "statement_baseline": any(b.get("statement") for b in st.get("baselines") or [])}}


def report_spec(probe: Probe, *, task_id: str, prompts, q_card: str, scout_report: str, summary: str,
                meta: Dict[str, Any]) -> TaskSpec:
    cfg = probe.cfg
    view = probe.dir / "view"
    make_view(probe.camp, view, probe.settings["view_max_file_mb"])
    minutes = config.timeout(cfg, "explorer")
    digest = (probe.dir / "digest.md").read_text(encoding="utf-8") if (probe.dir / "digest.md").is_file() else probe.digest()
    values = dict(question=q_card, scout_report=scout_report, probe_summary=summary, digest=digest.rstrip(),
                  network_rule=network_rule(config.web_search(cfg, "explorer"), config.shell_network(cfg, "explorer")),
                  **config.time_values(cfg, minutes))
    prompt = prompts.render("report.md", values)
    from .explore import salvage_report
    return TaskSpec(task_id=task_id, prompt=prompt, role="explorer", timeout_minutes=minutes,
                    check=lambda t: parse_report(t) is not None, meta=meta, salvage=salvage_report, kind="inner_report",
                    estimate_usd=config.task_estimate(cfg, "inner_report"), start_map={"campaign": view},
                    record_skip=("campaign",), salvage_on=tuple(x for x in SALVAGE_ON if x != "stopped"))


def with_evidence(spec: TaskSpec, run_dir: Path, row: Dict[str, Any]) -> TaskSpec:
    ev = (row.get("inner") or {}).get("evidence_dir")
    if not ev or not (Path(run_dir) / ev).is_dir():
        return spec
    return replace(spec, start_map={"evidence": Path(run_dir) / ev}, record_skip=("evidence",))


UNDER_WAY = ("drafting", "approved", "running")


def check_engines(run_dir: Path, cfg: Dict[str, Any], scopes=("loop",), where: str = "") -> None:
    run_dir = Path(run_dir)
    for scope in scopes:
        for pj_path in sorted((run_dir / "inner" / scope).glob("*/probe.json")):
            pj = read_json(pj_path, None)
            if not isinstance(pj, dict) or pj.get("state") not in UNDER_WAY:
                continue
            camp = run_dir / pj["campaign_dir"] if pj.get("campaign_dir") else pj_path.parent / "campaign"
            if not (camp / ".ramulus").is_dir():
                continue
            qid = pj.get("qid") or pj_path.parent.name
            inner.engine_change(cfg, pj.get("campaign_engine") or pj.get("engine"),
                                what=f"probe {qid} ({pj_path.parent.relative_to(run_dir).as_posix()})", camp=camp,
                                fresh_hint=f"./qloop.sh expand --name {run_dir.name} --qid {qid} --fresh",
                                where=where or f"this run's configuration ({run_dir / 'config.json'})")


def find_probe_dir(run_dir: Path, qid: str) -> Optional[Path]:
    for scope in ("loop", "controls"):
        d = Path(run_dir) / "inner" / scope / qid
        if (d / "probe.json").is_file():
            return d
    return None


def review_command(run_dir: Path, *, review: Optional[str], approve: Optional[str], revise: Optional[str],
                   feedback: Optional[str], by: Optional[str], log: Callable[[str], None] = print) -> int:
    from .expand import _text_or_file
    from .report import run_busy
    qid = (review or approve or revise or "").strip()
    d = find_probe_dir(run_dir, qid)
    if d is None:
        log(f"No probe found for question '{qid}' in run '{Path(run_dir).name}' "
            f"(checked inner/loop/{qid} and inner/controls/{qid}).")
        return 1
    st = read_json(d / "probe.json", {}) or {}
    waiting = st.get("awaiting_review")
    page = d / REVIEW_FILE
    rel = d.relative_to(Path(run_dir)).as_posix()
    if not waiting or st.get("state") != "drafting":
        log(f"Probe for {qid} does not currently have a setup draft awaiting review (state: {st.get('state')}). "
            "Probes pause for review only when inner.probe_auto_approve is false and the setup task has produced a draft."
            + (f" The previous review page remains at {rel}/{REVIEW_FILE}." if page.is_file() else ""))
        return 1
    if review:
        log(page.read_text(encoding="utf-8").rstrip() if page.is_file()
            else f"({rel}/{REVIEW_FILE} has not been written yet; wait a few seconds and try again)")
        return 0
    req = d / REVIEW_REQUEST
    if req.exists():
        log(f"Probe for {qid} already has a pending review decision ({rel}/{REVIEW_REQUEST}) not yet delivered to the "
            f"engine. Wait for it to be processed (check status or reviews in {rel}/probe.json) before submitting another.")
        return 5
    who = (by or "").strip() or None
    if approve:
        if not who:
            raise ConfigError("--approve requires --by <name> so the reviewer can be recorded")
        entry: Dict[str, Any] = {"action": "approve", "by": who, "at": now_iso(), "candidate": waiting}
    else:
        text = _text_or_file(feedback).strip() if feedback else ""
        if not text:
            raise ConfigError("--revise requires --feedback <text-or-file> with revision instructions")
        entry = {"action": "revise", "feedback": text, "by": who, "at": now_iso(), "candidate": waiting}
    write_json(req, entry)
    what = "approval" if approve else "revision feedback"
    if run_busy(run_dir):
        log(f"Recorded {what} ({rel}/{REVIEW_REQUEST}): the active run command will deliver it to the engine within "
            "one poll interval (inner.poll_seconds), record the result in probe.json reviews, and log it in its terminal.")
    else:
        log(f"Recorded {what} ({rel}/{REVIEW_REQUEST}). No process is currently running on this run; the next "
            f"`./qloop.sh run --name {Path(run_dir).name}`"
            + (" (or `controls` for control questions)" if "/controls/" in f"/{rel}/" else "")
            + " will deliver it to the engine and continue.")
    return 0


def type_line(q: Dict[str, Any]) -> str:
    from .questions import TYPES
    t = q.get("type") or ""
    return f"{t}: {TYPES[t]}" if t in TYPES else ""


def title_of(q: Dict[str, Any]) -> str:
    t = str(q.get("title") or "").strip()
    return t.splitlines()[0].strip() if t else str(q["qid"])


def run_probe(ex, q: Dict[str, Any], scout: Optional[Dict[str, Any]], prev: str, notes: str) -> Optional[Dict[str, Any]]:
    from .explore import scout_brief
    from .questions import card
    from .templates import InnerPrompts, TemplateError
    ctx = ex.ctx
    cfg, runner = ctx.cfg, ctx.runner
    run_dir = Path(ctx.dir)
    base = f"{ctx.scope}/{q['qid']}"
    owner = run_dir / "inner" / ctx.scope / q["qid"]
    done = read_json(owner / "row.json", None)
    if isinstance(done, dict):
        return done
    s = inner.settings(cfg)
    ip = InnerPrompts.load(run_dir / "prompts", topic=getattr(ctx.prompts, "topic", None))
    problems = ip.problems()
    if problems:
        raise TemplateError("Inner prompt template errors:\n  - " + "\n  - ".join(problems))
    probe = Probe(cfg=cfg, run_dir=run_dir, runner=runner, owner=owner, task_id=f"{base}/probe-ramulus", kind="probe",
                  qid=q["qid"], scope=ctx.scope, budget=s["probe_tasks"], limits=s["limits"], at_budget=s["at_budget"],
                  auto_approve=bool(s["probe_auto_approve"]), log=runner.log, estimate_usd=estimate(cfg, s["probe_tasks"]))
    if probe.state == "new" and not (owner / "question.md").is_file():
        title = title_of(q)
        qtext = ip.question(title, q["statement"], type_line(q), CONTEXT_NAME)
        ctext = ip.render("context.md", {"title": title, "question": card(q), "scout_report": scout_brief(scout),
                                         "proposer_notes": notes, "previous_attempts": prev,
                                         "exploration_record": FIRST_ATTEMPT})
        files, ctx_base = inner.probe_baselines(cfg)
        bad = inner.baseline_problems(cfg)
        if bad:
            raise ConfigError("Configuration errors:\n  - " + "\n  - ".join(bad))
        stext = ip.baseline(title, q["statement"], type_line(q)) if inner.statement_baseline(cfg) else None
        probe.prepare(qtext, ctext, inner_version="p" + ip.version(), overrides=inner.overrides(cfg, "probe", run_dir),
                      baselines=files, context_as_baseline=ctx_base, statement=stext)
    state = probe.drive()
    if state is None:
        return None
    if state in SETUP_ENDS:
        row = setup_row(probe)
        write_json(owner / "row.json", row)
        return row
    summary = probe.summary()
    spec = report_spec(probe, task_id=f"{base}/explore-ramulus", prompts=ip, q_card=card(q),
                       scout_report=scout_brief(scout), summary=summary, meta={"qid": q["qid"], "explorer": "ramulus"})
    res = runner.run(spec)
    if res is None:
        return None
    row = inner_row(probe, res=res, summary=summary, evidence_dir=owner / "evidence")
    write_json(owner / "row.json", row)
    probe._set("reported", "row written")
    return row
