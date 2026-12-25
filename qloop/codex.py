"""Run each agent task as one ``codex exec`` process."""
from __future__ import annotations

import json
import os
import re
import shutil
import socket
import stat
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any, Callable, Dict, Iterable, List, Optional, Tuple

from . import netcheck
from .config import (PKG_ROOT, codex_bin, codex_env_additions, record_max_bytes, role_effort, role_model,
                     shell_network, stop_rule_text, stuck_minutes, web_search)
from .ledger import Crashed, FatalStop, Interrupted, Ledger, Stop
from .usage import read_exec_log
from .util import now_iso, read_json, write_json
from .watch import STOP_FILE, Activity, watch

MAX_ARG_BYTES = 100_000
PROCWRAP = PKG_ROOT / "qloop" / "procwrap.py"
RUNNING_FILE = "running.json"
RECORD_ALWAYS_SKIP = frozenset({".tmp", "PROMPT.md"})
RECORD_SKIP_DIRS = frozenset({".venv", "venv", "pylibs", "site-packages", "node_modules", "__pycache__", ".cache",
                              ".git"})
START_FILE_MAX_BYTES = 20 * 1024 * 1024


def copy_start_files(src: Path, home: Path) -> List[str]:
    src, copied = Path(src), []
    if not src.is_dir():
        return copied
    for root, dirs, files in os.walk(src):
        dirs[:] = [d for d in dirs if d not in RECORD_SKIP_DIRS and d not in RECORD_ALWAYS_SKIP]
        for name in files:
            p = Path(root) / name
            try:
                st = os.lstat(p)
                if not stat.S_ISREG(st.st_mode) or st.st_size > START_FILE_MAX_BYTES or name in RECORD_ALWAYS_SKIP:
                    continue
                rel = p.relative_to(src)
                (home / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(p, home / rel)
                copied.append(rel.as_posix())
            except OSError:
                continue
    return sorted(copied)


_TRANSIENT_NET_RE = re.compile(
    r"tls handshake|stream disconnected|unexpected eof|connection reset|context deadline exceeded|"
    r"high demand|websocket protocol error|timed out|\b500\b|\b502\b|\b503\b|\b504\b",
    re.I,
)
MAX_PURE_NET_RETRIES = 25


def _restore_home(src: Path, dst: Path) -> List[str]:
    src, copied = Path(src), []
    if not src.is_dir():
        return copied
    for root, dirs, files in os.walk(src):
        dirs[:] = [d for d in dirs if d not in RECORD_SKIP_DIRS and d not in RECORD_ALWAYS_SKIP]
        for name in files:
            p = Path(root) / name
            try:
                st = os.lstat(p)
                if not stat.S_ISREG(st.st_mode) or name in RECORD_ALWAYS_SKIP:
                    continue
                rel = p.relative_to(src)
                (dst / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(p, dst / rel)
                copied.append(rel.as_posix())
            except OSError:
                continue
    return sorted(copied)


def _home_stats(path: Path, skip_top: Iterable[str] = ()) -> Tuple[int, int]:
    path = Path(path)
    if not path.is_dir():
        return 0, 0
    top = os.path.abspath(str(path))
    skip_top_set = set(skip_top)
    n_files, n_bytes = 0, 0
    for root, dirs, files in os.walk(path):
        is_top = os.path.abspath(root) == top
        dirs[:] = [d for d in dirs if d not in RECORD_SKIP_DIRS and d not in RECORD_ALWAYS_SKIP
                   and not (is_top and d in skip_top_set)]
        for name in files:
            if name in RECORD_ALWAYS_SKIP or (is_top and name in skip_top_set):
                continue
            p = os.path.join(root, name)
            try:
                st = os.lstat(p)
            except OSError:
                continue
            if stat.S_ISREG(st.st_mode):
                n_files += 1
                n_bytes += st.st_size
    return n_files, n_bytes


def copy_inputs(src: Path, dst: Path) -> List[str]:
    src, dst = Path(src), Path(dst)
    copied: List[str] = []
    try:
        st = os.lstat(src)
    except OSError:
        return copied
    if stat.S_ISREG(st.st_mode):
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        return ["."]
    if not stat.S_ISDIR(st.st_mode):
        return copied
    for root, dirs, files in os.walk(src):
        dirs.sort()
        for name in sorted(files):
            p = Path(root) / name
            try:
                if not stat.S_ISREG(os.lstat(p).st_mode):
                    continue
                rel = p.relative_to(src)
                (dst / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(p, dst / rel)
                copied.append(rel.as_posix())
            except OSError:
                continue
    return copied


def _tree_bytes(path: str) -> int:
    total = 0
    for root, _dirs, files in os.walk(path):
        for name in files:
            try:
                st = os.lstat(os.path.join(root, name))
            except OSError:
                continue
            if stat.S_ISREG(st.st_mode):
                total += st.st_size
    return total


def copy_record(home: Path, dst: Path, max_file_bytes: Optional[int],
                skip_top: Iterable[str] = ()) -> List[Dict[str, Any]]:
    home = Path(home)
    top = os.path.abspath(str(home))
    skip_top = set(skip_top)
    skipped: List[Dict[str, Any]] = []

    def ignore(dirpath: str, names: List[str]) -> List[str]:
        out = []
        for name in names:
            if name in RECORD_ALWAYS_SKIP:
                out.append(name)
                continue
            p = os.path.join(dirpath, name)
            try:
                st = os.lstat(p)
            except OSError:
                continue
            rel = os.path.relpath(p, home)
            if name in skip_top and os.path.abspath(dirpath) == top:
                out.append(name)
                skipped.append({"path": rel, "kind": "input",
                                "bytes": _tree_bytes(p) if stat.S_ISDIR(st.st_mode) else st.st_size})
            elif stat.S_ISDIR(st.st_mode) and name in RECORD_SKIP_DIRS:
                out.append(name)
                skipped.append({"path": rel, "kind": "dir", "bytes": _tree_bytes(p)})
            elif stat.S_ISREG(st.st_mode) and max_file_bytes is not None and st.st_size > max_file_bytes:
                out.append(name)
                skipped.append({"path": rel, "kind": "file", "bytes": st.st_size})
        return out

    shutil.copytree(home, dst, ignore=ignore, symlinks=True)
    return skipped


SALVAGE_ON = ("timed_out", "stuck", "stopped_by_hand", "stopped", "unparsable_answer")


@dataclass
class TaskSpec:
    task_id: str
    prompt: str
    role: str
    timeout_minutes: Optional[float] = None
    meta: Dict[str, Any] = field(default_factory=dict)
    check: Optional[Callable[[str], bool]] = None
    expect: Optional[Dict[str, Any]] = None
    model: Optional[str] = None
    effort: Optional[str] = None
    web_search: Optional[bool] = None
    shell_network: Optional[bool] = None
    estimate_usd: Optional[float] = None
    salvage: Optional[Callable[[Path], Optional[str]]] = None
    kind: Optional[str] = None
    start_files: Optional[Path] = None
    start_map: Optional[Dict[str, Path]] = None
    record_skip: Tuple[str, ...] = ()
    salvage_on: Tuple[str, ...] = SALVAGE_ON


def settle(cfg: Dict[str, Any], spec: TaskSpec) -> TaskSpec:
    return replace(spec,
                   model=spec.model or role_model(cfg, spec.role),
                   effort=spec.effort or role_effort(cfg, spec.role),
                   web_search=web_search(cfg, spec.role) if spec.web_search is None else bool(spec.web_search),
                   shell_network=(shell_network(cfg, spec.role) if spec.shell_network is None
                                  else bool(spec.shell_network)))


def answer_text(res: Optional[Dict[str, Any]]) -> str:
    if not res:
        return ""
    if res.get("salvaged"):
        return res.get("salvaged_answer") or ""
    return res.get("last_message") or ""


def policy(home: Path, web_search: bool, shell_network: bool, block_slash_tmp: bool = True,
           hide_key: bool = True, sandbox_mode: str = "workspace-write") -> List[str]:
    args = ["-c", 'approval_policy="never"', "-c", "sandbox_mode=" + json.dumps(sandbox_mode),
            "-c", "sandbox_workspace_write.writable_roots=" + json.dumps([str(home)]),
            "-c", "sandbox_workspace_write.network_access=" + ("true" if shell_network else "false"),
            "-c", 'web_search="' + ("live" if web_search else "disabled") + '"',
            "-c", "project_root_markers=[]"]
    if block_slash_tmp:
        args += ["-c", "sandbox_workspace_write.exclude_slash_tmp=true"]
    if hide_key:
        args += ["-c", "shell_environment_policy.ignore_default_excludes=false"]
    for feature in ("multi_agent", "multi_agent_v2"):
        args += ["--disable", feature]
    return args


def command(cfg: Dict[str, Any], spec: TaskSpec, home: Path, last: Path, prompt_arg: str) -> List[str]:
    spec = settle(cfg, spec)
    return [codex_bin(cfg), "exec", "-C", str(home), "--skip-git-repo-check", "--json", "-o", str(last),
            *policy(home, bool(spec.web_search), bool(spec.shell_network), bool(cfg.get("block_slash_tmp", True)),
                    bool(cfg.get("hide_api_key_from_commands", True)),
                    str(cfg.get("sandbox_mode") or "workspace-write")),
            "-m", str(spec.model), "-c", "model_reasoning_effort=" + json.dumps(spec.effort), prompt_arg]


def resume_command(cfg: Dict[str, Any], spec: TaskSpec, home: Path, last: Path,
                   session_id: str, prompt_arg: str) -> List[str]:
    spec = settle(cfg, spec)
    return [codex_bin(cfg), "exec", "-C", str(home), "resume", "--skip-git-repo-check", "--json", "-o", str(last),
            *policy(home, bool(spec.web_search), bool(spec.shell_network), bool(cfg.get("block_slash_tmp", True)),
                    bool(cfg.get("hide_api_key_from_commands", True)),
                    str(cfg.get("sandbox_mode") or "workspace-write")),
            "-m", str(spec.model), "-c", "model_reasoning_effort=" + json.dumps(spec.effort),
            session_id, prompt_arg]


RESUME_WHY = {
    "stuck": "was stopped because it showed no activity for a long time (a command may have hung, so do not "
             "simply run the same command again)",
    "timed_out": "was stopped at its time limit",
    "stopped_by_hand": "was stopped by the operator",
    "stopped": "was stopped because the whole run was halted",
}
RESUME_TAIL = (" Your working directory is now a new folder at a different path, so use relative paths. "
               "Environments, caches, downloads and very large files from before were not kept. If a file you "
               "remember writing is not in the folder, recreate it from your conversation history. Your full "
               "instructions are in PROMPT.md in the working directory: re-read what they say about the final "
               "response before you give it.")


def resume_prompt(prev_problem: str, restored_count: int) -> str:
    if prev_problem == "unparsable_answer":
        return ("Your previous final message did not match the required output format (for example missing or "
                "invalid final JSON). Do not redo finished work. Check your working directory if needed, and "
                "output ONLY the exact required final response matching the original instructions." + RESUME_TAIL)
    why = RESUME_WHY.get(prev_problem, "was interrupted before it finished (for example by a temporary "
                                       "network/proxy disconnect)")
    if restored_count > 0:
        return (f"Your previous turn {why}. Do NOT restart from scratch. Your working directory already contains "
                "the files that were saved from your earlier work (run ls to verify). Continue directly from where "
                "you left off, finish any remaining steps, and output the exact required final response."
                + RESUME_TAIL)
    return (f"Your previous turn {why}, and no files from your earlier work were saved. Do NOT redo your completed "
            "work from scratch; use the findings already in your conversation history, finish any remaining "
            "steps, and output the exact required final response." + RESUME_TAIL)


def failed(res: Dict[str, Any]) -> bool:
    return (not res.get("timed_out") and res.get("returncode") not in (0, None)
            and not (res.get("last_message") or "").strip())


class Runner:
    def __init__(self, cfg: Dict[str, Any], run_dir: Path, ledger: Ledger, log: Callable[[str], None] = print):
        self.cfg, self.run_dir, self.ledger, self.log = cfg, Path(run_dir), ledger, log
        self.sem = threading.BoundedSemaphore(int(cfg["parallel"]))
        self.max_attempts = int(cfg.get("max_attempts_per_task", 3))
        self.stop_reason: Optional[str] = None
        self.stop_exc: Optional[Stop] = None
        self._procs: Dict[int, subprocess.Popen] = {}
        self._lock = threading.Lock()
        self.launched = 0

    def task_dir(self, spec: TaskSpec) -> Path:
        return self.run_dir / "tasks" / spec.task_id

    def result(self, spec: TaskSpec) -> Optional[Dict[str, Any]]:
        return read_json(self.task_dir(spec) / "result.json")

    def stop(self, exc: Stop) -> None:
        with self._lock:
            if self.stop_exc is None:
                self.stop_exc, self.stop_reason = exc, str(exc)
        if isinstance(exc, FatalStop):
            self.kill_all()

    def kill_all(self) -> None:
        with self._lock:
            procs = list(self._procs.values())
        for p in procs:
            if p.poll() is None:
                try:
                    p.terminate()
                except OSError:
                    pass

    def _env(self, spec: TaskSpec, own_tmp: Path) -> Dict[str, str]:
        env = os.environ.copy()
        env.update(codex_env_additions())
        env["CODEX_HOME"] = str(self.run_dir / "codex_home")
        if self.cfg.get("block_slash_tmp", True):
            env["TMPDIR"] = str(own_tmp)
        env["QLOOP_ROLE"], env["QLOOP_TASK"] = spec.role, spec.task_id
        env["QLOOP_KIND"] = spec.kind or spec.role
        if spec.expect:
            env["QLOOP_EXPECT"] = json.dumps(spec.expect)
        else:
            env.pop("QLOOP_EXPECT", None)
        return env

    def _session_exists(self, tid: str) -> bool:
        sroot = self.run_dir / "codex_home" / "sessions"
        if not tid or not sroot.is_dir():
            return False
        return any(sroot.rglob(f"*{tid}*.jsonl"))

    def _pick_resume_target(self, d: Path, skip_top: Iterable[str] = ()) -> Optional[Tuple[str, str]]:
        history = read_json(d / "attempts.json", []) or []
        bad_tids = {a.get("resumed_from") for a in history if a.get("resume_failed") and a.get("resumed_from")}
        stalled: Dict[str, int] = {}
        for a in history:
            if a.get("resume_no_progress") and a.get("resumed_from"):
                stalled[a["resumed_from"]] = stalled.get(a["resumed_from"], 0) + 1
        bad_tids |= {t for t, k in stalled.items() if k >= 2}
        prob_by_n = {int(a.get("attempt") or 0): str(a.get("problem") or "launch_failed") for a in history}
        cands: List[Tuple[int, str, int, str]] = []
        for ev in sorted(d.glob("events-*.jsonl")):
            try:
                att_n = int(ev.stem.split("-", 1)[1])
            except (IndexError, ValueError):
                att_n = 0
            s = read_exec_log(ev)
            tid = s.get("thread_id")
            if not tid or tid in bad_tids or not self._session_exists(tid):
                continue
            try:
                sz = ev.stat().st_size
            except OSError:
                continue
            if s.get("started", 0) < 1 and sz < 200:
                continue
            cands.append((att_n, tid, sz, prob_by_n.get(att_n, "launch_failed")))
        if not cands:
            return None
        home_files, _ = _home_stats(d / "home", skip_top)
        if home_files > 0:
            ht_path = d / "home_thread.txt"
            if ht_path.is_file():
                htid = ht_path.read_text(encoding="utf-8", errors="ignore").strip()
                matched = [c for c in cands if c[1] == htid]
                if matched:
                    return matched[-1][1], matched[-1][3]
            substantial = [c for c in cands if c[2] >= 5000]
            pick = substantial[-1] if substantial else cands[-1]
            return pick[1], pick[3]
        pick = max(cands, key=lambda c: (c[2], c[0]))
        return pick[1], pick[3]

    def _attempt(self, spec: TaskSpec, d: Path) -> Dict[str, Any]:
        d.mkdir(parents=True, exist_ok=True)
        info = {"task_id": spec.task_id, "role": spec.role, "model": spec.model, "effort": spec.effort,
                "web_search": spec.web_search, "shell_network": spec.shell_network, "meta": spec.meta}
        if spec.estimate_usd is not None:
            info["estimate_usd"] = spec.estimate_usd
        if spec.kind:
            info["kind"] = spec.kind
        if (read_json(d / "task.json", {}) or {}) != info:
            write_json(d / "task.json", info)
        (d / "prompt.txt").write_text(spec.prompt, encoding="utf-8")
        n = len(list(d.glob("events-*.jsonl"))) + 1
        events, err, last = d / f"events-{n:02d}.jsonl", d / f"stderr-{n:02d}.log", d / f"last-{n:02d}.md"
        (self.run_dir / "tmp").mkdir(parents=True, exist_ok=True)
        home = Path(tempfile.mkdtemp(prefix="task-", dir=self.run_dir / "tmp"))
        own_tmp = home / ".tmp"
        own_tmp.mkdir()
        if spec.start_files is not None:
            copy_start_files(Path(spec.start_files), home)
        for rel, src in (spec.start_map or {}).items():
            copy_inputs(Path(src), home / rel)
        rc, timed_out, t0 = None, False, time.time()
        skipped: List[Dict[str, Any]] = []
        stop_why: Optional[str] = None
        limit = spec.timeout_minutes
        stuck_m = stuck_minutes(self.cfg)
        stop_file, running = d / STOP_FILE, d / RUNNING_FILE
        stop_file.unlink(missing_ok=True)
        resume_tid: Optional[str] = None
        resume_failed = False
        prompt_name = "<prompt.txt>"
        try:
            resume_target = self._pick_resume_target(d, spec.record_skip) if n > 1 else None
            if resume_target is not None:
                resume_tid, prev_prob = resume_target
                restored = _restore_home(d / "home", home)
                (home / "PROMPT.md").write_text(spec.prompt, encoding="utf-8")
                prompt_arg = resume_prompt(prev_prob, len(restored))
                prompt_name = f"<resume-prompt-{n:02d}.txt>"
                (d / f"resume-prompt-{n:02d}.txt").write_text(prompt_arg, encoding="utf-8")
                cmd = resume_command(self.cfg, spec, home, last, resume_tid, prompt_arg)
                self.log(f"  {spec.task_id}: resuming session {resume_tid[:8]}... (restored {len(restored)} workspace file(s))")
            else:
                prompt_arg = spec.prompt
                if len(spec.prompt.encode("utf-8")) > MAX_ARG_BYTES:
                    (home / "PROMPT.md").write_text(spec.prompt, encoding="utf-8")
                    prompt_arg = ("Your full instructions are in PROMPT.md in your working directory. Read the whole "
                                  "file and follow it exactly.")
                cmd = command(self.cfg, spec, home, last, prompt_arg)
            hard_s = None if limit is None else float(limit) * 60
            stuck_s = None if stuck_m is None else stuck_m * 60
            with open(events, "w") as ev, open(err, "w") as er:
                proc = subprocess.Popen([sys.executable, str(PROCWRAP), "--", *cmd], stdout=ev, stderr=er,
                                        stdin=subprocess.DEVNULL, cwd=str(home), env=self._env(spec, own_tmp))
                with self._lock:
                    self._procs[proc.pid] = proc
                    self.launched += 1
                started = now_iso()

                def heartbeat(run_s: float, idle_s: float) -> None:
                    try:
                        write_json(running, {"task_id": spec.task_id, "role": spec.role,
                                             "kind": spec.kind or spec.role, "attempt": n,
                                             "pid": proc.pid, "host": socket.gethostname(), "started_at": started,
                                             "updated_at": now_iso(), "running_seconds": round(run_s),
                                             "idle_seconds": round(idle_s), "limit_minutes": limit,
                                             "stuck_minutes": stuck_m})
                    except OSError:
                        pass
                try:
                    heartbeat(0, 0)
                    activity = Activity(proc.pid, [events, err], home, self.run_dir / "codex_home" / "sessions")
                    rc, stop_why = watch(proc, hard_s, stuck_s, activity, on_poll=heartbeat,
                                         requested=stop_file.exists)
                    if stop_why:
                        proc.terminate()
                        try:
                            proc.wait(timeout=30)
                        except subprocess.TimeoutExpired:
                            proc.kill()
                        rc, timed_out = None, True
                except BaseException:
                    proc.terminate()
                    try:
                        proc.wait(timeout=20)
                    except BaseException:
                        proc.kill()
                    raise
                finally:
                    with self._lock:
                        self._procs.pop(proc.pid, None)
                    running.unlink(missing_ok=True)
                    stop_file.unlink(missing_ok=True)
            out_home = d / "home"
            new_files, new_bytes = _home_stats(home, spec.record_skip)
            old_files, old_bytes = _home_stats(out_home, spec.record_skip) if out_home.is_dir() else (0, 0)
            last_preview = last.read_text(encoding="utf-8", errors="replace") if last.exists() else ""
            attempt_ok = (not timed_out and rc == 0 and bool(last_preview.strip()))
            keep_old_home = (out_home.is_dir() and not attempt_ok and old_files > 0
                             and new_files < old_files and new_bytes < old_bytes)
            if keep_old_home:
                skipped = []
            else:
                if out_home.exists():
                    shutil.rmtree(out_home)
                skipped = copy_record(home, out_home, record_max_bytes(self.cfg), spec.record_skip)
        finally:
            shutil.rmtree(home, ignore_errors=True)
        rec = self.ledger.task_record(d)
        this = read_exec_log(events)
        cur_tid = this.get("thread_id") or resume_tid
        err_txt = err.read_text(encoding="utf-8", errors="ignore") if err.exists() else ""
        joined_errs = err_txt + "\n" + "\n".join(this.get("errors") or [])
        if resume_tid:
            if "thread/resume failed" in joined_errs or "no rollout found" in joined_errs:
                resume_failed = True
        if cur_tid and not resume_failed and (d / "home").is_dir() and not keep_old_home:
            if new_files > 0 or attempt_ok:
                (d / "home_thread.txt").write_text(cur_tid + "\n", encoding="utf-8")
        audit_logs = [p for p in sorted(d.glob("events-*.jsonl"))
                      if cur_tid and read_exec_log(p).get("thread_id") == cur_tid] or [events]
        found = netcheck.audit(audit_logs, bool(spec.web_search), bool(spec.shell_network))
        text = last.read_text(encoding="utf-8", errors="replace") if last.exists() else ""
        this_items = sum(int(v) for k, v in (this.get("items") or {}).items() if k != "error")
        pure_net_disconnect = (
            not timed_out and rc not in (0, None) and not text.strip()
            and not resume_failed and not this["model_errors"] and not this["fatal_errors"]
            and this_items == 0 and int(this.get("completed") or 0) == 0
            and bool(_TRANSIENT_NET_RE.search(joined_errs))
        )
        resume_no_progress = bool(
            resume_tid and not resume_failed and not pure_net_disconnect and not timed_out
            and rc not in (0, None) and not text.strip()
            and this_items == 0 and int(this.get("completed") or 0) == 0
        )
        res = {"task_id": spec.task_id, "role": spec.role, "kind": spec.kind or spec.role, "web_search": spec.web_search,
               "shell_network": spec.shell_network, "attempt": n,
               "returncode": rc, "timed_out": timed_out, "stop_rule": stop_why,
               "seconds": round(time.time() - t0, 1), "limit_minutes": limit,
               "stuck_minutes": stuck_m if stop_why == "stuck" else None,
               "last_message": text, "violations": found["violations"],
               "network_attempts": found["network_attempts"], "commands_run": found["commands_run"],
               "searches_run": found["searches_run"], "upload_like_commands": found["upload_like_commands"],
               "record_skipped": skipped,
               "model": spec.model, "effort": spec.effort,
               "usage": rec["usage"], "cost_usd": rec["cost_usd"], "estimated_usd": rec["estimated_usd"],
               "models_seen": rec["models_seen"], "cli_version": rec["cli_version"],
               "model_errors": this["model_errors"][-3:], "fatal_errors": this["fatal_errors"][-3:],
               "thread_id": cur_tid, "resumed_from": resume_tid, "resume_failed": resume_failed,
               "pure_net_disconnect": pure_net_disconnect, "resume_no_progress": resume_no_progress,
               "meta": spec.meta,
               "cmd": [c if c != prompt_arg else prompt_name for c in cmd]}
        if timed_out:
            res["usable"], res["problem"] = False, {"stuck": "stuck", "by_hand": "stopped_by_hand"}.get(
                stop_why or "", "timed_out")
        elif failed(res):
            res["usable"], res["problem"] = False, "launch_failed"
        elif spec.check is not None and not spec.check(text):
            res["usable"], res["problem"] = False, "unparsable_answer"
        else:
            res["usable"], res["problem"] = True, None
        return res

    @staticmethod
    def counted_attempts(d: Path) -> int:
        return sum(1 for a in read_json(Path(d) / "attempts.json", []) or [] if a.get("counted"))

    def run(self, spec: TaskSpec) -> Optional[Dict[str, Any]]:
        spec = settle(self.cfg, spec)
        old = self.result(spec)
        if old is not None and old.get("usable"):
            return old
        d = self.task_dir(spec)
        res, tried, net_retries = old, 0, 0
        max_in_cmd = int(self.cfg.get("max_attempts_per_command", self.max_attempts))
        while True:
            if self.counted_attempts(d) >= self.max_attempts or tried >= max_in_cmd or net_retries >= MAX_PURE_NET_RETRIES:
                return res
            if self.stop_reason:
                return res if res is not None and res.get("usable") else None
            with self.sem:
                if self.stop_reason:
                    return None
                self.ledger.reserve(spec.task_id, d, spec.role, spec.model, spec.estimate_usd,
                                    kind=spec.kind)
                try:
                    res = self._attempt(spec, d)
                finally:
                    self.ledger.release(spec.task_id)
            rec = self.ledger.task_record(d)
            res.update(usage=rec["usage"], cost_usd=rec["cost_usd"], estimated_usd=rec["estimated_usd"])
            fatal = res["model_errors"] or res["fatal_errors"]
            stopped = (not res["usable"] and self.stop_exc is not None and not fatal
                       and not (res["last_message"] or "").strip())
            if stopped:
                res["problem"] = "stopped"
            if (not res["usable"] and not fatal and spec.salvage is not None and res["problem"] in spec.salvage_on):
                saved = spec.salvage(d / "home")
                if saved is not None:
                    res.update(usable=True, salvaged=True, salvage_reason=res["problem"], salvaged_answer=saved)
            pure_net = bool(res.get("pure_net_disconnect")) and not (fatal or stopped)
            history = read_json(d / "attempts.json", []) or []
            history.append({"attempt": res["attempt"], "problem": res["problem"],
                            "counted": not (fatal or stopped or res.get("resume_failed") or pure_net),
                            "salvaged": bool(res.get("salvaged")), "model": spec.model, "effort": spec.effort,
                            "stop_rule": res.get("stop_rule"), "seconds": res.get("seconds"),
                            "thread_id": res.get("thread_id"), "resumed_from": res.get("resumed_from"),
                            "resume_failed": bool(res.get("resume_failed")),
                            "pure_net_disconnect": pure_net,
                            "resume_no_progress": bool(res.get("resume_no_progress")), "at": now_iso()})
            write_json(d / "attempts.json", history)
            write_json(d / "result.json", res)
            if res["model_errors"]:
                raise FatalStop("Model unavailable (Codex error): " + res["model_errors"][0])
            if res["fatal_errors"]:
                raise FatalStop("Codex reported a non-retryable error (e.g., invalid API key, exhausted quota, or spend limit reached): " + res["fatal_errors"][0])
            if pure_net:
                net_retries += 1
            elif not res.get("resume_failed"):
                tried += 1
                net_retries = 0
            cost = res["cost_usd"] + res["estimated_usd"]
            flag = f", problem: {res['problem']}" if res["problem"] else ""
            if pure_net:
                flag += f" (transient network disconnect with zero progress, not counted {net_retries}/{MAX_PURE_NET_RETRIES})"
            if res.get("stop_rule"):
                flag += f" ({stop_rule_text(res['stop_rule'], self.cfg, limit_minutes=spec.timeout_minutes)})"
            if res.get("salvaged"):
                flag += ", salvaged saved report"
            vio = ", violations: " + ",".join(v["what"] for v in res["violations"]) if res["violations"] else ""
            self.log(f"  {spec.task_id}: {res['seconds']:.0f}s, ~${cost:.2f}{flag}{vio}")
            if res["usable"]:
                return res
            if stopped:
                return None
            if res.get("stop_rule") == "by_hand":
                return res
            if (res.get("problem") == "launch_failed" and not res.get("resume_failed")
                    and self.counted_attempts(d) < self.max_attempts and tried < max_in_cmd
                    and net_retries < MAX_PURE_NET_RETRIES):
                if pure_net:
                    wait_s = min(30 * (2 ** min(max(net_retries - 1, 0), 4)), 300)
                else:
                    wait_s = min(30 * (2 ** min(max(tried - 1, 0), 3)), 180)
                self.log(f"  {spec.task_id}: network/stream interrupted; waiting {wait_s}s before resuming...")
                deadline = time.time() + wait_s
                while time.time() < deadline:
                    if self.stop_reason:
                        return None
                    time.sleep(min(2.0, max(0.0, deadline - time.time())))

    def run_many(self, specs: List[TaskSpec]) -> Dict[str, Optional[Dict[str, Any]]]:
        res = parallel(self, self.run, specs)
        return {specs[i].task_id: r for i, r in res.items()}


def parallel(runner: Runner, fn: Callable[[Any], Any], items: List[Any], workers: Optional[int] = None) -> Dict[int, Any]:
    out: Dict[int, Any] = {}
    if not items:
        return out
    first: Optional[Stop] = None
    error: Optional[BaseException] = None
    width = workers if workers is not None else 2 * int(runner.cfg["parallel"])
    with ThreadPoolExecutor(max_workers=max(1, min(len(items), width))) as pool:
        futs = {pool.submit(fn, it): i for i, it in enumerate(items)}
        try:
            for f in as_completed(futs):
                i = futs[f]
                out[i] = None
                try:
                    out[i] = f.result()
                except Stop as exc:
                    runner.stop(exc)
                    first = first or exc
                except Exception as exc:  # noqa: BLE001
                    runner.stop(Crashed(f"Internal error: {exc!r}"))
                    error = error or exc
        except KeyboardInterrupt:
            runner.stop(Interrupted("Interrupted (Ctrl-C or SIGTERM)"))
            runner.kill_all()
            raise
    if error is not None:
        raise error
    if first is not None:
        raise first
    return out
