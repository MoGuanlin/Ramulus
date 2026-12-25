"""The job runner: one detached process per child, supervising one ``codex exec``."""

from __future__ import annotations

import argparse
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

from ..core.util import utc_now
from . import codex, events, watchdog

KICKOFF = (
    "You are {identity}, a fresh child agent with one bounded assignment in a Ramulus research campaign. "
    "Read AGENTS.md and CARD.md in your working directory completely, then do exactly the assigned task. "
    "Persist your result only through the ramulus MCP submit tool named in CARD.md, and stop after a "
    "successful submission. Never create, spawn, or delegate to any agent or descendant."
)
RESUME_AFTER_CAPACITY = (
    "Your previous turn was interrupted by a temporary model-capacity error. Continue your assignment "
    "(CARD.md) from where you stopped; nothing has changed about the task. Submit with the tool named in "
    "CARD.md when complete. Never create, spawn, or delegate to any agent."
)
CONTINUE = (
    "Your assignment has no persisted submission yet. Continue the task in CARD.md until it is complete, "
    "then submit it with the tool named there; if a submission was rejected, fix every listed problem and "
    "submit again. Never create, spawn, or delegate to any agent."
)


def _runner_env() -> Dict[str, str]:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(codex.PACKAGE_ROOT) + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env.pop("RAMULUS_JOB_TOKEN", None)
    env.pop("RAMULUS_JOB", None)
    env.pop("RAMULUS_ROLE", None)
    return env


def spawn_detached(engine: Any, job: Any) -> int:
    cmd = [sys.executable, "-m", "ramulus.execution.runner", "--detach", str(engine.ws.root), job.job_id]
    out = subprocess.run(cmd, capture_output=True, text=True, env=_runner_env(), timeout=120,
                         cwd=str(engine.ws.root), check=False)
    if out.returncode != 0:
        raise RuntimeError(f"runner spawn failed: {out.stderr.strip()[-2000:]}")
    return int(out.stdout.strip().splitlines()[-1])


def _detach(root: str, job_id: str) -> int:
    from ..core.workspace import Workspace

    ws = Workspace(root)
    log = ws.job_dir(job_id) / "runner.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    with open(log, "ab") as handle:
        proc = subprocess.Popen([sys.executable, "-m", "ramulus.execution.runner", root, job_id],
                                stdin=subprocess.DEVNULL, stdout=handle, stderr=subprocess.STDOUT,
                                cwd=root, env=_runner_env(), start_new_session=True, close_fds=True)
    print(proc.pid, flush=True)
    return 0


class Follower:
    def __init__(self, path: Path):
        self.path = Path(path)
        self.offset = 0

    def new_events(self) -> List[Dict[str, Any]]:
        if not self.path.exists():
            return []
        with open(self.path, "rb") as handle:
            handle.seek(self.offset)
            data = handle.read()
        cut = data.rfind(b"\n")
        if cut < 0:
            return []
        self.offset += cut + 1
        out = []
        for line in data[: cut + 1].decode("utf-8", "replace").splitlines():
            line = line.strip()
            if line.startswith("{"):
                try:
                    out.append(json.loads(line))
                except ValueError:
                    pass
        return out


def _terminate(proc: subprocess.Popen, grace: float = 10.0) -> None:
    if proc.poll() is not None:
        return
    try:
        os.killpg(proc.pid, signal.SIGTERM)
    except (ProcessLookupError, PermissionError):
        return
    deadline = time.time() + grace
    while proc.poll() is None and time.time() < deadline:
        time.sleep(0.2)
    if proc.poll() is None:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        proc.wait()


class Runner:
    def __init__(self, root: str, job_id: str, *, engine: Any = None, sleep=time.sleep):
        from ..engine.engine import Engine

        self.engine = engine or Engine(root, actor="runner")
        self.job_id = job_id
        self.sleep = sleep
        self.current: Optional[subprocess.Popen] = None

    def _stop_signal(self, signum, frame) -> None:
        if self.current is not None:
            _terminate(self.current, grace=5.0)
        sys.exit(128 + signum)

    def run(self) -> str:
        signal.signal(signal.SIGTERM, self._stop_signal)
        engine, job_id = self.engine, self.job_id
        job = engine.job(job_id)
        if job.state != "running":
            return f"not running ({job.state})"
        config = engine.config
        capacity = config["capacity"]
        settings = config["runner"]
        home = engine.ws.job_home(job_id)
        logs = engine.ws.job_dir(job_id) / "logs"
        logs.mkdir(parents=True, exist_ok=True)
        session = job.session_id
        prompt = KICKOFF.format(identity=job.identity) if not session else CONTINUE
        delay = float(capacity["initial_delay_seconds"])
        capacity_attempts = 0
        continuations = 0
        attempt = len(job.attempts)
        while True:
            attempt += 1
            stem = logs / f"attempt{attempt:03d}"
            log, err, last = stem.with_suffix(".jsonl"), stem.with_suffix(".stderr"), stem.with_suffix(".last.md")
            cmd = codex.child_command(config, engine.ws.root, job, home, prompt, last, resume_session=session)
            started = utc_now()
            try:
                outcome = self._attempt(cmd, home, log, err, config, settings)
            except OSError as exc:
                engine.job_update(job_id, attempt={"n": attempt, "started": started, "ended": utc_now(),
                                                   "error": f"launch error: {exc}"})
                engine.job_finished(job_id, "launch_error", note=f"could not start codex: {exc}")
                return "launch_error"
            analysis = events.analyze(log, capacity["patterns"], err, settings.get("fatal_patterns") or [])
            session = analysis.session_id or session
            engine.job_update(job_id, session_id=session, codex_pid=None,
                              attempt={"n": attempt, "started": started, "ended": utc_now(),
                                       "exit": outcome["exit"], "resumed": bool(outcome["resumed"]),
                                       "capacity_error": analysis.capacity_error,
                                       "spawn_attempt": outcome["spawn"] or analysis.spawn_attempt,
                                       "errors": analysis.errors[-5:], "log": engine.ws.rel(log)})
            if outcome["spawn"] or analysis.spawn_attempt:
                evidence = outcome["evidence"] or analysis.spawn_evidence
                engine.record_violation(job_id, "agent_spawn_attempt", evidence)
                engine.job_finished(job_id, "spawn_violation",
                                    note="stopped: the child attempted to create an agent (prohibited)")
                return "spawn_violation"
            job = engine.committed_job(job_id)
            if job.submission:
                engine.job_finished(job_id, "submitted")
                return "submitted"
            if job.state != "running":
                return f"ended externally ({job.state})"
            if analysis.fatal_error:
                engine.job_finished(job_id, "fatal_error",
                                    note="codex failed with an error no retry can fix (see the attempt log): "
                                         + (analysis.errors[-1][:300] if analysis.errors else "no message"))
                return "fatal_error"
            if analysis.capacity_error:
                capacity_attempts += 1
                if capacity_attempts >= int(capacity["max_attempts"]):
                    engine.job_finished(job_id, "capacity_blocked",
                                        note=f"model capacity unavailable after {capacity_attempts} attempts; "
                                             "left pending with the same model for the user")
                    return "capacity_blocked"
                engine.job_event(job_id, "job_capacity_wait", attempt=attempt, delay_seconds=delay,
                                 model=job.model, errors=analysis.errors[-2:])
                self.sleep(delay)
                delay = min(delay * 2, float(capacity["max_delay_seconds"]))
                prompt = RESUME_AFTER_CAPACITY if session else KICKOFF.format(identity=job.identity)
                continue
            capacity_attempts, delay = 0, float(capacity["initial_delay_seconds"])
            if session and continuations < int(settings["max_continuations"]):
                continuations += 1
                prompt = CONTINUE
                continue
            engine.job_finished(job_id, "no_submission",
                                note=f"the child ended without a persisted submission (exit {outcome['exit']})")
            return "no_submission"

    def _attempt(self, cmd: List[str], home: Path, log: Path, err: Path, config: Dict[str, Any],
                 settings: Dict[str, Any]) -> Dict[str, Any]:
        engine = self.engine
        interval = float(settings["watchdog_interval_seconds"])
        grace = float(settings["post_submit_grace_seconds"])
        follower = Follower(log)
        spawn, evidence = False, []
        submitted_at: Optional[float] = None
        with open(log, "ab") as out, open(err, "ab") as errout:
            proc = subprocess.Popen(cmd, cwd=str(home), stdin=subprocess.DEVNULL, stdout=out, stderr=errout,
                                    env=codex.subprocess_env(config), start_new_session=True, close_fds=True)
            self.current = proc
            engine.job_update(self.job_id, codex_pid=proc.pid)
            session_recorded = False
            while proc.poll() is None:
                _wait(proc, interval)
                for event in follower.new_events():
                    if not session_recorded and event.get("type") == "thread.started" and event.get("thread_id"):
                        engine.job_update(self.job_id, session_id=event["thread_id"])
                        session_recorded = True
                    if events.is_spawn_event(event):
                        spawn = True
                        evidence.append(json.dumps(event)[:400])
                for pid, argv in watchdog.descendant_agents(proc.pid):
                    spawn = True
                    evidence.append(f"process {pid}: {' '.join(argv)[:300]}")
                if spawn:
                    _terminate(proc)
                    break
                if submitted_at is None and engine.committed_job(self.job_id).submission:
                    submitted_at = time.time()
                if submitted_at is not None and time.time() - submitted_at > grace:
                    _terminate(proc)
                    break
            self.current = None
        resumed = "resume" in cmd[1:3]
        return {"exit": proc.returncode, "spawn": spawn, "evidence": evidence, "resumed": resumed}


def _wait(proc: subprocess.Popen, interval: float) -> None:
    try:
        proc.wait(timeout=interval)
    except subprocess.TimeoutExpired:
        pass


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(prog="ramulus-runner", description=__doc__.splitlines()[0])
    parser.add_argument("--detach", action="store_true", help="start a detached runner and print its pid")
    parser.add_argument("root")
    parser.add_argument("job_id")
    args = parser.parse_args(argv)
    if args.detach:
        return _detach(args.root, args.job_id)
    runner = Runner(args.root, args.job_id)
    outcome = runner.run()
    print(f"{utc_now()} {args.job_id}: {outcome}", flush=True)
    try:
        runner.engine.tick(actor="runner")
    except Exception as exc:
        print(f"{utc_now()} tick after {args.job_id} failed: {exc}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
