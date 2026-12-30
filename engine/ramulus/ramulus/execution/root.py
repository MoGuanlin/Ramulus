"""Launching the root coordinator as a Codex session."""

from __future__ import annotations

import subprocess
import time
from pathlib import Path
from typing import Any, List, Optional

from ..core import journal
from ..core.util import utc_now
from . import codex, events

KICKOFF = (
    "You are /root, the research coordinator of this Ramulus campaign. Read AGENTS.md, RESEARCH_PROMPT.md, "
    "and your role contract .ramulus/contracts/root.md completely. Execute RESEARCH_PROMPT.md from the "
    "persisted workspace files (Section 9: startup or resume), acting on the campaign only through the "
    "ramulus MCP tools. Continue the research cycle until the closure criterion is met or the user changes "
    "or ends the objective; while children work, wait with await_events."
)
CONTINUE = (
    "Continue coordinating the campaign from the recorded state (campaign_status, next_actions). Process "
    "returned results, reassign lost tasks, and wait for children with await_events. The campaign is still "
    "active; no TERMINATE ends it."
)


def root_contract(engine: Any) -> str:
    return (engine.ws.contracts / "root.md").read_text(encoding="utf-8")


def interactive_command(engine: Any, prompt: Optional[str] = None) -> List[str]:
    return codex.root_command(engine.config, engine.ws.root, prompt=prompt or KICKOFF, headless=False,
                              developer_instructions=root_contract(engine))


def run_interactive(engine: Any, prompt: Optional[str] = None) -> int:
    cmd = interactive_command(engine, prompt)
    journal.append(engine.ws.journal, "root_session_started", "operator", mode="interactive")
    return subprocess.call(cmd, cwd=str(engine.ws.root), env=codex.subprocess_env(engine.config))


def run_headless(engine: Any, *, max_turns: Optional[int] = None, sleep=time.sleep,
                 log=print, min_turn_seconds: float = 60.0) -> str:
    config = engine.config
    capacity = config["capacity"]
    state_dir = engine.ws.state / "root"
    state_dir.mkdir(parents=True, exist_ok=True)
    contract = root_contract(engine)
    session: Optional[str] = None
    delay = float(capacity["initial_delay_seconds"])
    failures = 0
    numbers = (path.name[4:].split(".", 1)[0] for path in state_dir.glob("turn*.*"))
    previous = max((int(n) for n in numbers if n.isdecimal()), default=0)
    turn = previous
    journal.append(engine.ws.journal, "root_session_started", "operator", mode="headless")
    while True:
        current = engine.config
        if current.get("closed"):
            return "closed"
        if current.get("paused"):
            return "paused"
        if max_turns is not None and turn - previous >= max_turns:
            return "max_turns"
        turn += 1
        stem = state_dir / f"turn{turn:04d}"
        log_path, err_path, last = stem.with_suffix(".jsonl"), stem.with_suffix(".stderr"), stem.with_suffix(".last.md")
        if session:
            cmd = codex.root_resume_command(current, engine.ws.root, session, CONTINUE, last, contract)
        else:
            cmd = codex.root_command(current, engine.ws.root, prompt=KICKOFF, headless=True,
                                     last_message=last, developer_instructions=contract)
        started = time.time()
        with open(log_path, "ab") as out, open(err_path, "ab") as err:
            code = subprocess.call(cmd, cwd=str(engine.ws.root), stdout=out, stderr=err,
                                   stdin=subprocess.DEVNULL, env=codex.subprocess_env(current))
        analysis = events.analyze(log_path, capacity["patterns"], err_path,
                                  current["runner"].get("fatal_patterns") or [])
        session = analysis.session_id or session
        log(f"{utc_now()} root turn {turn}: exit {code}, session {session}")
        if analysis.fatal_error:
            return f"root stopped on an error no retry can fix; see {log_path}"
        if analysis.capacity_error:
            failures += 1
            if failures >= int(capacity["max_attempts"]):
                journal.append(engine.ws.journal, "root_capacity_blocked", "operator", attempts=failures)
                return "capacity_blocked"
            sleep(delay)
            delay = min(delay * 2, float(capacity["max_delay_seconds"]))
            continue
        failures, delay = 0, float(capacity["initial_delay_seconds"])
        if code != 0 and not session:
            return f"root failed to start (exit {code}); see {err_path}"
        elapsed = time.time() - started
        if elapsed < min_turn_seconds:
            engine.tick(actor="operator")
            sleep(min_turn_seconds - elapsed)
