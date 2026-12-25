"""Build and run the gateway for the role and job given by the environment."""

from __future__ import annotations

import json
import os
import sys
from typing import Dict, Optional, Tuple

from .. import __version__
from ..core.util import utc_now
from ..engine.engine import Engine
from .mcp import Server
from .roles import CHILD_ROLES, tools_for
from .tools import Context

INSTRUCTIONS = {
    "root": "Ramulus coordinator tools. Every mutating tool is one engine transition that checks the protocol, "
            "writes the files, runs verify_tree.py, and rolls back on error. Read the errors and act on them.",
    "route_selector": "Submit your one selector report with submit_selector_report; validate first with "
                      "check_selector_report. Then stop.",
    "constructor": "Write your revision to the output path on your card, then submit_construction. Then stop.",
    "checker": "Write your report body in your job home, then submit_check. Then stop.",
    "problem_setup": "Write the draft pack and transcriptions, validate with check_problem_pack, then "
                     "submit_problem_pack. Then stop.",
    "observer": "Read-only campaign inspection.",
}


def resolve_context(env: Dict[str, str]) -> Tuple[Context, Optional[str]]:
    workspace = env.get("RAMULUS_WORKSPACE")
    if not workspace:
        raise SystemExit("RAMULUS_WORKSPACE is not set")
    role = env.get("RAMULUS_ROLE", "observer")
    engine = Engine(workspace, actor=role)
    if role in CHILD_ROLES:
        job_id, token = env.get("RAMULUS_JOB"), env.get("RAMULUS_JOB_TOKEN")
        try:
            job = engine.job(job_id) if job_id else None
        except KeyError:
            job = None
        if job is None or job.role != role or not token or token != job.token:
            return Context(engine, "observer"), f"job binding for role {role} is missing or invalid"
        return Context(engine, role, job_id, token), None
    if role not in ("root", "observer"):
        return Context(engine, "observer"), f"unknown role {role!r}"
    return Context(engine, role), None


def build_server(env: Optional[Dict[str, str]] = None) -> Server:
    env = dict(os.environ if env is None else env)
    ctx, problem = resolve_context(env)
    engine = ctx.engine
    log_path = (engine.ws.job_dir(ctx.job_id) / "gateway.jsonl") if ctx.job_id else engine.ws.state / "gateway.jsonl"

    def call_log(name: str, ok: bool, error: Optional[str]) -> None:
        record = {"at": utc_now(), "role": ctx.role, "job": ctx.job_id, "tool": name, "ok": ok,
                  "error": (error or "")[:2000] or None}
        with open(log_path, "a", encoding="utf-8") as handle:
            handle.write(json.dumps(record) + "\n")

    instructions = INSTRUCTIONS[ctx.role]
    if problem:
        instructions = f"{instructions} (Restricted: {problem}.)"
        print(f"ramulus gateway: {problem}; serving read-only tools", file=sys.stderr)
    return Server("ramulus", __version__, tools_for(ctx), instructions=instructions, call_log=call_log)


def main() -> int:
    build_server().serve()
    return 0
