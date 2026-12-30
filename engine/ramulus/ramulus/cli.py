"""``ramulus``: the operator's command line."""

from __future__ import annotations

import argparse
import difflib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

from . import __version__
from .core import journal
from .core.schema import DEFAULT_MAX_CHILDREN, DEFAULT_MAX_OPEN_NODES, DEFAULT_MIN_OPEN_NODES
from .engine import Engine, EngineError, TransitionError
from .engine.config import ROLES


def _print(data: Any, as_json: bool = True) -> None:
    if as_json or not isinstance(data, str):
        print(json.dumps(data, indent=2, ensure_ascii=False, default=str))
    else:
        print(data)


def _engine(path: str) -> Engine:
    engine = Engine(path, actor="operator")
    if not engine.ws.is_initialized():
        raise SystemExit(f"{engine.ws.root} is not a Ramulus campaign (create one with `ramulus new`)")
    return engine


def _role_values(items: Optional[List[str]], what: str) -> Dict[str, str]:
    values: Dict[str, str] = {}
    for item in items or []:
        role, sep, value = item.partition("=")
        if not sep or role not in ROLES:
            raise SystemExit(f"--{what} expects ROLE=VALUE with ROLE in {list(ROLES)}; got {item!r}")
        values[role] = value
    return values


def _text_or_file(value: str) -> str:
    path = Path(value).expanduser()
    try:
        if path.is_file():
            return path.read_text(encoding="utf-8")
    except OSError:
        pass
    return value


def _limit_values(args: argparse.Namespace) -> Dict[str, int]:
    return {name: value for name, value in (("max_children", args.max_children),
                                            ("max_open_nodes", args.max_open_nodes),
                                            ("min_open_nodes", args.min_open_nodes)) if value is not None}


def _add_limit_arguments(p: argparse.ArgumentParser, default: bool) -> None:
    suffix = " (default %(default)s)" if default else ""
    p.add_argument("--max-children", type=int, default=DEFAULT_MAX_CHILDREN if default else None,
                   help="most child agents active at one time" + suffix)
    p.add_argument("--max-open-nodes", type=int, default=DEFAULT_MAX_OPEN_NODES if default else None,
                   help="most open frontier nodes" + suffix)
    p.add_argument("--min-open-nodes", type=int, default=DEFAULT_MIN_OPEN_NODES if default else None,
                   help="open-node floor: below it the root assigns selectors targeting N0000 one at a time" + suffix)


def cmd_new(args: argparse.Namespace) -> int:
    overrides: Dict[str, Any] = {"codex": {}}
    models = _role_values(args.model, "model")
    efforts = _role_values(args.effort, "effort")
    if models:
        overrides["codex"]["models"] = models
    if efforts:
        overrides["codex"]["efforts"] = efforts
    if args.codex_bin:
        overrides["codex"]["bin"] = args.codex_bin
    if args.no_child_network:
        overrides["codex"]["child_network_access"] = False
    limits = _limit_values(args)
    if limits:
        overrides["limits"] = limits
    note = args.note or ""
    if note and not note.endswith("\n\n"):
        note = note.rstrip("\n") + "\n\n"
    if bool(args.pack) == bool(args.question):
        raise SystemExit("give either --question with --baseline documents, or --pack")
    if args.question:
        if args.references:
            raise SystemExit("--references goes with --pack; with --question, pass --baseline and --context")
        if not args.baseline:
            raise SystemExit("--question needs at least one --baseline document")
        engine = Engine.create_from_question(args.campaign, _text_or_file(args.question), args.baseline,
                                             context=args.context or [], workspace_note=note,
                                             overrides=overrides, auto_approve=args.auto_approve)
        launched = [] if args.no_start else engine.tick()
        job = engine.jobs()[-1]
        print(f"Created campaign {engine.ws.root} from the research question and "
              f"{len(args.baseline)} baseline document(s).")
        print(f"A problem_setup child ({job.identity}) " + ("is drafting the problem pack." if launched else
              "is queued to draft the problem pack (`ramulus tick CAMPAIGN` starts it)."))
        if args.auto_approve:
            print("The pack is approved automatically once the child submits a valid draft; "
                  "`ramulus status CAMPAIGN` shows when. Then: `ramulus root CAMPAIGN`.")
        else:
            print("Next: `ramulus review CAMPAIGN` when it has submitted, then `ramulus approve CAMPAIGN` "
                  "or `ramulus revise CAMPAIGN --feedback ...`.")
        return 0
    if args.baseline or args.context or args.auto_approve:
        raise SystemExit("--baseline, --context, and --auto-approve go with --question")
    engine = Engine.create(args.campaign, args.pack, workspace_note=note, references=args.references,
                           overrides=overrides)
    problems = engine.preflight()
    print(f"Created campaign {engine.ws.root} from pack {engine.pack.pack_id}.")
    if problems:
        print("Before initializing, fix:\n" + "\n".join(f"- {p}" for p in problems))
    else:
        print("Next: `ramulus root CAMPAIGN` (the root initializes the research) or `ramulus init CAMPAIGN`.")
    return 0


def cmd_review(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    review = engine.setup_review()
    if args.json:
        _print(review)
        return 0
    print(f"Problem setup: {review['state'].upper()}" + (" (auto-approve)" if review["auto_approve"] else ""))
    for job in review["jobs"]:
        print(f"  {job['job_id']} {job['identity']}: {job['state']}" + (f" ({job['outcome']})" if job["outcome"] else ""))
    if "pack" not in review:
        revision, working = review.get("revision"), review.get("working_job")
        if revision:
            print(f"\nRevision in progress, after your feedback of {revision['requested_at']}:\n  {revision['feedback']}")
            if revision["superseded_candidate"]:
                print(f"The previous draft ({revision['superseded_candidate']}/) is superseded by that feedback; "
                      "it is kept for reference and can no longer be approved.")
            print("No new draft has been submitted yet.")
        else:
            print("No draft has been submitted yet.")
        if working:
            print(f"The setup child {working['identity']} ({working['job_id']}) is {working['state']}; "
                  "run `ramulus review` again after it submits its draft.")
        else:
            print("No setup child is working on it; ask for a draft with "
                  "`ramulus revise CAMPAIGN --feedback TEXT|FILE`.")
        return 0
    pack = review["pack"]
    print(f"\nCandidate {review['candidate']}/ — {pack['title']} [{pack['pack_id']}]")
    print(f"\nSummary: {review['summary']}")
    print(f"\nObjective: {pack['objective'] or '(written in slots/objective_and_closure.md)'}")
    print("\nClosure statements (claim_key " + pack["closure_claim_key"] + "):")
    for item in pack["closure_statements"]:
        print(f"  - {item['id']}: {item['summary']}")
    print("\nBaseline:")
    for item in pack["baseline"]:
        print(f"  - {item['dir']}/: {item['summary']}")
    print("\nBounds: " + (", ".join(f"{b['name']} = {b['initial']} ({b['initial_statement']})" for b in pack["bounds"])
                          or "none"))
    print("Research directions: " + ", ".join(d["label"] for d in pack["research_directions"])
          + f" (root: {pack['root_direction']})")
    if pack["slot_overrides"]:
        print("Hand-written slots: " + ", ".join(pack["slot_overrides"]))
    if review["notes"]:
        print("\nNOTES.md:\n" + review["notes"].rstrip())
    print("\nRendered protocol preview:")
    for rel in review["preview"]:
        print(f"  {engine.ws.root / rel}")
    if review["state"] == "review":
        print("\nApprove with `ramulus approve CAMPAIGN`, or ask for changes with "
              "`ramulus revise CAMPAIGN --feedback TEXT|FILE`.")
    return 0


def cmd_sync_protocol(args: argparse.Namespace) -> int:
    _print(_engine(args.campaign).sync_protocol(actor="operator", renew_queued=args.renew_queued))
    return 0


def cmd_approve(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    result = engine.approve_setup(actor="operator")
    print(f"Approved {result['title']} [{result['pack_id']}]; the protocol files are rendered and fixed.")
    if result["problems_before_initialize"]:
        print("Before initializing, fix:\n" + "\n".join(f"- {p}" for p in result["problems_before_initialize"]))
    else:
        print("Next: `ramulus root CAMPAIGN` (the root initializes the research).")
    return 0


def cmd_revise(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    job = engine.revise_setup(_text_or_file(args.feedback), actor="operator")
    launched = engine.tick()
    print(f"A fresh problem_setup child ({job.identity}) " + ("is revising the draft." if job.job_id in launched
          else "is queued to revise the draft."))
    return 0


def cmd_limits(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    changes = _limit_values(args)
    limits = engine.set_limits(**changes) if changes else engine.limits
    print(f"max children: {limits['max_children']}; max open nodes: {limits['max_open_nodes']}; "
          f"min open nodes: {limits['min_open_nodes']}")
    if changes:
        print("The protocol files state the new limits; children already running finish their tasks.")
    return 0


def cmd_source_proxy(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    if args.port is not None or args.clear:
        engine.set_source_proxy(args.port)
    port = engine.config["sources"]["local_proxy_port"]
    print(f"fetch_source proxy: http://127.0.0.1:{port}" if port is not None
          else "fetch_source proxy: inherited from environment")
    return 0


def cmd_protocol(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    if args.adopt_progress is not None:
        if args.diff or args.adopt:
            raise ValueError("use --adopt-progress separately from --diff or --adopt")
        changed = engine.adopt_progress_rules(args.adopt_progress.read_text(encoding="utf-8"))
        print("Updated progress rules." if changed else "Progress rules already match.")
        return 0
    if args.adopt:
        changed = engine.adopt_protocol(actor="operator")
        print(f"Adopted the revised protocol text in {', '.join(changed)}. Children already running keep the text "
              "they started with; unpause to continue." if changed
              else "The protocol files already match the current templates.")
        return 0
    drift = engine.protocol_drift()
    if not drift:
        print("The protocol files match the current templates.")
        return 0
    for rel, text in sorted(drift.items()):
        if args.diff:
            current = (engine.ws.root / rel).read_text(encoding="utf-8")
            sys.stdout.writelines(difflib.unified_diff(current.splitlines(keepends=True), text.splitlines(keepends=True),
                                                       f"{rel} (campaign)", f"{rel} (current templates)"))
        else:
            print(f"{rel} differs from the current templates")
    print("Once you approve the revised text: `ramulus pause`, then `ramulus protocol --adopt`.")
    return 0


def cmd_init(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    _print(engine.initialize())
    return 0


def cmd_root(args: argparse.Namespace) -> int:
    from .execution import root

    engine = _engine(args.campaign)
    state = engine.setup_state()
    if state not in (None, "approved"):
        raise SystemExit(f"the problem setup is {state}; review and approve it first (`ramulus review`, "
                         "`ramulus approve`)")
    if args.print_command:
        print(" ".join(_shell_quote(a) for a in root.interactive_command(engine, args.prompt)))
        return 0
    if args.headless:
        outcome = root.run_headless(engine, max_turns=args.max_turns)
        print(f"root supervisor stopped: {outcome}")
        return 0 if outcome in ("closed", "paused", "max_turns") else 1
    return root.run_interactive(engine, args.prompt)


def _shell_quote(arg: str) -> str:
    import shlex
    return shlex.quote(arg)


def cmd_status(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    status = engine.status()
    if args.json:
        _print(status)
        return 0
    c = status["campaign"]
    state = "COMPLETED" if c["closed"] else ("PAUSED" if c["paused"] else ("ACTIVE" if c["initialized"] else "NOT INITIALIZED"))
    if c["setup"] in ("drafting", "review"):
        state = f"PROBLEM SETUP ({c['setup']})"
    print(f"{c['title']} [{c['pack_id'] or 'pack not approved yet'}]: {state}")
    for bound in status["bounds"].values():
        print(f"  {bound['name']} = {bound['value']}  ({bound['statement']}; {bound['evidence_path']})")
    floor = status["limits"]["min_open_nodes"]
    print(f"Children active: {len(status['active_children'])}/{status['limits']['max_active_children']}; "
          f"open nodes: {len(status['open_frontier'])}/{status['limits']['max_open_nodes']}"
          + (f" (floor {floor})" if floor > 1 else ""))
    for line in status["open_frontier"]:
        print(f"  {line['node_id']}: {line['state']} -> {line['next']}")
    if status["pending_jobs"]:
        print("Pending assignments:")
        for line in status["pending_jobs"]:
            print(f"  {line['job_id']} {line['identity']}: {line['task']} [{line['state']}] -> {line['output']}")
    print("Next actions:")
    for action in status["next_actions"] or [{"action": "await running children"}]:
        print(f"  - {action['action']}")
    return 0


def cmd_jobs(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    for job in engine.jobs():
        if args.all or job.is_pending:
            print(f"{job.job_id} {job.state:<10} {job.kind:<12} {job.target} {job.identity} "
                  f"{job.outcome or ''}".rstrip())
    return 0


def cmd_job(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    data = engine.job(args.job).to_dict()
    data.pop("token", None)
    _print(data)
    return 0


def cmd_tick(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    _print({"launched": engine.tick(actor="operator")})
    return 0


def cmd_daemon(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    print(f"dispatching queued jobs every {args.interval}s (Ctrl-C to stop)")
    try:
        while True:
            launched = engine.tick(actor="operator")
            if launched:
                print(f"{time.strftime('%H:%M:%S')} launched {', '.join(launched)}", flush=True)
            time.sleep(args.interval)
    except KeyboardInterrupt:
        return 0


def cmd_process(args: argparse.Namespace) -> int:
    _print(_engine(args.campaign).process_job(args.job, actor="operator"))
    return 0


def cmd_reassign(args: argparse.Namespace) -> int:
    job = _engine(args.campaign).reassign_job(args.job, args.reason, actor="operator")
    _print({"job_id": job.job_id, "identity": job.identity, "supersedes": job.supersedes})
    return 0


def cmd_retry(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    job = engine.retry_blocked(args.job, actor="operator")
    _print({"job_id": job.job_id, "state": job.state, "launched": engine.tick(actor="operator")})
    return 0


def cmd_stop(args: argparse.Namespace) -> int:
    job = _engine(args.campaign).stop_job(args.job, actor="operator")
    _print({"job_id": job.job_id, "state": job.state})
    return 0


def cmd_pause(args: argparse.Namespace) -> int:
    _engine(args.campaign).set_paused(True, actor="operator")
    print("paused: no new children are launched; running children finish their tasks")
    return 0


def cmd_unpause(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    engine.set_paused(False, actor="operator")
    _print({"launched": engine.tick(actor="operator")})
    return 0


def cmd_resume(args: argparse.Namespace) -> int:
    _print(_engine(args.campaign).resume(actor="operator"))
    return 0


def cmd_checkpoint(args: argparse.Namespace) -> int:
    result = _engine(args.campaign).checkpoint(actor="operator")
    _print(result)
    return 0 if result["validator_exit"] == 0 else 1


def cmd_audit(args: argparse.Namespace) -> int:
    result = _engine(args.campaign).audit()
    _print(result)
    return 0 if not (result["violations"] or result["journal_errors"] or result["validator_errors"]) else 1


def cmd_journal(args: argparse.Namespace) -> int:
    engine = _engine(args.campaign)
    for event in journal.tail(engine.ws.journal, args.tail):
        detail = {k: v for k, v in event.items() if k not in ("at", "event", "actor", "prev", "seq")}
        print(f"{event.get('at')} {event.get('event')} [{event.get('actor')}] {json.dumps(detail, default=str)[:300]}")
    return 0


def cmd_report(args: argparse.Namespace) -> int:
    from .report import campaign_report

    text = campaign_report(_engine(args.campaign))
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
        print(args.out)
    else:
        print(text, end="")
    return 0


def cmd_search(args: argparse.Namespace) -> int:
    from .core.search import SearchIndex

    engine = _engine(args.campaign)
    for hit in SearchIndex(engine.ws).search(args.query, scopes=args.scope, limit=args.limit):
        print(f"{hit['path']}:{hit['lines']}  ({hit['score']})")
        print("    " + hit["excerpt"][:240].replace("\n", " "))
    return 0


def cmd_dashboard(args: argparse.Namespace) -> int:
    from .dashboard import serve

    serve(_engine(args.campaign), host=args.host, port=args.port)
    return 0


def cmd_mcp(args: argparse.Namespace) -> int:
    from .gateway.server import build_server

    env = dict(os.environ, RAMULUS_WORKSPACE=str(Path(args.campaign).resolve()), RAMULUS_ROLE=args.role)
    build_server(env).serve()
    return 0


def cmd_rules(args: argparse.Namespace) -> int:
    from .protocol.ledger import MECHANISMS, coverage, load_rules

    rules = load_rules()
    if args.id:
        _print([r for r in rules if r["id"] in args.id])
        return 0
    report = coverage(rules)
    if args.json:
        _print(report)
        return 0
    print(f"{report['rules']} rules from {', '.join(report['by_source'])}")
    print("By tier: " + ", ".join(f"{k} {v}" for k, v in report["by_tier"].items()))
    print("By scope: " + ", ".join(f"{k} {v}" for k, v in report["by_scope"].items()))
    print("Enforcement (a rule can have several):")
    for name, count in report["by_mechanism"].items():
        print(f"  {count:4d}  {name}: {MECHANISMS[name]}")
    unenforced = report["unenforced_code_or_permission"]
    print(f"Code/permission rules without a mechanism: {len(unenforced)}")
    return 0


def cmd_render(args: argparse.Namespace) -> int:
    from .protocol import load_pack, render_protocol

    pack = load_pack(args.pack)
    campaign = pack.golden_campaign_slots() if args.parity else {
        "workspace_path": str(Path(args.out).resolve()), "workspace_note": "",
        "max_children": args.max_children, "max_open_nodes": args.max_open_nodes,
        "min_open_nodes": args.min_open_nodes}
    out = Path(args.out)
    for rel, text in render_protocol(pack, campaign, system=not args.parity).items():
        target = out / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
        print(target)
    return 0


def cmd_doctor(args: argparse.Namespace) -> int:
    from .execution import codex

    checks: List[Dict[str, Any]] = []

    def record(name: str, ok: Optional[bool], detail: str) -> None:
        checks.append({"check": name, "ok": ok, "detail": detail})
        mark = {True: "ok  ", False: "FAIL", None: "warn"}[ok]
        print(f"[{mark}] {name}: {detail}")

    record("python", sys.version_info >= (3, 10), sys.version.split()[0])
    engine = _engine(args.campaign) if args.campaign else None
    config = engine.config if engine else {"codex": {"bin": "codex", "models": {}, "efforts": {},
                                                     "root_sandbox": "read-only", "child_sandbox": "workspace-write",
                                                     "web_search": "live", "extra_config": []}}
    binary = codex.resolve_bin(config)
    found = shutil.which(binary) or (os.path.isfile(binary) and binary)
    if not found:
        record("codex binary", False, f"{binary} not found (set codex.bin or RAMULUS_CODEX_BIN)")
        return 1
    version = subprocess.run([binary, "--version"], capture_output=True, text=True)
    record("codex binary", version.returncode == 0, (version.stdout or version.stderr).strip() or binary)

    with tempfile.TemporaryDirectory(prefix="ramulus-doctor-") as tmp:
        tmp_path = Path(tmp)
        (tmp_path / "AGENTS.md").write_text("RAMULUS-OUTER-MARKER\n")
        home = tmp_path / "home"
        writable = tmp_path / "out"
        outside = tmp_path / "outside"
        for d in (home, writable, outside):
            d.mkdir()
        (home / "AGENTS.md").write_text("RAMULUS-HOME-MARKER\n")
        subprocess.run(["git", "init", "-q", str(tmp_path)], capture_output=True)
        policy = codex.policy_args(config["codex"]["child_sandbox"], [str(writable)], False,
                                   config["codex"].get("web_search"), list(config["codex"].get("extra_config") or []))
        probe = subprocess.run([binary, "debug", "prompt-input", *policy, "probe"], cwd=str(home),
                               capture_output=True, text=True, timeout=120)
        record("child configuration accepted", probe.returncode == 0,
               "codex accepted the child policy overrides" if probe.returncode == 0 else probe.stderr.strip()[-400:])
        if probe.returncode == 0:
            text = probe.stdout
            ok = "RAMULUS-HOME-MARKER" in text and "RAMULUS-OUTER-MARKER" not in text
            record("AGENTS.md isolation", ok, "a child loads only its home AGENTS.md" if ok else
                   "project_root_markers=[] did not isolate the home AGENTS.md")
        sandbox_cmd = [binary, "sandbox", "-c", 'sandbox_mode="workspace-write"',
                       "-c", f"sandbox_workspace_write.writable_roots={codex.toml_array([str(writable)])}",
                       "sh", "-c", f"touch {outside}/probe"]
        try:
            subprocess.run(sandbox_cmd, cwd=str(home), capture_output=True, text=True, timeout=60)
            escaped = (outside / "probe").exists()
            record("sandbox write confinement", None if escaped else True,
                   "writes outside the writable roots were NOT blocked on this host; the content ledger "
                   "audit (restore + violation record) is the only backstop" if escaped else
                   "writes outside a child's writable roots are blocked")
        except (subprocess.TimeoutExpired, OSError) as exc:
            record("sandbox write confinement", None, f"could not probe the sandbox: {exc}")

    if engine:
        from .gateway.server import build_server

        for role in ("root", "observer"):
            server = build_server({"RAMULUS_WORKSPACE": str(engine.ws.root), "RAMULUS_ROLE": role})
            reply = server.handle({"jsonrpc": "2.0", "id": 1, "method": "tools/list"})
            names = sorted(t["name"] for t in reply["result"]["tools"])
            record(f"gateway ({role})", bool(names), f"{len(names)} tools")
        audit = engine.audit()
        clean = not (audit["violations"] or audit["journal_errors"] or audit["validator_errors"])
        record("campaign audit", clean, "clean" if clean else json.dumps(audit)[:400])
    return 0 if all(c["ok"] is not False for c in checks) else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="ramulus", description="Ramulus: a protocol-enforcing research tree engine for Codex agents.")
    parser.add_argument("--version", action="version", version=f"ramulus {__version__}")
    sub = parser.add_subparsers(dest="command", required=True)

    def add(name: str, func, help_text: str, campaign: bool = True) -> argparse.ArgumentParser:
        p = sub.add_parser(name, help=help_text, description=help_text)
        if campaign:
            p.add_argument("campaign", help="campaign workspace directory")
        p.set_defaults(func=func)
        return p

    p = add("new", cmd_new, "Create a campaign: from a research question and baseline documents (a problem_setup "
                            "child drafts the problem pack for your review), or from a ready problem pack.")
    p.add_argument("--question", help="the research question (text, or a file containing it)")
    p.add_argument("--baseline", action="append", metavar="PATH",
                   help="a baseline document or directory: user-designated CREDIBLE literature (repeatable)")
    p.add_argument("--context", action="append", metavar="PATH",
                   help="a context-only document or directory, never baseline (repeatable)")
    p.add_argument("--auto-approve", action="store_true",
                   help="approve the drafted pack without review once it validates")
    p.add_argument("--no-start", action="store_true", help="queue the setup child without starting it")
    p.add_argument("--pack", help="a ready problem pack directory (e.g. problems/three_dim_emst)")
    p.add_argument("--references", help="with --pack: directory copied to the workspace's references/")
    p.add_argument("--note", help="workspace note inserted into RESEARCH_PROMPT.md Section 3")
    p.add_argument("--model", action="append", metavar="ROLE=MODEL", help="Codex model per role (repeatable)")
    p.add_argument("--effort", action="append", metavar="ROLE=EFFORT", help="reasoning effort per role")
    p.add_argument("--codex-bin", help="path to the codex executable")
    p.add_argument("--no-child-network", action="store_true",
                   help="children search the web only through Codex's web search tool; their shells get no network")
    _add_limit_arguments(p, default=True)
    p = add("limits", cmd_limits, "Operator only: show or change the child and open-node caps and the open-node floor.")
    _add_limit_arguments(p, default=False)
    p = add("source-proxy", cmd_source_proxy, "Operator only: show or set this campaign's paper download proxy.")
    proxy = p.add_mutually_exclusive_group()
    proxy.add_argument("--port", type=int, help="use the HTTP proxy on 127.0.0.1 at this port for fetch_source")
    proxy.add_argument("--clear", action="store_true", help="restore proxy settings from the gateway environment")
    p = add("protocol", cmd_protocol, "Operator only: compare the campaign's protocol files with the current "
                                      "templates, and adopt revised protocol text while the research is paused.")
    p.add_argument("--diff", action="store_true", help="show the differences")
    p.add_argument("--adopt", action="store_true", help="re-render the files that differ (the campaign must be paused)")
    p.add_argument("--adopt-progress", type=Path, metavar="PROBLEM.md",
                   help="adopt only the approved Recording progress subsection of a paused manual pack")
    p = add("review", cmd_review, "Show the problem pack the setup child drafted, with its notes and preview.")
    p.add_argument("--json", action="store_true")
    p = add("sync-protocol", cmd_sync_protocol,
            "Operator only: synchronize installed protocol templates and role contracts.")
    p.add_argument("--renew-queued", action="store_true",
                   help="while paused, withdraw never-started frontier assignments and replace them on unpause")
    add("approve", cmd_approve, "Operator only: approve the drafted problem pack and render the protocol.")
    p = add("revise", cmd_revise, "Operator only: ask a fresh setup child for a new draft.")
    p.add_argument("--feedback", required=True, help="what must change (text, or a file containing it)")

    add("init", cmd_init, "Initialize the research (Section 9, startup step 5) without starting the root.")
    p = add("root", cmd_root, "Start the root coordinator as a Codex session.")
    p.add_argument("--headless", action="store_true", help="run codex exec under a supervisor until closure or pause")
    p.add_argument("--max-turns", type=int, help="headless: stop after this many root turns")
    p.add_argument("--prompt", help="interactive: the first message to the root")
    p.add_argument("--print-command", action="store_true", help="print the codex command instead of running it")
    p = add("status", cmd_status, "Show the campaign state.")
    p.add_argument("--json", action="store_true")
    p = add("jobs", cmd_jobs, "List pending jobs (or all with --all).")
    p.add_argument("--all", action="store_true")
    p = add("job", cmd_job, "Show one job record.")
    p.add_argument("job")
    add("tick", cmd_tick, "Dispatch queued jobs into free child slots.")
    p = add("daemon", cmd_daemon, "Keep dispatching queued jobs.")
    p.add_argument("--interval", type=float, default=30.0)
    p = add("process", cmd_process, "Process a returned result (the root normally does this).")
    p.add_argument("job")
    p = add("reassign", cmd_reassign, "Give a lost task to a fresh child.")
    p.add_argument("job")
    p.add_argument("--reason", required=True)
    p = add("retry", cmd_retry, "Retry a job blocked on model capacity, with the same model.")
    p.add_argument("job")
    p = add("stop", cmd_stop, "Operator only: stop a running child.")
    p.add_argument("job")
    add("pause", cmd_pause, "Operator only: pause the research (no new children).")
    add("unpause", cmd_unpause, "Operator only: continue the research.")
    add("resume", cmd_resume, "Section 9, step 4: process persisted results and reassign lost tasks.")
    add("checkpoint", cmd_checkpoint, "Regenerate TREE.md and the registry and run verify_tree.py.")
    add("audit", cmd_audit, "Ledger, journal-chain, and verify_tree audit.")
    p = add("journal", cmd_journal, "Show the end of the journal.")
    p.add_argument("--tail", type=int, default=30)
    p = add("report", cmd_report, "Write a human-readable campaign report (never evidence).")
    p.add_argument("--out", help="write to this file instead of stdout")
    p = add("search", cmd_search, "BM25 search over the workspace (nodes, artifacts, reports, references).")
    p.add_argument("query")
    p.add_argument("--scope", action="append", help="nodes|artifacts|reports|references|registry")
    p.add_argument("--limit", type=int, default=10)
    p = add("dashboard", cmd_dashboard, "Serve the read-only web dashboard.")
    p.add_argument("--host", default="127.0.0.1")
    p.add_argument("--port", type=int, default=8765)
    p = add("mcp", cmd_mcp, "Serve the MCP gateway on stdio (observer role by default).")
    p.add_argument("--role", default="observer")
    p = add("doctor", cmd_doctor, "Check Codex, the sandbox, the gateway, and (optionally) a campaign.", campaign=False)
    p.add_argument("campaign", nargs="?")
    p = add("rules", cmd_rules, "Rule-ledger coverage: every protocol constraint and its enforcement.", campaign=False)
    p.add_argument("--json", action="store_true")
    p.add_argument("--id", action="append", help="show these rules")
    p = add("render", cmd_render, "Render a pack's protocol files without creating a campaign.", campaign=False)
    p.add_argument("--pack", required=True)
    p.add_argument("--out", required=True)
    p.add_argument("--parity", action="store_true", help="render without the system additions (the prompt-only workflow)")
    _add_limit_arguments(p, default=True)
    return parser


def main(argv: Optional[List[str]] = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        return args.func(args)
    except TransitionError as exc:
        print("refused:\n" + "\n".join(f"- {e}" for e in exc.errors), file=sys.stderr)
        return 2
    except (EngineError, KeyError, FileNotFoundError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
