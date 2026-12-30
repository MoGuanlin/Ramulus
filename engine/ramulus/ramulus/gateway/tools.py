"""The gateway tools, which call the transitions of the engine."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional

from ..core.search import SCOPES, SearchIndex
from ..core.workspace import WorkspaceError, is_under
from ..engine.citations import SOURCE_VERDICTS, VENUE_KINDS
from ..engine.engine import Engine
from ..engine.errors import EngineError, TransitionError
from .mcp import ToolFailure

MAX_AWAIT_SECONDS = 3600
MAX_BODY_BYTES = 2_000_000


@dataclass
class Tool:
    name: str
    description: str
    schema: Dict[str, Any]
    handler: Callable[[Dict[str, Any]], Any]
    read_only: bool = False
    open_world: bool = False

    def describe(self) -> Dict[str, Any]:
        return {"name": self.name, "description": self.description, "inputSchema": self.schema,
                "annotations": {"readOnlyHint": self.read_only, "destructiveHint": False,
                                "idempotentHint": self.read_only, "openWorldHint": self.open_world}}


def _schema(properties: Optional[Dict[str, Any]] = None, required: Optional[List[str]] = None) -> Dict[str, Any]:
    return {"type": "object", "properties": properties or {}, "required": required or [],
            "additionalProperties": False}


S = {"type": "string"}
STRINGS = {"type": "array", "items": {"type": "string"}}


@dataclass
class Context:
    engine: Engine
    role: str
    job_id: Optional[str] = None
    token: Optional[str] = None

    @property
    def actor(self) -> str:
        if self.role == "root":
            return "root"
        return self.engine.job(self.job_id).identity if self.job_id else self.role


def _guard(fn: Callable[[Dict[str, Any]], Any]) -> Callable[[Dict[str, Any]], Any]:
    def wrapped(args: Dict[str, Any]) -> Any:
        try:
            return fn(args)
        except TransitionError as exc:
            raise ToolFailure(exc.errors) from exc
        except (EngineError, WorkspaceError, KeyError, ValueError, FileNotFoundError) as exc:
            raise ToolFailure(str(exc)) from exc
    return wrapped


def _read_body(ctx: Context, args: Dict[str, Any], allowed_dirs: List[str]) -> str:
    body, path = args.get("body"), args.get("body_path")
    if (body is None) == (path is None):
        raise ToolFailure("give exactly one of body or body_path")
    if body is not None:
        if not isinstance(body, str):
            raise ToolFailure("body must be a string")
        return body
    engine = ctx.engine
    home = engine.ws.job_home(ctx.job_id).resolve()
    raw = Path(str(path))
    candidates = [raw] if raw.is_absolute() else [home / raw, engine.ws.root / raw]
    for candidate in candidates:
        resolved = candidate.resolve()
        inside_home = resolved.is_relative_to(home)
        inside_allowed = resolved.is_relative_to(engine.ws.root) and any(
            is_under(engine.ws.rel(resolved), d) for d in allowed_dirs)
        if not (inside_home or inside_allowed):
            continue
        if resolved.name == "REPORT.md":
            raise ToolFailure("the body file must not be REPORT.md; the engine writes REPORT.md")
        if resolved.is_file():
            if resolved.stat().st_size > MAX_BODY_BYTES:
                raise ToolFailure(f"body file exceeds {MAX_BODY_BYTES} bytes")
            return resolved.read_text(encoding="utf-8", errors="replace")
    where = ", ".join(["your job home"] + [f"{d}/" for d in allowed_dirs])
    raise ToolFailure(f"body_path {path} is not an existing file in {where}")


def read_tools(ctx: Context) -> List[Tool]:
    engine = ctx.engine

    def campaign_status(args):
        return engine.status()

    def read_node(args):
        node_id = args["node_id"]
        path = engine.ws.node_path(node_id)
        if not path.is_file():
            raise ToolFailure(f"no node {node_id}")
        state = engine.node_state().get(node_id, {})
        return {"path": engine.ws.rel(path), "text": path.read_text(encoding="utf-8"),
                "engine_state": {k: state.get(k) for k in ("phase", "failed_repair_rounds", "closed_by")},
                "revisions": [{k: r.get(k) for k in ("revision", "kind", "identity", "path", "check_path",
                                                     "recommendation", "proposed_verdict")}
                              for r in state.get("revisions", [])]}

    def next_actions(args):
        return {"next_actions": engine.next_actions()}

    def audit(args):
        return engine.audit()

    index = SearchIndex(engine.ws)

    def search_workspace(args):
        limit = int(args.get("limit", 10))
        return {"results": index.search(args["query"], scopes=args.get("scopes"), limit=limit),
                "note": "Search results are discovery pointers; cite the files themselves."}

    return [
        Tool("campaign_status", "Campaign state: bounds, nodes, open frontier, pending jobs, next actions.",
             _schema(), _guard(campaign_status), True),
        Tool("read_node", "Read one node card with the engine's revision history for it.",
             _schema({"node_id": S}, ["node_id"]), _guard(read_node), True),
        Tool("next_actions", "The control actions the recorded state currently calls for.",
             _schema(), _guard(next_actions), True),
        Tool("audit", "Integrity audit: ledger violations, journal hash chain, verify_tree errors.",
             _schema(), _guard(audit), True),
        Tool("search_workspace", "BM25 search over node cards, artifacts, selector reports, references, and the "
             "registry; returns paths, line ranges, and excerpts.",
             _schema({"query": S, "scopes": {"type": "array", "items": {"type": "string", "enum": sorted(SCOPES)}},
                      "limit": {"type": "integer", "minimum": 1, "maximum": 50}}, ["query"]),
             _guard(search_workspace), True),
    ]


def root_tools(ctx: Context) -> List[Tool]:
    engine = ctx.engine

    def initialize_campaign(args):
        return engine.initialize()

    def resume(args):
        return engine.resume(actor="root")

    def await_events(args):
        timeout = float(args.get("timeout_seconds", 600))
        timeout = max(0.0, min(timeout, MAX_AWAIT_SECONDS))
        return engine.wait_for_events(args.get("cursor"), timeout)

    def process_job(args):
        return engine.process_job(args["job_id"], actor="root")

    def launch_selector(args):
        job = engine.launch_selector(args["target"], args["reason"], actor="root")
        launched = engine.tick(actor="root")
        return {"job_id": job.job_id, "selector_id": job.selector_id, "identity": job.identity,
                "report_path": job.deliverable, "launched_now": job.job_id in launched,
                "note": None if job.job_id in launched else "queued until a child slot is free"}

    def reassign_job(args):
        job = engine.reassign_job(args["job_id"], args["reason"], actor="root")
        engine.tick(actor="root")
        return {"job_id": job.job_id, "identity": job.identity, "supersedes": job.supersedes}

    def record_bound(args):
        return engine.record_bound(args["name"], args["value"], args["node_id"], args["evidence_path"],
                                   args["statement"], actor="root")

    def set_next_action(args):
        return {"next_action": engine.set_next_action(args["text"], actor="root")}

    def close_campaign(args):
        return engine.close_campaign(args["node_id"], args["closure_statement"], actor="root")

    def checkpoint(args):
        return engine.checkpoint(actor="root")

    return [
        Tool("initialize_campaign", "Section 9, startup step 5: create N0000, TREE.md, and the registry, "
             "then queue the first route selector targeting N0000.", _schema(), _guard(initialize_campaign)),
        Tool("resume", "Section 9, step 4: process persisted results and give lost tasks to fresh children.",
             _schema(), _guard(resume)),
        Tool("await_events", "Wait until a child returns or a job changes state (dispatching queued jobs into "
             "free slots meanwhile). Pass the previous cursor to receive only newer events.",
             _schema({"cursor": {"type": "integer"}, "timeout_seconds": {"type": "number"}}), _guard(await_events)),
        Tool("process_job", "Record a returned child result and apply exactly its mandated consequences.",
             _schema({"job_id": S}, ["job_id"]), _guard(process_job)),
        Tool("launch_selector", "Queue a fresh route selector for one target node (an open CREDIBLE node, or "
             "N0000 for a new root-level route when a frontier slot is free).",
             _schema({"target": S, "reason": S}, ["target", "reason"]), _guard(launch_selector)),
        Tool("reassign_job", "Give the task of a child that ended without a persisted result to a fresh child.",
             _schema({"job_id": S, "reason": S}, ["job_id", "reason"]), _guard(reassign_job)),
        Tool("record_bound", "Record a newly proved bound from a CREDIBLE node's registered evidence.",
             _schema({"name": S, "value": S, "node_id": S, "evidence_path": S, "statement": S},
                     ["name", "value", "node_id", "evidence_path", "statement"]), _guard(record_bound)),
        Tool("set_next_action", "Set the registry's next control action (at most two sentences).",
             _schema({"text": S}, ["text"]), _guard(set_next_action)),
        Tool("close_campaign", "Section 10: close the campaign on a COMPLETED + PROVED + CREDIBLE node carrying "
             "the closure claim_key; closure_statement is the id of the closure statement it proves.",
             _schema({"node_id": S, "closure_statement": S}, ["node_id", "closure_statement"]), _guard(close_campaign)),
        Tool("checkpoint", "Regenerate TREE.md and the registry and run verify_tree.py.", _schema(), _guard(checkpoint)),
    ]


def assignment_tools(ctx: Context) -> List[Tool]:
    engine = ctx.engine

    def my_assignment(args):
        job = engine.job(ctx.job_id)
        card = engine.ws.job_home(job.job_id) / "CARD.md"
        public = {k: v for k, v in job.to_dict().items()
                  if k in ("job_id", "kind", "identity", "target", "state", "selector_id", "revision",
                           "deliverable", "writable", "reason", "submitted_at")}
        return {"job": public, "submission": job.submission,
                "card": card.read_text(encoding="utf-8") if card.is_file() else None}

    return [Tool("my_assignment", "Your assignment card and job state.", _schema(), _guard(my_assignment), True)]


def selector_tools(ctx: Context) -> List[Tool]:
    engine = ctx.engine

    def sel_dir() -> str:
        return engine.ws.rel(engine.ws.selector_dir(engine.job(ctx.job_id).selector_id))

    def check(args):
        if not isinstance(args["contract"], dict):
            raise ToolFailure("contract must be a JSON object")
        body = _read_body(ctx, args, [sel_dir()]) if args.keys() & {"body", "body_path"} else None
        return engine.check_selector_report(ctx.job_id, ctx.token, args["contract"], body)

    def submit(args):
        if not isinstance(args["contract"], dict):
            raise ToolFailure("contract must be a JSON object")
        body = _read_body(ctx, args, [sel_dir()])
        return engine.submit_selector_report(ctx.job_id, ctx.token, args["contract"], body)

    contract = {"type": "object", "description": "The JSON contract of route_selection/README.md."}
    return [
        Tool("check_selector_report", "Check your report without submitting: everything submit_selector_report "
             "checks, for the contract and, if you give it (`body` or `body_path`), the report body. The engine "
             "applies the report as processing will, runs verify_tree.py on the result, and keeps nothing; each "
             "error says where in the report it lies.",
             _schema({"contract": contract, "body": S, "body_path": S}, ["contract"]), _guard(check), True),
        Tool("submit_selector_report", "Submit your one report: the JSON contract and the report body (inline "
             "`body`, or `body_path` to a file in your job home or your route_selection/SXXXX/ directory). "
             "The engine validates it, writes REPORT.md, and accepts it only if processing it would pass "
             "verify_tree.py; otherwise nothing is kept, and each error says where in the report it lies.",
             _schema({"contract": contract, "body": S, "body_path": S}, ["contract"]), _guard(submit)),
    ]


def constructor_tools(ctx: Context) -> List[Tool]:
    engine = ctx.engine

    def fetch(args):
        return engine.fetch_source(ctx.job_id, ctx.token, url=args["url"], name=args.get("name"))

    def submit(args):
        return engine.submit_construction(
            ctx.job_id, ctx.token, evidence_paths=list(args.get("evidence_paths") or []),
            proposed_verdict=args["proposed_verdict"], summary=args["summary"],
            revision_kind=args.get("revision_kind"), objections_addressed=args.get("objections_addressed"),
            external_sources=args.get("external_sources"))

    objection = {"type": "object", "properties": {"check_report": S, "objection": S, "change": S},
                 "required": ["check_report", "objection", "change"]}
    reference = {"type": "object", "properties": {"authors": S, "title": S, "venue": S, "year": S, "locator": S},
                 "required": ["authors", "title", "venue", "year", "locator"],
                 "description": "The paper's full reference; locator is its DOI or a stable URL."}
    source = {"type": "object",
              "properties": {"copy_path": S, "transcription_path": S, "reference": reference,
                             "venue_kind": {"type": "string", "enum": list(VENUE_KINDS)},
                             "cited_results": STRINGS},
              "required": ["copy_path", "transcription_path", "reference", "venue_kind", "cited_results"]}
    return [
        Tool("fetch_source", "Download a credible external paper you will cite (RESEARCH_PROMPT.md, Section 2) "
             "from the publisher, the authors, or an open archive such as arXiv. The engine saves it under "
             "artifacts/NXXXX/sources/, records its URL and SHA-256 digest, and freezes it; returns the saved "
             "path to use as copy_path in external_sources.",
             _schema({"url": S, "name": {"type": "string", "description": "optional short file name"}}, ["url"]),
             _guard(fetch), open_world=True),
        Tool("submit_construction", "Submit your revision (already written to your output path) with supporting "
             "evidence paths under artifacts/NXXXX/ (outside check/), the proposed verdict for this node's claim, "
             "a short summary, the revision kind, for a repair or salvage which objection each change answers, and "
             "the external papers it cites directly (each downloaded with fetch_source, with a Markdown "
             "transcription of the cited statements and the full reference). The engine accepts it only if "
             "processing it would pass verify_tree.py; otherwise nothing is kept or frozen, and each error says "
             "where it lies.",
             _schema({"evidence_paths": STRINGS,
                      "proposed_verdict": {"type": "string", "enum": ["PROVED", "REFUTED", "UNRESOLVED"]},
                      "summary": S,
                      "revision_kind": {"type": "string", "enum": ["construction", "repair", "salvage"]},
                      "objections_addressed": {"type": "array", "items": objection},
                      "external_sources": {"type": "array", "items": source}},
                     ["proposed_verdict", "summary"]), _guard(submit)),
    ]


def checker_tools(ctx: Context) -> List[Tool]:
    engine = ctx.engine

    def submit(args):
        body = _read_body(ctx, args, [])
        return engine.submit_check(
            ctx.job_id, ctx.token, recommendation=args["recommendation"], body=body,
            accepted_conclusions=list(args.get("accepted_conclusions") or []), scope=args["scope"],
            contribution=args["contribution"], remaining_obligations=list(args.get("remaining_obligations") or []),
            objections=args.get("objections"), established_bounds=args.get("established_bounds"),
            claim_change_required=bool(args.get("claim_change_required", False)),
            source_checks=args.get("source_checks"))

    bound = {"type": "object", "properties": {"name": S, "value": S, "statement": S},
             "required": ["name", "value", "statement"]}
    source_check = {"type": "object",
                    "properties": {"source_id": S, "verdict": {"type": "string", "enum": list(SOURCE_VERDICTS)},
                                   "note": S},
                    "required": ["source_id", "verdict", "note"]}
    return [Tool(
        "submit_check", "Submit your independent check: the report body (inline `body` or `body_path` in your "
        "job home) and exactly one recommendation, CREDIBLE or NOT_CREDIBLE, with the accepted conclusions, "
        "scope, contribution, remaining obligations, and objections, and a verdict on every external source "
        "the revision cites directly (source_checks; CREDIBLE requires all VERIFIED). The engine accepts it only "
        "if processing it would pass verify_tree.py; otherwise nothing is kept, and each error says where it lies.",
        _schema({"body": S, "body_path": S,
                 "recommendation": {"type": "string", "enum": ["CREDIBLE", "NOT_CREDIBLE"]},
                 "accepted_conclusions": STRINGS, "scope": S, "contribution": S,
                 "remaining_obligations": STRINGS, "objections": STRINGS,
                 "established_bounds": {"type": "array", "items": bound},
                 "claim_change_required": {"type": "boolean"},
                 "source_checks": {"type": "array", "items": source_check}},
                ["recommendation", "scope", "contribution", "accepted_conclusions", "remaining_obligations"]),
        _guard(submit))]


def setup_tools(ctx: Context) -> List[Tool]:
    engine = ctx.engine

    def check(args):
        return engine.check_setup_draft(ctx.job_id, ctx.token)

    def submit(args):
        return engine.submit_setup(ctx.job_id, ctx.token, summary=args["summary"])

    return [
        Tool("check_problem_pack", "Validate the draft in .ramulus/setup/draft/ (pack.json, slots/) and the "
             "baseline transcriptions without submitting; lists every problem and shows the parsed pack.",
             _schema(), _guard(check), True),
        Tool("submit_problem_pack", "Submit the draft for the user's review, with a short summary of the closure "
             "statements chosen and the decisions recorded in NOTES.md. The engine copies the draft and renders a "
             "preview of the protocol.", _schema({"summary": S}, ["summary"]), _guard(submit)),
    ]
