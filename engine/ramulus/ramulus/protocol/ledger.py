"""The rule ledger: every constraint the protocol text places on agents, and what enforces it."""

from __future__ import annotations

import json
import re
from collections import Counter
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Tuple

RULES_PATH = Path(__file__).resolve().parent / "rules.json"
_SLOT_RE = re.compile(r"\{\{slot:([a-z_]+)\}\}")

MECHANISMS: Dict[str, str] = {
    "prompt": "Delivered verbatim: the protocol files are rendered unchanged (golden parity), and each "
              "child's home AGENTS.md carries, verbatim, every passage of RESEARCH_PROMPT.md (for selectors, "
              "also route_selection/README.md) applicable to its role and assignment mode or all children; a rule of "
              "the campaign AGENTS.md reaches children through the passage it restates (ramulus.protocol.excerpt).",
    "verify_tree": "The campaign's own exploration_tree/verify_tree.py, run inside every engine transition "
                   "(the transition rolls back on any error) and by checkpoint; a child's submission is accepted "
                   "only if processing it would pass (ramulus.engine.rehearsal).",
    "gateway.roles": "Role-gated MCP tools: each role receives only its own tools; children are bound to one "
                     "job by the server environment and a job token (ramulus.gateway).",
    "codex.sandbox": "Children run in workspace-write sandboxes whose writable roots are their own output "
                     "paths; the root's shell is read-only (ramulus.execution.codex).",
    "ledger.audit": "Content ledger: protected files changed outside an engine transition are restored and "
                    "the violation journaled against running jobs (ramulus.core.ledger).",
    "runner.no_agents": "Native multi-agent features disabled; spawn events in a child's event stream or a "
                        "codex process below it stop the child and record a violation; every card carries the "
                        "prohibition (ramulus.execution.runner, watchdog).",
    "engine.scheduler": "At most the configured number of running children (limits.max_children); queued work "
                        "waits for a free slot; every task is a new job with a fresh identity (Engine.tick, "
                        "Engine._new_job).",
    "ids.fresh_identity": "Child identities are issued once and never reused (ramulus.core.ids).",
    "homes.card": "Assignment cards built from engine state: node, direction, sources, one output path, "
                  "required reading, and the no-agents prohibition; the home AGENTS.md carries the required "
                  "sections whole, less what is addressed to the root alone, and the role contract names the "
                  "submit tool (ramulus.execution.homes).",
    "runner.capacity": "Capacity errors: wait and resume the same session with the same model; persistently "
                       "blocked jobs stay pending and are reported to the user, never recorded as facts.",
    "engine.selection": "Selector launching and application: one target per selector, N0000 sequencing, the "
                        "route positions and modes from applied reports (ramulus.core.selection), the "
                        "open-node cap (limits.max_open_nodes) and floor (limits.min_open_nodes), held reports "
                        "(Engine.launch_selector, _process_selector, _maybe_requeue_root_selection).",
    "engine.transitions": "Event ordering: each event is one locked transition that records, applies, and "
                          "checkpoints in the protocol's order (Engine._transition).",
    "registry.render": "RESEARCH_REGISTRY.md is generated from engine state in the Section 3 format.",
    "ledger.freeze": "Submitted evidence, reports, and completed nodes are frozen; the journal is an "
                     "append-only hash chain; reports and revisions are never overwritten.",
    "contract.validate": "Selector contracts are validated against the current tree before submission and "
                         "again at application, including the derived mode and conditional fields (ramulus.engine.contract).",
    "contract.termination": "The nodes a TERMINATE closes are computed from the tree and must match the "
                            "report; closed routes accept no descendants.",
    "cards.render": "Node cards are rendered by the engine in the Section 6 format from contracts and state.",
    "engine.lifecycle": "Construction, independent check, repair, and salvage follow Section 7 mechanically "
                        "(Engine.submit_*, _process_construction, _process_check).",
    "engine.campaign": "Startup, resume, and closure follow Sections 9 and 10 (Engine.initialize, resume, "
                       "close_campaign).",
    "engine.citations": "External citations: fetch_source downloads a paper into artifacts/NXXXX/sources/ and "
                        "freezes it with its URL and digest; submit_construction accepts only citations of copies "
                        "the engine downloaded for the node, each with a Markdown transcription and full reference; "
                        "submit_check needs a verdict on every cited source, and CREDIBLE needs all VERIFIED "
                        "(Engine.fetch_source, submit_construction, submit_check).",
}
TIERS = ("code", "permission", "prompt")


def load_rules(path: Path = RULES_PATH) -> List[Dict[str, Any]]:
    return json.loads(Path(path).read_text(encoding="utf-8"))["rules"]


def coverage(rules: Iterable[Dict[str, Any]]) -> Dict[str, Any]:
    rules = list(rules)
    by_mechanism: Counter = Counter()
    for rule in rules:
        by_mechanism.update(rule["enforcement"])
    return {
        "rules": len(rules),
        "by_tier": dict(Counter(r["tier"] for r in rules)),
        "by_scope": dict(Counter(r["scope"] for r in rules)),
        "by_source": dict(Counter(r["source"] for r in rules)),
        "by_mechanism": dict(sorted(by_mechanism.items())),
        "unenforced_code_or_permission": [r["id"] for r in rules if r["tier"] != "prompt"
                                          and set(r["enforcement"]) <= {"prompt"}],
    }


def template_form(template: str, values: Mapping[str, str], quote: str) -> Tuple[str, List[str]]:
    pieces: List[Tuple[int, int, str, str]] = []
    rendered: List[str] = []
    offset = 0
    position = 0
    for match in _SLOT_RE.finditer(template):
        literal = template[position:match.start()]
        if literal:
            pieces.append((offset, offset + len(literal), "text", literal))
            rendered.append(literal)
            offset += len(literal)
        value = values[match.group(1)]
        pieces.append((offset, offset + len(value), "slot", match.group(0)))
        rendered.append(value)
        offset += len(value)
        position = match.end()
    tail = template[position:]
    if tail:
        pieces.append((offset, offset + len(tail), "text", tail))
        rendered.append(tail)
    text = "".join(rendered)
    start = text.find(quote)
    if start < 0:
        raise ValueError(f"quote not found in rendered template: {quote[:60]!r}")
    end = start + len(quote)
    out: List[str] = []
    slots: List[str] = []
    for a, b, kind, raw in pieces:
        if a == b:
            inside = start < a < end
        else:
            inside = a < end and b > start
        if not inside:
            continue
        if kind == "text":
            out.append(raw[max(start, a) - a:min(end, b) - a])
        else:
            out.append(raw)
            slots.append(_SLOT_RE.fullmatch(raw).group(1))
    return "".join(out), slots
