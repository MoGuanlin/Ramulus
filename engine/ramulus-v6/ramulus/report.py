"""A human-readable campaign report (``ramulus report``): the user's view of the tree."""

from __future__ import annotations

from typing import List

from .core import journal
from .engine.engine import Engine


def campaign_report(engine: Engine) -> str:
    status = engine.status()
    nodes = engine.nodes()
    state = engine.node_state()
    c = status["campaign"]
    lines: List[str] = [f"# {c['title']}", ""]
    if c["closed"]:
        lines += [f"**Campaign COMPLETED.** Closure node {c['closure_node']}: {c['closure_statement']}", ""]
    else:
        lines += [f"Campaign {'PAUSED' if c['paused'] else 'ACTIVE'}; "
                  f"{len(status['open_frontier'])} open nodes, {len(status['active_children'])} children running.", ""]
    lines += ["## Accepted bounds", ""]
    for bound in status["bounds"].values():
        origin = f" (proved in {bound['node_id']})" if bound.get("node_id") else " (baseline)"
        lines.append(f"- {bound['name']} = {bound['value']}: {bound['statement']}{origin}; `{bound['evidence_path']}`")
    history = [e for e in journal.read(engine.ws.journal) if e.get("event") in ("bound_recorded", "check_recorded")
               and (e.get("event") == "bound_recorded" or (e.get("result") or {}).get("bounds"))]
    if history:
        lines += ["", "Bound updates:"]
        for event in history:
            if event["event"] == "bound_recorded":
                lines.append(f"- {event['at']}: {event['name']} = {event['value']} ({event['node_id']})")
            else:
                for item in event["result"]["bounds"]:
                    mark = "" if item.get("recorded") else f" (not recorded: {item.get('reason')})"
                    lines.append(f"- {event['at']}: {item['name']} = {item['value']} ({event['node_id']}){mark}")
    lines += ["", "## Results", "", "| Node | Parent | Route | Verdict | Credibility | Decision |", "|---|---|---|---|---|---|"]
    for node_id, node in sorted(nodes.items()):
        if node.is_root:
            continue
        decision = node.get("decision") or "open"
        if node.get("termination_kind"):
            decision += f" ({node.get('termination_kind')})"
        if node.get("backtrack_to"):
            decision += f" → {node.get('backtrack_to')}"
        closed = " · route closed" if state.get(node_id, {}).get("closed_by") else ""
        lines.append(f"| {node_id} | {node.get('parent_id')} | `{node.get('route_key')}` | "
                     f"{node.get('mathematical_verdict')} | {node.get('credibility')} | {decision}{closed} |")
    lines += ["", "## Credible results", ""]
    credible = [(n, node) for n, node in sorted(nodes.items()) if node.get("credibility") == "CREDIBLE" and not node.is_root]
    for node_id, node in credible:
        lines.append(f"- **{node_id}** ({node.get('mathematical_verdict')}): {node.claim} "
                     f"Evidence: {', '.join(f'`{p}`' for p in node.get('evidence_paths') or [])}; "
                     f"checks: {', '.join(f'`{p}`' for p in node.get('independent_check_paths') or [])}.")
    if not credible:
        lines.append("- none yet.")
    lines += ["", "## Open frontier and pending work", ""]
    for line in status["open_frontier"]:
        lines.append(f"- {line['node_id']}: {line['state']}; next {line['next']}")
    for line in status["pending_jobs"]:
        lines.append(f"- {line['job_id']} `{line['identity']}`: {line['task']} [{line['state']}]")
    if not (status["open_frontier"] or status["pending_jobs"]):
        lines.append("- none.")
    blockers = [a for a in status["next_actions"] if a["kind"] == "report_blocker"]
    if blockers:
        lines += ["", "## Needs your attention", ""] + [f"- {a['action']}" for a in blockers]
    return "\n".join(lines) + "\n"
