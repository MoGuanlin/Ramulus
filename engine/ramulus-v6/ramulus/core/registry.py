"""Render ``RESEARCH_REGISTRY.md`` with the parts named in Section 3 of the protocol."""

from __future__ import annotations

from typing import Any, Dict, List, Optional


def render_registry(
    *,
    completed: bool,
    closure_node: Optional[str],
    closure_statement: Optional[str],
    bounds: List[Dict[str, Any]],
    importable: List[Dict[str, Any]],
    frontier: List[Dict[str, Any]],
    pending: List[Dict[str, Any]],
    next_action: str,
) -> str:
    lines: List[str] = []
    lines.append(f"Campaign: **{'COMPLETED' if completed else 'ACTIVE'}**")
    lines.append(f"Exact closure node: {closure_node + '.' if closure_node else 'none.'}")
    if closure_node and closure_statement:
        lines.append(f"Closure statement proved: {closure_statement}")
    lines.append("")
    lines.append("## Accepted bounds")
    lines.append("")
    for bound in bounds:
        source = f" ({bound['node_id']})" if bound.get("node_id") else ""
        lines.append(
            f"- {bound['name']} = {bound['value']}: {bound['statement']}{source}. "
            f"Evidence: `{bound['evidence_path']}`."
        )
    if not bounds:
        lines.append("- none.")
    lines.append("")
    lines.append("## Importable results")
    lines.append("")
    for item in importable:
        lines.append(f"- {item['node_id']}: {item['result']} Evidence: `{item['evidence_path']}`.")
    if not importable:
        lines.append("- none.")
    lines.append("")
    lines.append("## Open frontier")
    lines.append("")
    for item in frontier:
        lines.append(f"- {item['node_id']} ({item['state']}): next {item['next']}.")
    if not frontier:
        lines.append("- none.")
    lines.append("")
    lines.append("## Pending queue")
    lines.append("")
    for item in pending:
        lines.append(
            f"- {item['job_id']} `{item['identity']}` — {item['task']} — {item['state']}; "
            f"output `{item['output']}`."
        )
    if not pending:
        lines.append("- none.")
    lines.append("")
    lines.append("## Next control action")
    lines.append("")
    lines.append(next_action.strip() or "None.")
    return "\n".join(lines) + "\n"
