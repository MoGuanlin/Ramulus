"""Build node cards from selector routes, the problem pack, and engine state."""

from __future__ import annotations

from typing import Any, Dict, List, Optional

from ..core.nodes import Node
from ..core.util import utc_now
from ..protocol.pack import Pack


def _bullets(items: List[str], empty: str = "None.") -> str:
    items = [str(item).strip() for item in items if str(item).strip()]
    return "\n".join(f"- {item}" for item in items) if items else empty


def root_card(pack: Pack, baseline_files: Dict[str, List[str]], bounds: List[Dict[str, Any]]) -> Node:
    evidence: List[str] = [pack.references_index]
    for item in pack.baseline:
        evidence.extend(baseline_files[item["key"]])
    baseline_lines = []
    for item in pack.baseline:
        files = ", ".join(f"`{f}`" for f in baseline_files[item["key"]])
        baseline_lines.append(f"`{item['dir']}/` ({files}): {item['summary']}")
    bound_lines = [f"{b['name']} = {b['value']}: {b['statement']}; evidence `{b['evidence_path']}`." for b in bounds]
    closure_lines = [s["summary"] for s in pack.closure_statements]
    meta = {
        "node_id": "N0000",
        "parent_id": None,
        "cross_dependencies": [],
        "status": "COMPLETED",
        "decision": "EXPAND",
        "backtrack_to": None,
        "termination_kind": None,
        "route_key": "problem_contract",
        "claim_key": "problem_contract",
        "research_direction": pack.root_direction,
        "owner": "root",
        "created_at_utc": utc_now(),
        "completed_at_utc": utc_now(),
        "mathematical_verdict": "PROVED",
        "credibility": "CREDIBLE",
        "evidence_paths": evidence,
        "independent_check_paths": [],
        "check_owner": None,
        "selector_report_path": None,
        "control_selector_report_path": None,
        "root_contract_exception": True,
    }
    sections = {
        "Inherited facts": "Literature baseline (`RESEARCH_PROMPT.md`, Section 2):\n" + _bullets(baseline_lines),
        "Precise bounded claim": f"Problem contract for {pack.title}: the definitions, objective, and closure criterion are `RESEARCH_PROMPT.md`, Section 1.",
        "Structural distinction from siblings": "Administrative root; it records the problem, its definitions, and the literature baseline, not the internal state of any route.",
        "Required sources and evidence paths": _bullets([f"`{p}`" for p in evidence]),
        "Acceptance criterion": ("Campaign closure on exactly one of:\n" if len(closure_lines) > 1
                                 else "Campaign closure on:\n") + _bullets(closure_lines)
        + f"\n\nThe closure node carries `claim_key: {pack.closure_claim_key}`.",
        "Rejection criterion": "Not applicable: the administrative root is the sole baseline exception (`RESEARCH_PROMPT.md`, Section 7).",
        "Global integration interface": "Accepted bounds and the exact closure node are recorded in `RESEARCH_REGISTRY.md`; routes attach below this node only through route-selector reports.",
        "Independent check targets": "None: the literature baseline is user-designated `CREDIBLE` and needs no audit report.",
        "Evidence bundle": _bullets([f"`{p}`" for p in evidence]),
        "Result and obligation checklist": "Starting bounds:\n" + _bullets(bound_lines, "None (the problem defines no numeric bound).")
        + ("\n\nKnown implications:\n" + _bullets(pack.known_implications) if pack.known_implications else ""),
        "Retained and discarded assumptions": f"Material under `{pack.context_dir}/` is background only, never baseline.",
        "Control decision and justification": "EXPAND: initialization decision for the administrative root (`RESEARCH_PROMPT.md`, Section 9); the first route comes from a fresh route selector targeting `N0000`.",
        "Untried alternatives or child claims": "Root-level routes are proposed only by route-selector reports targeting `N0000`.",
    }
    return Node(meta=meta, claim=f"Administrative problem-contract root for {pack.title}.", sections=sections)


def route_card(*, node_id: str, route: Dict[str, Any], report_path: str, parent: str,
               decision: str, owner: str, assigned_output: str) -> Node:
    closure = route["closure_link"]
    inherited: List[str] = [f"Parent `{parent}` ({decision} recommended in `{report_path}`)."]
    for dep in route["cross_dependencies"]:
        inherited.append(f"Cross-dependency {dep['node_id']}: {dep['result']} — `{dep['evidence_path']}`.")
    for item in closure["established_implications"]:
        inherited.append(f"{item['statement']} — `{item['evidence_path']}`.")
    sources = [str(s) for s in route["required_sources"]] + [f"Selector report: `{report_path}`.",
                                                            "`RESEARCH_PROMPT.md`, Sections 1, 2, and 7."]
    obligations = [str(o) for o in route["remaining_proof_obligations"]]
    obligations.append(f"Main known gap: {route['main_known_gap']}")
    obligations += [f"Unproved (closure link): {o}" for o in closure["unproved_obligations"]]
    interface = (
        f"{route['provisional_possible_interface']}\n\n"
        f"Closure link — target gap: {closure['target_gap']} Next result: {closure['next_result']} "
        f"Use in closure: {closure['use_in_closure']}"
    )
    meta = {
        "node_id": node_id,
        "parent_id": parent,
        "cross_dependencies": [
            {"node_id": d["node_id"], "result": d["result"], "evidence_path": d["evidence_path"]}
            for d in route["cross_dependencies"]
        ],
        "status": "OPEN",
        "decision": None,
        "backtrack_to": None,
        "termination_kind": None,
        "route_key": route["route_key"],
        "claim_key": route["claim_key"],
        "research_direction": route["research_direction"],
        "owner": owner,
        "created_at_utc": utc_now(),
        "completed_at_utc": None,
        "mathematical_verdict": "UNRESOLVED",
        "credibility": "NOT_CREDIBLE",
        "evidence_paths": [],
        "independent_check_paths": [],
        "check_owner": None,
        "selector_report_path": report_path,
        "control_selector_report_path": None,
    }
    sections = {
        "Inherited facts": _bullets(inherited),
        "Precise bounded claim": route["precise_bounded_claim"],
        "Structural distinction from siblings": route["structural_distinction"],
        "Required sources and evidence paths": _bullets(sources),
        "Acceptance criterion": route["acceptance_criterion"],
        "Rejection criterion": route["rejection_criterion"],
        "Global integration interface": interface,
        "Independent check targets": _bullets([str(t) for t in route["independent_check_targets"]]),
        "Evidence bundle": f"Construction assigned to `{owner}`. Assigned output: `{assigned_output}`.",
        "Result and obligation checklist": _bullets(obligations),
        "Retained and discarded assumptions": route["retained_assumptions"],
        "Control decision and justification": "Open; no control decision yet.",
        "Untried alternatives or child claims": "None recorded.",
    }
    return Node(meta=meta, claim=route["falsifiable_next_question"], sections=sections)


def evidence_section(revisions: List[Dict[str, Any]], pending: Optional[str]) -> str:
    lines = []
    for rev in revisions:
        if not rev.get("path"):
            continue
        status = rev.get("recommendation") or "awaiting independent check"
        check = f"; check `{rev['check_path']}`" if rev.get("check_path") else ""
        extra = [p for p in rev.get("evidence_paths", []) if p != rev["path"]]
        extra_text = f"; supporting {', '.join(f'`{p}`' for p in extra)}" if extra else ""
        lines.append(f"R{rev['revision']} ({rev['kind']}, `{rev['identity']}`): `{rev['path']}`{extra_text} — {status}{check}.")
    if pending:
        lines.append(pending)
    return _bullets(lines)


def checklist_section(base_obligations: str, latest: Optional[Dict[str, Any]]) -> str:
    if not latest:
        return base_obligations
    parts = [f"Proposed verdict of the current revision: {latest.get('proposed_verdict', 'UNRESOLVED')}."]
    if latest.get("summary"):
        parts.append(latest["summary"])
    check = latest.get("check") or {}
    if latest.get("external_sources"):
        verdicts = {c["source_id"]: c["verdict"] for c in check.get("source_checks") or []}
        parts.append("External results cited directly (`RESEARCH_PROMPT.md`, Section 2; list: "
                     f"`{latest.get('citations_path')}`):\n" + _bullets([
                         f"{s['id']}: {s['reference']['authors']}, *{s['reference']['title']}*, "
                         f"{s['reference']['venue']} ({s['reference']['year']}): " + "; ".join(s["cited_results"])
                         + f" (`{s['transcription_path']}`; "
                         + (f"source check: {verdicts[s['id']]})" if s["id"] in verdicts else "source check pending)")
                         for s in latest["external_sources"]]))
    if check.get("accepted_conclusions"):
        parts.append("Accepted conclusions (independent check):\n" + _bullets(check["accepted_conclusions"]))
    if check.get("remaining_obligations"):
        parts.append("Remaining obligations (independent check):\n" + _bullets(check["remaining_obligations"]))
    if check.get("objections"):
        parts.append("Open objections (independent check):\n" + _bullets(check["objections"]))
    return "\n\n".join(parts)


def decision_section(decision: str, report_path: str, rationale: str, extra: str = "") -> str:
    text = f"{decision} as recommended in `{report_path}`. {rationale.strip()}"
    return text + (f"\n\n{extra}" if extra else "")
