"""Validation of a route selector's machine-readable contract."""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any, Dict, Iterable, List, Optional, Set, Tuple

from ..core.nodes import Node, ancestors, descendants
from ..core.schema import DECISIONS, REVIEW_FIELDS, REVIEW_RESULTS, TERMINATION_KINDS, TRIAL_RESULTS
from ..core.selection import selection_for
from ..core.workspace import Workspace

TOP_FIELDS = ("selector_id", "scope_snapshot", "control_recommendations",
              "candidate_routes", "rejected_candidates", "limitations")
REC_FIELDS = ("node_id", "decision", "backtrack_to", "termination_kind", "rationale",
              "route_keys", "closed_ancestors", "dominating_node", "missing_link",
              "missing_link_evidence")
ROUTE_TEXT_FIELDS = ("route_key", "proposed_parent", "research_direction",
                     "falsifiable_next_question", "provisional_possible_interface",
                     "main_known_gap", "claim_key", "precise_bounded_claim",
                     "acceptance_criterion", "rejection_criterion",
                     "structural_distinction", "retained_assumptions")
ROUTE_LIST_FIELDS = ("remaining_proof_obligations", "required_sources",
                     "independent_check_targets", "cross_dependencies",
                     "prior_investigations_compared")
CLOSURE_TEXT_FIELDS = ("target_gap", "next_result", "use_in_closure", "mechanism",
                       "support", "outcome_effect")
CLOSURE_LIST_FIELDS = ("support_paths", "established_implications", "unproved_obligations")
WORKSPACE_PATH_RE = re.compile(r"^(artifacts|route_selection|references|exploration_tree)/\S+")
KEY_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.:+-]{0,119}$")


@dataclass
class TreeView:
    ws: Workspace
    nodes: Dict[str, Node]
    directions: List[str]
    closed: Set[str] = field(default_factory=set)
    reserved_keys: Set[Tuple[str, str]] = field(default_factory=set)

    @property
    def open_nodes(self) -> List[str]:
        return sorted(n for n, node in self.nodes.items() if node.is_open)

    def exists(self, rel: str) -> bool:
        try:
            return self.ws.abs(rel).is_file()
        except ValueError:
            return False

    def is_completed_credible(self, node_id: Optional[str]) -> bool:
        node = self.nodes.get(node_id or "")
        return bool(node) and node.get("status") == "COMPLETED" and node.get("credibility") == "CREDIBLE"


def termination_route(view: TreeView, target: str) -> List[str]:
    chain = [target]
    for ancestor in ancestors(view.nodes, target):
        if ancestor == "N0000":
            break
        outside = [d for d in descendants(view.nodes, ancestor)
                   if d not in chain and view.nodes[d].is_open]
        if outside:
            break
        chain.append(ancestor)
    return chain


def _text(value: Any) -> bool:
    return isinstance(value, str) and bool(value.strip())


def _check_paths(view: TreeView, values: Iterable[Any], label: str, errors: List[str]) -> None:
    for value in values:
        if not _text(value):
            errors.append(f"{label}: entries must be non-empty strings")
            continue
        match = WORKSPACE_PATH_RE.match(value.strip())
        if match and not view.exists(match.group(0)):
            errors.append(f"{label}: {match.group(0)} does not exist in the workspace")


def _check_selection_keys(value: Any, rec: Dict[str, Any], errors: List[str]) -> None:
    if isinstance(value, list):
        for item in value:
            _check_selection_keys(item, rec, errors)
    elif isinstance(value, dict):
        for name, item in value.items():
            if name in ("route_position", "selection_mode"):
                errors.append(f"{name} is supplied by the engine and must not appear in a report")
            elif name in REVIEW_FIELDS and value is not rec:
                errors.append(f"{name} belongs only in the single control recommendation")
            _check_selection_keys(item, rec, errors)


def _validate_selection(view: TreeView, target: str, rec: Dict[str, Any], errors: List[str]) -> None:
    try:
        mode = selection_for(view.ws, view.nodes, target).mode
    except (ValueError, OSError) as exc:
        errors.append(f"cannot determine selection mode for {target}: {exc}")
        return
    for name in REVIEW_FIELDS:
        if name not in rec:
            errors.append(f"{mode}: recommendation lacks field {name} (use null when inapplicable)")
    review, condition, result = (rec.get(k) for k in REVIEW_FIELDS)
    expand = rec["decision"] == "EXPAND"
    if mode == "REVIEW":
        if review not in REVIEW_RESULTS:
            errors.append("REVIEW requires review_result ADVANCED or STALLED")
        if expand and review == "STALLED":
            if not _text(condition):
                errors.append("STALLED + EXPAND requires a nonempty, checkable trial_condition")
        elif condition is not None:
            errors.append("trial_condition is allowed only for STALLED + EXPAND at REVIEW")
        if result is not None:
            errors.append("REVIEW requires trial_result to be null")
    elif mode == "FOLLOW_UP":
        if result not in TRIAL_RESULTS:
            errors.append("FOLLOW_UP requires trial_result MET, NOT_MET or UNRESOLVED")
        if expand and result != "MET":
            errors.append("FOLLOW_UP permits EXPAND only when trial_result is MET")
        _require_null(rec, ("review_result", "trial_condition"), errors)
    else:
        _require_null(rec, REVIEW_FIELDS, errors)


def validate_contract(view: TreeView, contract: Any, *, selector_id: str, target: str,
                      review_fields: bool = True) -> Tuple[List[str], List[str]]:
    errors: List[str] = []
    warnings: List[str] = []
    if not isinstance(contract, dict):
        return ["the contract must be a JSON object"], warnings
    for key in TOP_FIELDS:
        if key not in contract:
            errors.append(f"missing top-level field {key}")
    extra = sorted(set(contract) - set(TOP_FIELDS))
    if extra:
        warnings.append(f"unknown top-level fields are kept but ignored: {extra}")
    if errors:
        return errors, warnings
    if contract["selector_id"] != selector_id:
        errors.append(f"selector_id must be {selector_id} (your reserved directory)")
    for key in ("scope_snapshot", "limitations"):
        if not _text(contract[key]):
            errors.append(f"{key} must be a non-empty string")

    recs = contract["control_recommendations"]
    routes = contract["candidate_routes"]
    rejected = contract["rejected_candidates"]
    if not isinstance(recs, list) or len(recs) != 1:
        errors.append("control_recommendations must contain exactly one recommendation (for your target node); [] is invalid")
        return errors, warnings
    if not isinstance(routes, list):
        errors.append("candidate_routes must be a list")
        return errors, warnings
    if not isinstance(rejected, list):
        errors.append("rejected_candidates must be a list")
        rejected = []
    for item in rejected:
        if not isinstance(item, dict) or not _text(item.get("candidate")) or not _text(item.get("reason")):
            errors.append("each rejected candidate needs a non-empty candidate and a one-line reason")

    rec = recs[0]
    if not isinstance(rec, dict):
        return errors + ["the recommendation must be an object"], warnings
    for key in REC_FIELDS:
        if key not in rec:
            errors.append(f"recommendation lacks field {key} (use null or [] where it does not apply)")
    if errors:
        return errors, warnings
    if rec["node_id"] != target:
        errors.append(f"this report handles exactly one node, your target {target}; got {rec['node_id']}")
    decision = rec["decision"]
    if decision not in DECISIONS:
        errors.append(f"decision must be one of {list(DECISIONS)}")
        return errors, warnings
    if not _text(rec["rationale"]):
        errors.append("rationale must be non-empty")
    route_keys = rec["route_keys"]
    if not isinstance(route_keys, list) or route_keys != [r.get("route_key") for r in routes if isinstance(r, dict)]:
        errors.append("route_keys must list exactly the route_key of each candidate route, in order")
    for key in ("closed_ancestors", "missing_link_evidence"):
        if rec[key] is not None and not isinstance(rec[key], list):
            errors.append(f"{key} must be a list (or null)")

    node = view.nodes.get(target)
    if node is None:
        errors.append(f"target {target} does not exist")
        return errors, warnings

    if review_fields:
        _check_selection_keys(contract, rec, errors)
        _validate_selection(view, target, rec, errors)

    if target == "N0000":
        expected_parent = "N0000"
        if decision == "EXPAND":
            if len(routes) != 1:
                errors.append("EXPAND must include exactly one route; a report targeting N0000 that recommends "
                              "no route recommends TERMINATE with termination_kind EXHAUSTED")
            _require_null(rec, ("backtrack_to", "termination_kind", "dominating_node", "missing_link"), errors)
            _require_empty(rec, ("closed_ancestors", "missing_link_evidence"), errors)
        elif decision == "TERMINATE":
            if routes:
                errors.append("TERMINATE has no route; move other candidates to rejected_candidates")
            if rec["termination_kind"] != "EXHAUSTED":
                errors.append("a report targeting N0000 that recommends no route recommends TERMINATE with "
                              "termination_kind EXHAUSTED")
            _require_null(rec, ("backtrack_to", "dominating_node"), errors)
            if rec["closed_ancestors"]:
                errors.append("closed_ancestors must be [] for a report targeting N0000: N0000 is never closed")
            _check_exhausted(view, rec, rejected, target, errors)
        else:
            errors.append("N0000 has no ancestor to backtrack to; a report targeting N0000 recommends EXPAND "
                          "with one route, or TERMINATE with termination_kind EXHAUSTED and no route")
    else:
        if not node.is_open:
            errors.append(f"{target} is not an open node; only an open node or N0000 can be a selector target")
        elif node.get("credibility") != "CREDIBLE":
            errors.append(f"{target} has no CREDIBLE result yet; a control decision needs credible evidence (Section 7)")
        expected_parent = None
        if decision == "EXPAND":
            if len(routes) != 1:
                errors.append("EXPAND must include exactly one child route")
            _require_null(rec, ("backtrack_to", "termination_kind", "dominating_node", "missing_link"), errors)
            _require_empty(rec, ("closed_ancestors", "missing_link_evidence"), errors)
            expected_parent = target
        elif decision == "BACKTRACK":
            if len(routes) != 1:
                errors.append("BACKTRACK must include exactly one replacement route")
            ancestry = ancestors(view.nodes, target)
            backtrack_to = rec["backtrack_to"]
            if backtrack_to not in ancestry:
                errors.append(f"backtrack_to must be an ancestor of {target}: one of {ancestry}")
            elif backtrack_to in view.closed:
                errors.append(f"{backtrack_to} lies on a route already closed by TERMINATE; no descendant is explored below it")
            _require_null(rec, ("termination_kind", "dominating_node", "missing_link"), errors)
            _require_empty(rec, ("closed_ancestors", "missing_link_evidence"), errors)
            expected_parent = backtrack_to
        else:
            if routes:
                errors.append("TERMINATE has no route; move other candidates to rejected_candidates")
            if rec["backtrack_to"] is not None:
                errors.append("backtrack_to must be null for TERMINATE")
            kind = rec["termination_kind"]
            if kind not in TERMINATION_KINDS:
                errors.append(f"TERMINATE needs termination_kind in {list(TERMINATION_KINDS)}")
            chain = termination_route(view, target)
            if rec["closed_ancestors"] != chain:
                errors.append(f"closed_ancestors must list exactly the nodes this TERMINATE closes: {chain}")
            for ancestor in chain[1:]:
                if ancestor not in str(rec["rationale"]):
                    errors.append(f"the rationale must name every ancestor the closure reaches; {ancestor} is missing")
            if kind == "REFUTED" and node.get("mathematical_verdict") != "REFUTED":
                errors.append(f"REFUTED requires {target}'s own claim to be rigorously refuted (mathematical_verdict REFUTED)")
            if kind == "DOMINATED":
                dominating = rec["dominating_node"]
                if not view.is_completed_credible(dominating) or dominating in chain:
                    errors.append("DOMINATED must name in dominating_node a COMPLETED + CREDIBLE node outside the closed route")
            elif rec["dominating_node"] is not None:
                errors.append("dominating_node applies only to DOMINATED")
            if kind == "EXHAUSTED":
                _check_exhausted(view, rec, rejected, target, errors)
            else:
                if rec["missing_link"] is not None:
                    errors.append("missing_link applies only to EXHAUSTED")
                if rec["missing_link_evidence"]:
                    errors.append("missing_link_evidence applies only to EXHAUSTED")

    open_others = [n for n in view.open_nodes if n != target]
    taken_routes = {view.nodes[n].get("route_key") for n in open_others} | {k[0] for k in view.reserved_keys}
    taken_claims = {view.nodes[n].get("claim_key") for n in open_others} | {k[1] for k in view.reserved_keys}
    for index, route in enumerate(routes):
        label = f"candidate_routes[{index}]"
        if not isinstance(route, dict):
            errors.append(f"{label} must be an object")
            continue
        _validate_route(view, route, label, expected_parent, taken_routes, taken_claims, errors)
    return errors, warnings


def _check_exhausted(view: TreeView, rec: Dict[str, Any], rejected: List[Any], target: str,
                     errors: List[str]) -> None:
    if not _text(rec["missing_link"]):
        errors.append("EXHAUSTED must name the specific structural missing link")
    evidence = rec["missing_link_evidence"] or []
    if not evidence and target == "N0000":
        errors.append("a report targeting N0000 must cite the completed work its candidates build on "
                      "(missing_link_evidence)")
    elif not evidence:
        errors.append("EXHAUSTED must cite the completed work that shows the missing link (missing_link_evidence)")
    credible_paths = _credible_paths(view, include=target)
    for path in evidence:
        if path not in credible_paths:
            errors.append(f"missing_link_evidence {path!r} is not registered evidence of a CREDIBLE node")
    if not rejected:
        errors.append("EXHAUSTED must list the continuations and replacements considered (rejected_candidates)")


def _require_null(rec: Dict[str, Any], keys: Iterable[str], errors: List[str]) -> None:
    for key in keys:
        if rec.get(key) is not None:
            errors.append(f"{key} must be null for {rec.get('decision')} on {rec.get('node_id')}")


def _require_empty(rec: Dict[str, Any], keys: Iterable[str], errors: List[str]) -> None:
    for key in keys:
        if rec.get(key):
            errors.append(f"{key} must be [] for {rec.get('decision')} on {rec.get('node_id')}")


def _credible_paths(view: TreeView, include: Optional[str] = None) -> Set[str]:
    paths: Set[str] = set()
    for node_id, node in view.nodes.items():
        if node.get("credibility") != "CREDIBLE":
            continue
        if node.get("status") != "COMPLETED" and node_id != include:
            continue
        paths.update(node.get("evidence_paths") or [])
        paths.update(node.get("independent_check_paths") or [])
    return paths


def _validate_route(view: TreeView, route: Dict[str, Any], label: str, expected_parent: Optional[str],
                    taken_routes: Set[str], taken_claims: Set[str], errors: List[str]) -> None:
    for key in ROUTE_TEXT_FIELDS:
        if not _text(route.get(key)):
            errors.append(f"{label}.{key} must be a non-empty string")
    for key in ROUTE_LIST_FIELDS:
        if not isinstance(route.get(key), list):
            errors.append(f"{label}.{key} must be a list")
    closure = route.get("closure_link")
    if not isinstance(closure, dict):
        errors.append(f"{label}.closure_link must be an object")
        closure = {}
    for key in CLOSURE_TEXT_FIELDS:
        if not _text(closure.get(key)):
            errors.append(f"{label}.closure_link.{key} must be a non-empty string")
    for key in CLOSURE_LIST_FIELDS:
        if not isinstance(closure.get(key), list):
            errors.append(f"{label}.closure_link.{key} must be a list")
    if any(e.startswith(label) for e in errors):
        return
    if expected_parent is not None and route["proposed_parent"] != expected_parent:
        errors.append(f"{label}.proposed_parent must be {expected_parent} for this decision")
    if route["research_direction"] not in view.directions:
        errors.append(f"{label}.research_direction must be one of {view.directions}")
    for key in ("route_key", "claim_key"):
        if not KEY_RE.match(route[key]):
            errors.append(f"{label}.{key} must be a short identifier (letters, digits, _ . : + -)")
    if route["route_key"] in taken_routes:
        errors.append(f"{label}.route_key {route['route_key']!r} duplicates an open frontier node; encode the material distinction in the key")
    if route["claim_key"] in taken_claims:
        errors.append(f"{label}.claim_key {route['claim_key']!r} duplicates an open frontier node; encode the material distinction in the key")
    for dep in route["cross_dependencies"]:
        if not isinstance(dep, dict) or not all(_text(dep.get(k)) for k in ("node_id", "result", "evidence_path")):
            errors.append(f"{label}.cross_dependencies entries need node_id, the exact imported result, and evidence_path")
            continue
        source = view.nodes.get(dep["node_id"])
        if not view.is_completed_credible(dep["node_id"]):
            errors.append(f"{label}: cross-dependency {dep['node_id']} is not COMPLETED + CREDIBLE")
        elif dep["evidence_path"] not in (source.get("evidence_paths") or []):
            errors.append(f"{label}: {dep['evidence_path']} is not registered evidence of {dep['node_id']}")
    for item in route["prior_investigations_compared"]:
        if not isinstance(item, dict) or not _text(item.get("node_id")) or not _text(item.get("comparison")):
            errors.append(f"{label}.prior_investigations_compared entries need node_id and comparison")
        elif item["node_id"] not in view.nodes:
            errors.append(f"{label}.prior_investigations_compared names unknown node {item['node_id']}")
    _check_paths(view, route["required_sources"], f"{label}.required_sources", errors)
    _check_paths(view, closure["support_paths"], f"{label}.closure_link.support_paths", errors)
    for item in closure["established_implications"]:
        if not isinstance(item, dict) or not _text(item.get("statement")) or not _text(item.get("evidence_path")):
            errors.append(f"{label}.closure_link.established_implications entries need statement and evidence_path")
        else:
            _check_paths(view, [item["evidence_path"]], f"{label}.closure_link.established_implications", errors)
    for key in ("remaining_proof_obligations", "independent_check_targets"):
        for value in route[key]:
            if not _text(value):
                errors.append(f"{label}.{key} entries must be non-empty strings")
    for value in closure["unproved_obligations"]:
        if not _text(value):
            errors.append(f"{label}.closure_link.unproved_obligations entries must be non-empty strings")
