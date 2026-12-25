"""Selector assignments, derived from the reports that created the nodes."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Mapping, Optional

from .nodes import Node
from .reports import parse_selector_report
from .schema import REVIEW_FIELDS, REVIEW_INTERVAL, REVIEW_RESULTS
from .workspace import Workspace


@dataclass(frozen=True)
class Selection:
    mode: str
    route: tuple[str, ...] = ()
    previous_reviews: tuple[str, ...] = ()
    trial_condition: Optional[str] = None

    @property
    def position(self) -> Optional[int]:
        return len(self.route) or None


def has_review_contract(ws: Workspace) -> bool:
    text = ws.selector_readme.read_text(encoding="utf-8")
    if '"review_result"' not in text:
        return False
    example = parse_selector_report(text)["control_recommendations"][0]
    return all(key in example for key in REVIEW_FIELDS)


def selection_for(ws: Workspace, nodes: Mapping[str, Node], target: str) -> Selection:
    if target == "N0000":
        return Selection("ROOT")
    route, reviews, seen = [], [], set()
    current = target
    condition = None
    while current != "N0000":
        if current in seen or current not in nodes:
            raise ValueError(f"invalid route to {target} at {current}")
        seen.add(current)
        node = nodes[current]
        parent = node.get("parent_id")
        path = node.get("selector_report_path")
        if not path or parent not in nodes:
            raise ValueError(f"{current} lacks an applied creation report or parent")
        report = parse_selector_report(ws.abs(path).read_text(encoding="utf-8"))
        recs = report["control_recommendations"]
        if not isinstance(recs, list) or len(recs) != 1 or not isinstance(recs[0], dict):
            raise ValueError(f"invalid recommendation in {path}")
        rec = recs[0]
        route.append(current)
        reviewed = all(k in rec for k in REVIEW_FIELDS) and rec.get("review_result") in REVIEW_RESULTS
        if rec.get("decision") == "BACKTRACK":
            if rec.get("backtrack_to") != parent or (reviewed and rec.get("trial_condition") is not None):
                raise ValueError(f"invalid replacement in {path}")
            break
        if rec.get("decision") != "EXPAND" or rec.get("node_id") != parent:
            raise ValueError(f"{path} does not authorize {current} under {parent}")
        if reviewed:
            trial = rec["trial_condition"]
            if rec["review_result"] == "STALLED":
                if not isinstance(trial, str) or not trial.strip():
                    raise ValueError(f"missing trial condition in {path}")
                if current == target:
                    condition = trial
            elif trial is not None:
                raise ValueError(f"unexpected trial condition in {path}")
            reviews.append(path)
        current = parent

    if condition is not None:
        mode = "FOLLOW_UP"
    elif len(route) % REVIEW_INTERVAL == 0:
        mode = "REVIEW"
    else:
        mode = "NORMAL"
    return Selection(mode, tuple(reversed(route)), tuple(reversed(reviews)), condition)
