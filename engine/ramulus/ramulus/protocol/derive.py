"""Slot texts derived from ``pack.json``, and built-in defaults for the rest."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any, Callable, Dict, List

DEFAULTS_DIR = Path(__file__).resolve().parent / "defaults"

DEFAULT_DIRECTIONS = [
    {"label": "POSITIVE", "meaning": "constructions, algorithms, and proofs toward a positive closure statement"},
    {"label": "NEGATIVE", "meaning": "counterexamples, obstructions, and lower bounds toward a negative closure statement"},
    {"label": "SHARED", "meaning": "structural lemmas and reformulations"},
]
DEFAULT_SCOPE_RULE = ("use each result only for its independently accepted model, input class, and hypotheses; "
                      "a transfer to the stated problem requires an explicit applicable reduction or extension.")

_WORDS = "zero one two three four five six seven eight nine ten eleven twelve".split()


def _word(n: int) -> str:
    return _WORDS[n] if 0 <= n < len(_WORDS) else str(n)


def _series(items: List[str], conjunction: str) -> str:
    if len(items) <= 1:
        return "".join(items)
    if len(items) == 2:
        return f"{items[0]} {conjunction} {items[1]}"
    return ", ".join(items[:-1]) + f", {conjunction} {items[-1]}"


def _sentence(text: str) -> str:
    text = " ".join(str(text).split())
    return text if text.rstrip(")]").endswith((".", "!", "?")) else text + "."


def _capitalized(text: str) -> str:
    return text[:1].upper() + text[1:]


def slug(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", "_", text.lower()).strip("_")[:60] or "problem"


def statement_label(statement: Dict[str, str]) -> str:
    return statement.get("label") or _capitalized(statement["id"].replace("_", " "))


def default_slots() -> Dict[str, str]:
    return {path.stem: path.read_text(encoding="utf-8") for path in sorted(DEFAULTS_DIR.glob("*.md"))}


def _title(d: Dict[str, Any]) -> str:
    title = d["title"].strip()
    lower = title.lower()
    if lower.endswith("prompt"):
        return title
    return title + (" prompt" if lower.endswith("research") else " research prompt")


def _objective_and_closure(d: Dict[str, Any]) -> str:
    statements = d["closure_statements"]
    parts = []
    if d.get("definitions"):
        parts.append(d["definitions"].strip())
    parts.append(f"**Research objective.** {d['objective'].strip()}")
    lead = "exactly one of" if len(statements) > 1 else "the following"
    items = [f"{i}. **{statement_label(s)}.** {s['summary'].strip()}" for i, s in enumerate(statements, 1)]
    parts.append(f"**Closure criterion.** The campaign closes only on {lead}:\n\n" + "\n".join(items))
    parts.append(f"Scope rule: {d.get('scope_rule') or DEFAULT_SCOPE_RULE}")
    return "\n\n".join(parts)


def _agents_objective_bullet(d: Dict[str, Any]) -> str:
    return f"- The research objective (Section 1): {_sentence(d['objective'])}\n"


def _agents_scope_bullets(d: Dict[str, Any]) -> str:
    rule = _sentence(d.get("scope_rule") or DEFAULT_SCOPE_RULE)
    names = _bound_list(d, "or")
    progress = f"An improvement of {names}" if names else "A partial result"
    return (f"- Apply the scope rule of Section 1: {rule}\n"
            f"- {progress} that does not meet a closure statement is a milestone, not closure "
            f"(Section 1).\n")


def _baseline_list(d: Dict[str, Any]) -> str:
    papers = d["baseline"]
    n = len(papers)
    head = ("The baseline holds one paper, present as a Markdown transcription." if n == 1 else
            f"The baseline holds {_word(n)} papers, each present as a Markdown transcription.")
    lines = [f"- `{p['dir']}/`: {_sentence(p['summary'])}" for p in papers]
    return head + "\n\n" + "\n".join(lines)


def _directions(d: Dict[str, Any]) -> List[Dict[str, str]]:
    return d["research_directions"]


def _direction_definitions(d: Dict[str, Any]) -> str:
    return _series([f"`{x['label']}` ({x['meaning']})" if x.get("meaning") else f"`{x['label']}`"
                    for x in _directions(d)], "or")


def _bound_list(d: Dict[str, Any], conjunction: str) -> str:
    return _series([f"${b['name']}$" for b in d["bounds"]], conjunction)


def _bound_names(d: Dict[str, Any]) -> str:
    names = _bound_list(d, "or")
    return f" {names}" if names else ""


def _bound_example(d: Dict[str, Any]) -> str:
    examples = [f"${b['name']}={b['example']}$" for b in d["bounds"] if b.get("example")]
    return f" (for example {_series(examples, 'or')})" if examples else ""


def _initial_bounds_phrase(d: Dict[str, Any]) -> str:
    bounds = d["bounds"]
    if not bounds:
        return "an `## Accepted bounds` section reading `- none.`"
    values = _series([f"${b['name']}={b['initial']}$" for b in bounds], "and")
    if len(bounds) == 1:
        return f"the bound {values} with its evidence path"
    return f"the bounds {values} with evidence paths"


def _registry_bounds_item(d: Dict[str, Any]) -> str:
    bounds = d["bounds"]
    if not bounds:
        return "`- none.` (the problem defines no numeric bound)"
    named = _series([f"${b['name']}$" + (f" ({b['description']})" if b.get("description") else "")
                     for b in bounds], "and")
    if len(bounds) == 1:
        return f"the bound {named}, one line with its evidence path"
    return f"the bounds {named}, one line each with its evidence path"


def _meets_phrase(d: Dict[str, Any]) -> str:
    return "the statement of Section 1" if len(d["closure_statements"]) == 1 else "one of the statements of Section 1"


def _bound_update_rule(d: Dict[str, Any]) -> str:
    bounds = d["bounds"]
    if not bounds:
        return (f"A partial result is a milestone recorded in its node; it is not closure unless it meets "
                f"{_meets_phrase(d)}.")
    better = "; ".join(f"a {'higher' if b['better'] == 'higher' else 'lower'} ${b['name']}$ is better"
                       for b in bounds)
    target = f"${bounds[0]['name']}$" if len(bounds) == 1 else "value"
    return (f"Whenever a new credible bound improves {_bound_list(d, 'or')} ({better}), immediately record it "
            f"as the accepted {target}. An improvement is not closure unless it meets {_meets_phrase(d)}.")


def _closure_outcomes_phrase(d: Dict[str, Any]) -> str:
    n = len(d["closure_statements"])
    return "the outcome stated in Section 1" if n == 1 else f"exactly one of the {_word(n)} outcomes stated in Section 1"


def _closure_proves_phrase(d: Dict[str, Any]) -> str:
    return "this closure statement" if len(d["closure_statements"]) == 1 else "one of these closure statements"


def _root_baseline_phrase(d: Dict[str, Any]) -> str:
    n = len(d["baseline"])
    return "the baseline paper" if n == 1 else f"the {_word(n)} baseline papers"


DERIVED: Dict[str, Callable[[Dict[str, Any]], str]] = {
    "title": _title,
    "objective_and_closure": _objective_and_closure,
    "agents_objective_bullet": _agents_objective_bullet,
    "agents_scope_bullets": _agents_scope_bullets,
    "baseline_list": _baseline_list,
    "closure_claim_key": lambda d: d["closure_claim_key"],
    "root_direction": lambda d: d["root_direction"],
    "direction_definitions": _direction_definitions,
    "direction_enum_list": lambda d: _series([f"`{x['label']}`" for x in _directions(d)], "or"),
    "direction_enum_bar": lambda d: " | ".join(x["label"] for x in _directions(d)),
    "validator_direction_set": lambda d: "{" + ", ".join(json.dumps(x["label"]) for x in _directions(d)) + "}",
    "bound_names": _bound_names,
    "bound_example": _bound_example,
    "initial_bounds_phrase": _initial_bounds_phrase,
    "registry_bounds_item": _registry_bounds_item,
    "bound_update_rule": _bound_update_rule,
    "closure_outcomes_phrase": _closure_outcomes_phrase,
    "closure_proves_phrase": _closure_proves_phrase,
    "root_baseline_phrase": _root_baseline_phrase,
}
NEEDS = {"objective_and_closure": ("objective",), "agents_objective_bullet": ("objective",)}


def derived_slots(data: Dict[str, Any], skip: set) -> Dict[str, str]:
    values = {}
    for name, build in DERIVED.items():
        if name in skip:
            continue
        missing = [key for key in NEEDS.get(name, ()) if not data.get(key)]
        if missing:
            continue
        values[name] = build(data)
    return values
