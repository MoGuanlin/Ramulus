"""Render the workspace protocol files from generic templates and a problem pack."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Dict, Mapping

from ..core.schema import DEFAULT_MAX_CHILDREN, DEFAULT_MAX_OPEN_NODES, DEFAULT_MIN_OPEN_NODES, REVIEW_INTERVAL
from .derive import DEFAULTS_DIR
from .pack import Pack, PackError

TEMPLATE_DIR = Path(__file__).resolve().parent / "templates"
SYSTEM_DIR = Path(__file__).resolve().parent / "system_additions"

PROTOCOL_FILES: Dict[str, str] = {
    "RESEARCH_PROMPT.md": "RESEARCH_PROMPT.md.tmpl",
    "AGENTS.md": "AGENTS.md.tmpl",
    "route_selection/README.md": "route_selection_README.md.tmpl",
    "exploration_tree/verify_tree.py": "verify_tree.py.tmpl",
}

CAMPAIGN_SLOTS = ("workspace_path", "workspace_note")
DEFAULT_LIMITS = {"max_children": DEFAULT_MAX_CHILDREN, "max_open_nodes": DEFAULT_MAX_OPEN_NODES,
                  "min_open_nodes": DEFAULT_MIN_OPEN_NODES}
LIMIT_SLOTS = ("max_children", "max_open_nodes", "max_open_nodes_ordinal", "max_open_nodes_value", "min_open_nodes")
ENGINE_SLOTS = CAMPAIGN_SLOTS + LIMIT_SLOTS + ("review_interval",)
_SLOT_RE = re.compile(r"\{\{slot:([a-z_]+)\}\}")
_OLD_SELECTOR_DEFAULT = (
    "A result under extra hypotheses or in a restricted model does not close the campaign "
    "(Section 1); treat it as structural progress rather than as closure."
)

_WORDS = ("zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen "
          "fifteen sixteen seventeen eighteen nineteen twenty").split()
_ORDINALS = ("zeroth first second third fourth fifth sixth seventh eighth ninth tenth eleventh twelfth "
             "thirteenth fourteenth fifteenth sixteenth seventeenth eighteenth nineteenth twentieth").split()


def number_word(n: int) -> str:
    return _WORDS[n] if 0 <= n < len(_WORDS) else str(n)


def ordinal_word(n: int) -> str:
    if 0 <= n < len(_ORDINALS):
        return _ORDINALS[n]
    suffix = "th" if 10 <= n % 100 <= 20 else {1: "st", 2: "nd", 3: "rd"}.get(n % 10, "th")
    return f"{n}{suffix}"


def validate_limits(max_children: object, max_open_nodes: object,
                    min_open_nodes: object = DEFAULT_MIN_OPEN_NODES) -> Dict[str, int]:
    limits = {}
    for name, value in (("max_children", max_children), ("max_open_nodes", max_open_nodes),
                        ("min_open_nodes", min_open_nodes)):
        if isinstance(value, bool) or not isinstance(value, int) or value < 1:
            raise PackError(f"{name} must be a positive integer, not {value!r}")
        limits[name] = value
    if limits["min_open_nodes"] > limits["max_open_nodes"]:
        raise PackError(f"the open-node floor ({limits['min_open_nodes']}) cannot exceed the open-node cap "
                        f"({limits['max_open_nodes']})")
    return limits


def campaign_values(campaign: Mapping[str, object]) -> Dict[str, str]:
    values: Dict[str, str] = {}
    for name in CAMPAIGN_SLOTS:
        if name not in campaign:
            raise PackError(f"campaign slot {name!r} is required")
        values[name] = str(campaign[name])
    limits = validate_limits(**{name: campaign.get(name, default) for name, default in DEFAULT_LIMITS.items()})
    values.update({
        "review_interval": number_word(REVIEW_INTERVAL),
        "max_children": number_word(limits["max_children"]),
        "max_open_nodes": number_word(limits["max_open_nodes"]),
        "max_open_nodes_ordinal": ordinal_word(limits["max_open_nodes"]),
        "max_open_nodes_value": str(limits["max_open_nodes"]),
        "min_open_nodes": number_word(limits["min_open_nodes"]),
    })
    return values


def system_additions() -> Dict[str, str]:
    return {
        path.stem: path.read_text(encoding="utf-8")
        for path in sorted(SYSTEM_DIR.glob("sys_*.md"))
    }


def template_slots(template_name: str) -> set:
    text = (TEMPLATE_DIR / template_name).read_text(encoding="utf-8")
    return set(_SLOT_RE.findall(text))


def render_text(template: str, values: Mapping[str, str]) -> str:
    missing = sorted({name for name in _SLOT_RE.findall(template) if name not in values})
    if missing:
        raise PackError(f"unfilled template slots: {missing}")
    return _SLOT_RE.sub(lambda m: values[m.group(1)], template)


def protocol_values(pack: Pack, campaign: Mapping[str, object], *, system: bool = True) -> Dict[str, str]:
    values: Dict[str, str] = dict(pack.slots())
    if (pack.root.parent.name == ".ramulus"
            and values.get("selector_nonclosure_sentence") == _OLD_SELECTOR_DEFAULT):
        values["selector_nonclosure_sentence"] = (
            DEFAULTS_DIR / "selector_nonclosure_sentence.md"
        ).read_text(encoding="utf-8")
    values.update(campaign_values(campaign))
    additions = system_additions()
    for name in additions:
        values[name] = additions[name] if system else ""
    return values


def render_protocol(pack: Pack, campaign: Mapping[str, object], *, system: bool = True) -> Dict[str, str]:
    values = protocol_values(pack, campaign, system=system)
    rendered = {}
    for out, template in PROTOCOL_FILES.items():
        rendered[out] = render_text((TEMPLATE_DIR / template).read_text(encoding="utf-8"), values)
    return rendered
