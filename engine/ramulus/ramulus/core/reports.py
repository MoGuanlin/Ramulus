"""Selector reports and independent-check reports, rendered by the engine."""

from __future__ import annotations

import json
import re
from typing import Any, Dict

from . import frontmatter

CHECK_FIELDS = ("node_id", "checker", "constructor", "construction_path", "recommendation")


def render_selector_report(contract: Dict[str, Any], body: str) -> str:
    block = json.dumps(contract, indent=2, ensure_ascii=False)
    body = body.strip()
    return f"```json\n{block}\n```\n\n{body}\n" if body else f"```json\n{block}\n```\n"


def parse_selector_report(text: str) -> Dict[str, Any]:
    for candidate in re.findall(r"```(?:json)\s*\n(.*?)```", text, re.S):
        try:
            data = json.loads(candidate)
        except ValueError:
            continue
        if isinstance(data, dict) and "control_recommendations" in data:
            return data
    raise ValueError("no JSON control_recommendations mapping in selector report")


def render_check_report(meta: Dict[str, Any], body: str) -> str:
    missing = [key for key in CHECK_FIELDS if not meta.get(key)]
    if missing:
        raise ValueError(f"check report metadata lacks {missing}")
    return frontmatter.compose(meta, CHECK_FIELDS, "\n" + body.strip() + "\n")


def parse_check_report(text: str) -> Dict[str, Any]:
    raw, _ = frontmatter.split(text)
    return frontmatter.load(raw)
