"""Protocol text filtered to one role, for a child's home ``AGENTS.md``."""

from __future__ import annotations

import re
from dataclasses import dataclass, field, replace
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set

from .ledger import load_rules
from .pack import PackError
from .render import PROTOCOL_FILES, TEMPLATE_DIR, render_text

ALL_CHILDREN = "all_children"
ROOT = "root"

_FENCE = re.compile(r"^[ \t]*(`{3,}|~{3,})(.*)$")
_ITEM = re.compile(r"^\s*([-*+]|\d+\.)\s")
_HEADING = re.compile(r"^(#{1,6})\s")
_NUMBERED = re.compile(r"^#{2,3} (\d+(?:\.\d+)?)\.? ")
_LEADING_SLOT = re.compile(r"\{\{slot:[a-z_]+\}\}")


@dataclass
class Block:
    text: str
    sep: str
    level: int
    section: str
    roles: Set[str] = field(default_factory=set)
    has_rule: bool = False
    selector_modes: Optional[Set[str]] = None
    selector_part: str = ""
    home_headings: Dict[str, str] = field(default_factory=dict)


def fenced_blocks(lines: Sequence[str]) -> Dict[int, int]:
    found: Dict[int, int] = {}
    start, fence = 0, ""
    for i, line in enumerate(lines):
        match = _FENCE.match(line.rstrip("\r\n"))
        if not match:
            continue
        run, rest = match.groups()
        if not fence:
            if not (run[0] == "`" and "`" in rest):
                start, fence = i, run
        elif run[0] == fence[0] and len(run) >= len(fence) and not rest.strip():
            found[start], fence = i + 1, ""
    if fence:
        found[start] = len(lines)
    return found


def in_code(lines: Sequence[str]) -> List[bool]:
    flags = [False] * len(lines)
    for start, end in fenced_blocks(lines).items():
        flags[start:end] = [True] * (end - start)
    return flags


def _lines(template: str) -> List[str]:
    out: List[str] = []
    for line in template.splitlines(keepends=True):
        match = _LEADING_SLOT.match(line)
        if match and _ITEM.match(line[match.end():]):
            out += [match.group(0), line[match.end():]]
        else:
            out.append(line)
    return out


def blocks(template: str) -> List[Block]:
    lines = _lines(template)
    out: List[Block] = []
    if lines and not lines[0].strip():
        raise ValueError("a protocol template must not start with blank lines")
    fenced = fenced_blocks(lines)
    i, section = 0, ""
    while i < len(lines):
        start, line = i, lines[i]
        level = 0
        if _LEADING_SLOT.fullmatch(line):
            i += 1
        elif i in fenced:
            i = fenced[i]
        elif _HEADING.match(line):
            level = len(_HEADING.match(line).group(1))
            numbered = _NUMBERED.match(line)
            if numbered:
                section = numbered.group(1)
            i += 1
        elif line.lstrip().startswith("|"):
            while i < len(lines) and lines[i].lstrip().startswith("|"):
                i += 1
        else:
            i += 1
            while (i < len(lines) and lines[i].strip() and not _ITEM.match(lines[i]) and not _HEADING.match(lines[i])
                   and i not in fenced and not _LEADING_SLOT.fullmatch(lines[i])):
                i += 1
        end = i
        while i < len(lines) and not lines[i].strip():
            i += 1
        out.append(Block("".join(lines[start:end]), "".join(lines[end:i]), level, section))
    return out


def _pattern(quote: str) -> "re.Pattern[str]":
    return re.compile(r"\s+".join(re.escape(token) for token in quote.split()))


def _home_blocks(template: str, rules: List[Dict[str, Any]]) -> List[Block]:
    boundaries = {m.start() for r in rules if r.get("home_break_before")
                  for m in _pattern(r.get("template_quote", r["quote"])).finditer(template)}
    out = []
    offset = 0
    for block in blocks(template):
        end = offset + len(block.text)
        for pos in sorted(p for p in boundaries if offset < p < end):
            if template[pos - 2:pos] != ". " or block.level or _FENCE.match(block.text):
                raise ValueError(f"not a sentence boundary before {template[pos:pos + 40]!r}")
            out.append(replace(block, text=template[offset:pos - 1], sep=" ", roles=set()))
            offset = pos
        out.append(replace(block, text=template[offset:end]))
        offset = end + len(block.sep)
    return out


def tag(template: str, source: str, rules: Optional[Iterable[Dict[str, Any]]] = None) -> List[Block]:
    relevant = [r for r in (load_rules() if rules is None else rules) if r["source"] == source]
    out = _home_blocks(template, relevant)
    starts, offset = [], 0
    for block in out:
        starts.append(offset)
        offset += len(block.text) + len(block.sep)
    for rule in relevant:
        for match in _pattern(rule.get("template_quote", rule["quote"])).finditer(template):
            for block, start in zip(out, starts):
                if match.start() < start + len(block.text) and match.end() > start:
                    block.roles.update(rule["roles"])
                    block.has_rule = True
                    if "home_headings" in rule:
                        block.home_headings = rule["home_headings"]
                    if "selector_modes" in rule:
                        modes = set(rule["selector_modes"])
                        if block.selector_modes is not None and block.selector_modes != modes:
                            raise ValueError(f"mixed selector modes in block for {rule['id']}")
                        block.selector_modes = modes
                    if "selector_part" in rule:
                        if block.selector_part and block.selector_part != rule["selector_part"]:
                            raise ValueError(f"mixed selector placements in block for {rule['id']}")
                        block.selector_part = rule["selector_part"]
    return out


def in_sections(section: str, numbers: Iterable[str]) -> bool:
    return any(section == n or section.startswith(n + ".") for n in numbers)


@dataclass
class Section:
    number: str
    title: str
    level: int
    text: str
    selector_parts: Dict[str, str] = field(default_factory=dict)


def role_sections(source: str, values: Mapping[str, str], roles: Iterable[str], *,
                  required: Iterable[str] = (), rendered: Optional[str] = None,
                  rules: Optional[Iterable[Dict[str, Any]]] = None,
                  selection_mode: Optional[str] = None) -> Optional[List[Section]]:
    template = (TEMPLATE_DIR / PROTOCOL_FILES[source]).read_text(encoding="utf-8")
    parts = tag(template, source, rules)
    try:
        texts = [render_text(b.text, values) for b in parts]
    except PackError:
        if rendered is None:
            raise
        return None
    if rendered is not None and "".join(t + b.sep for t, b in zip(texts, parts)) != rendered:
        return None
    wanted = set(roles) | {ALL_CHILDREN}
    whole = list(required)
    starts = [i for i, b in enumerate(parts) if b.level and _NUMBERED.match(b.text)]
    bounds = list(zip([0] + starts, starts + [len(parts)]))
    keep = [False] * len(parts)
    for start, end in bounds:
        body = range(start + 1 if parts[start].level else start, end)
        for i in reversed(body):
            block = parts[i]
            if selection_mode and block.selector_modes is not None and selection_mode not in block.selector_modes:
                continue
            if in_sections(block.section, whole):
                keep[i] = not (block.has_rule and block.roles == {ROOT})
            elif block.has_rule:
                keep[i] = bool(block.roles & wanted)
            elif texts[i].rstrip().endswith(":") and i + 1 < end and _ITEM.match(texts[i + 1]):
                items = range(i + 1, next((k for k in range(i + 1, end) if not _ITEM.match(texts[k])), end))
                keep[i] = any(keep[k] for k in items)
            else:
                keep[i] = i + 1 < end and keep[i + 1]
    sections = []
    for start, end in bounds:
        if start == end:
            continue
        heading = texts[start].strip() if parts[start].level else ""
        numbered = _NUMBERED.match(heading)
        title = heading[numbered.end():] if numbered else heading.lstrip("#").strip()
        kept = [i for i in range(start + 1 if heading else start, end) if keep[i]]
        groups: Dict[str, List[int]] = {}
        for i in kept:
            name = parts[i].selector_part if selection_mode else ""
            groups.setdefault(name, []).append(i)
        body_text = _join(texts, parts, groups.pop("", []), selection_mode)
        moved = {name: _join(texts, parts, indices, selection_mode) for name, indices in groups.items()}
        sections.append(Section(numbered.group(1) if numbered else "", title.strip(), parts[start].level,
                                body_text, moved))
    return sections


def _join(texts: List[str], parts: List[Block], kept: List[int], mode: Optional[str]) -> str:
    out: List[str] = []
    for n, i in enumerate(kept):
        labels = parts[i].home_headings
        heading = labels.get(mode or "", labels.get("*"))
        if heading and texts[i].strip():
            if out:
                out[-1] = out[-1].rstrip() + "\n\n"
            out.append(f"{heading}\n\n")
        out.append(_outdent(texts, kept, i))
        if n + 1 == len(kept):
            break
        following = kept[n + 1]
        in_list = all(_ITEM.match(texts[k]) for k in range(i + 1, following + 1))
        if parts[i].sep == " " and following != i + 1:
            out.append("\n\n")
        else:
            out.append(parts[i].sep if parts[i].sep or in_list else "\n")
    return "".join(out).rstrip("\n") + "\n" if out else ""


def _indent(text: str) -> int:
    return len(text) - len(text.lstrip(" "))


def _outdent(texts: List[str], kept: List[int], i: int) -> str:
    for k in range(i - 1, -1, -1) if _indent(texts[i]) else ():
        if texts[k].strip() and _indent(texts[k]) < _indent(texts[i]):
            if not _ITEM.match(texts[k]) or k in kept:
                break
            cut = " " * (_indent(texts[i]) - _indent(texts[k]))
            return "".join(line[len(cut):] if line.startswith(cut) else line
                           for line in texts[i].splitlines(keepends=True))
    return texts[i]


def demote(text: str, levels: int = 1) -> str:
    lines = text.splitlines(keepends=True)
    out = []
    for line, code in zip(lines, in_code(lines)):
        heading = None if code else _HEADING.match(line)
        if heading:
            line = "#" * min(6, len(heading.group(1)) + levels) + line[len(heading.group(1)):]
        out.append(line)
    return "".join(out)


def nest(section: Section, level: int) -> str:
    lines = section.text.splitlines()
    found = [len(_HEADING.match(line).group(1)) for line, code in zip(lines, in_code(lines))
             if not code and _HEADING.match(line)]
    if not found:
        return section.text
    return demote(section.text, max(0, level + 1 - min(min(found), section.level + 1)))
