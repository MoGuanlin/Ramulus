"""Node cards: ``exploration_tree/nodes/NXXXX.md`` (``RESEARCH_PROMPT.md`` Section 6)."""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional

from . import frontmatter
from .schema import NODE_FIELDS, SECTION_HEADINGS
from .util import word_count


@dataclass
class Node:
    meta: Dict[str, Any]
    claim: str = ""
    sections: Dict[str, str] = field(default_factory=dict)

    @property
    def node_id(self) -> str:
        return self.meta["node_id"]

    @property
    def status(self) -> str:
        return self.meta.get("status")

    @property
    def is_open(self) -> bool:
        return self.meta.get("status") == "OPEN"

    @property
    def is_root(self) -> bool:
        return self.meta.get("node_id") == "N0000"

    def get(self, key: str, default: Any = None) -> Any:
        return self.meta.get(key, default)

    def body(self) -> str:
        parts = ["# Claim", "", self.claim.strip() or "(none)", ""]
        for heading in SECTION_HEADINGS:
            parts += [f"## {heading}", "", (self.sections.get(heading) or "").strip() or "None.", ""]
        return "\n".join(parts)

    def render(self) -> str:
        return frontmatter.compose(self.meta, NODE_FIELDS, self.body())

    def body_words(self) -> int:
        return word_count(self.body())


def parse_node(text: str) -> Node:
    raw, body = frontmatter.split(text)
    meta = frontmatter.load(raw)
    claim = ""
    sections: Dict[str, str] = {}
    claim_match = re.search(r"^# Claim\n(.*?)(?=^## |\Z)", body, re.M | re.S)
    if claim_match:
        claim = claim_match[1].strip()
    for match in re.finditer(r"^## (.+?)\n(.*?)(?=^## |\Z)", body, re.M | re.S):
        sections[match[1].strip()] = match[2].strip()
    return Node(meta=meta, claim=claim, sections=sections)


def load_node(path: Path) -> Node:
    return parse_node(Path(path).read_text(encoding="utf-8"))


def load_all(nodes_dir: Path) -> Dict[str, Node]:
    nodes: Dict[str, Node] = {}
    if not Path(nodes_dir).is_dir():
        return nodes
    for path in sorted(Path(nodes_dir).glob("N*.md")):
        node = load_node(path)
        nodes[node.node_id] = node
    return nodes


def ancestors(nodes: Dict[str, Node], node_id: str) -> List[str]:
    chain: List[str] = []
    seen = {node_id}
    current: Optional[str] = nodes[node_id].get("parent_id") if node_id in nodes else None
    while current is not None and current in nodes and current not in seen:
        chain.append(current)
        seen.add(current)
        current = nodes[current].get("parent_id")
    return chain


def children_of(nodes: Dict[str, Node]) -> Dict[str, List[str]]:
    children: Dict[str, List[str]] = {node_id: [] for node_id in nodes}
    for node_id, node in nodes.items():
        parent = node.get("parent_id")
        if parent in children:
            children[parent].append(node_id)
    for value in children.values():
        value.sort()
    return children


def descendants(nodes: Dict[str, Node], node_id: str) -> List[str]:
    children = children_of(nodes)
    out: List[str] = []
    stack = list(children.get(node_id, []))
    while stack:
        current = stack.pop()
        out.append(current)
        stack.extend(children.get(current, []))
    return out
