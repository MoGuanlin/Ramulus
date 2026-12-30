"""Read-only BM25 search over the campaign workspace."""

from __future__ import annotations

import math
import re
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Tuple

from .workspace import Workspace

SCOPES: Dict[str, Tuple[str, ...]] = {
    "nodes": ("exploration_tree/nodes",),
    "artifacts": ("artifacts",),
    "reports": ("route_selection",),
    "references": ("references",),
    "registry": ("RESEARCH_REGISTRY.md", "exploration_tree/TREE.md"),
}
SUFFIXES = {".md", ".txt", ".tex", ".py", ".json", ".sage", ".m", ".jl", ".c", ".cpp", ".rs", ".lean"}
MAX_FILE_BYTES = 2_000_000
CHUNK_WORDS = 200
_TOKEN = re.compile(r"[A-Za-z][A-Za-z0-9_]*|\d+(?:\.\d+)?|\\[A-Za-z]+")
STOP = frozenset("a an and are as at be by for from has in is it its of on or that the this to was with we".split())


def tokenize(text: str) -> List[str]:
    return [t for t in (m.group(0).lower() for m in _TOKEN.finditer(text)) if t not in STOP]


@dataclass
class Chunk:
    path: str
    start_line: int
    end_line: int
    text: str
    terms: Counter
    length: int


def _chunks(rel: str, text: str) -> List[Chunk]:
    out: List[Chunk] = []
    lines = text.splitlines()
    buf: List[str] = []
    start = 1
    words = 0

    def flush(end: int) -> None:
        nonlocal buf, words
        body = "\n".join(buf).strip()
        if body:
            terms = Counter(tokenize(body))
            out.append(Chunk(rel, start, end, body, terms, sum(terms.values())))
        buf, words = [], 0

    for number, line in enumerate(lines, 1):
        if not line.strip() and words >= CHUNK_WORDS:
            flush(number - 1)
            start = number + 1
            continue
        if not buf:
            start = number
        buf.append(line)
        words += len(line.split())
    flush(len(lines))
    return out


class SearchIndex:
    def __init__(self, ws: Workspace):
        self.ws = ws
        self._files: Dict[str, Tuple[Tuple[int, int], List[Chunk]]] = {}

    def _paths(self, scopes: Iterable[str]) -> List[Path]:
        paths: List[Path] = []
        for scope in scopes:
            for rel in SCOPES[scope]:
                target = self.ws.root / rel
                if target.is_file():
                    paths.append(target)
                elif target.is_dir():
                    paths.extend(p for p in sorted(target.rglob("*"))
                                 if p.is_file() and p.suffix.lower() in SUFFIXES)
        return paths

    def _load(self, path: Path) -> List[Chunk]:
        rel = self.ws.rel(path)
        stat = path.stat()
        key = (stat.st_size, stat.st_mtime_ns)
        cached = self._files.get(rel)
        if cached and cached[0] == key:
            return cached[1]
        if stat.st_size > MAX_FILE_BYTES:
            chunks: List[Chunk] = []
        else:
            chunks = _chunks(rel, path.read_text(encoding="utf-8", errors="replace"))
        self._files[rel] = (key, chunks)
        return chunks

    def search(self, query: str, *, scopes: Optional[List[str]] = None, limit: int = 10,
               k1: float = 1.5, b: float = 0.75) -> List[Dict[str, object]]:
        scopes = scopes or list(SCOPES)
        unknown = [s for s in scopes if s not in SCOPES]
        if unknown:
            raise ValueError(f"unknown scopes {unknown}; use {sorted(SCOPES)}")
        terms = tokenize(query)
        if not terms:
            return []
        chunks: List[Chunk] = []
        for path in self._paths(scopes):
            chunks.extend(self._load(path))
        if not chunks:
            return []
        avg = sum(c.length for c in chunks) / len(chunks) or 1.0
        df = Counter()
        for chunk in chunks:
            for term in set(terms):
                if term in chunk.terms:
                    df[term] += 1
        scored = []
        n = len(chunks)
        for chunk in chunks:
            score = 0.0
            for term in terms:
                tf = chunk.terms.get(term, 0)
                if not tf:
                    continue
                idf = math.log(1 + (n - df[term] + 0.5) / (df[term] + 0.5))
                score += idf * tf * (k1 + 1) / (tf + k1 * (1 - b + b * chunk.length / avg))
            if score > 0:
                scored.append((score, chunk))
        scored.sort(key=lambda item: (-item[0], item[1].path, item[1].start_line))
        return [{"path": c.path, "lines": f"{c.start_line}-{c.end_line}", "score": round(s, 3),
                 "excerpt": c.text[:600]} for s, c in scored[:max(1, min(limit, 50))]]
