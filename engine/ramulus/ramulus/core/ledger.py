"""Content ledger: immutability and integrity of protected workspace files."""

from __future__ import annotations

import os
import stat
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Optional

from .util import atomic_write_bytes, read_json, sha256_bytes, utc_now, write_json
from .workspace import Workspace

KINDS = ("fixed", "frozen", "control")


@dataclass
class Violation:
    path: str
    problem: str
    kind: Optional[str]

    def as_dict(self) -> Dict[str, Optional[str]]:
        return {"path": self.path, "problem": self.problem, "kind": self.kind}


class Ledger:
    def __init__(self, ws: Workspace):
        self.ws = ws
        self._entries: Optional[Dict[str, Dict[str, str]]] = None

    @property
    def entries(self) -> Dict[str, Dict[str, str]]:
        if self._entries is None:
            self._entries = read_json(self.ws.ledger_json, {}) or {}
        return self._entries

    def save(self) -> None:
        write_json(self.ws.ledger_json, dict(sorted(self.entries.items())))

    def reload(self) -> None:
        self._entries = None

    def _object_path(self, digest: str) -> Path:
        return self.ws.objects / digest[:2] / digest

    def _store(self, data: bytes) -> str:
        digest = sha256_bytes(data)
        target = self._object_path(digest)
        if not target.exists():
            atomic_write_bytes(target, data)
        return digest

    def object_bytes(self, digest: str) -> bytes:
        return self._object_path(digest).read_bytes()

    def record(self, rel_paths: Iterable[str], kind: str, reason: str) -> List[str]:
        if kind not in KINDS:
            raise ValueError(f"unknown ledger kind {kind}")
        recorded = []
        for rel in rel_paths:
            path = self.ws.abs(rel)
            if not path.is_file():
                raise FileNotFoundError(f"cannot record missing file {rel}")
            previous = self.entries.get(rel)
            if previous and previous["kind"] in ("frozen", "fixed") and kind == "control":
                raise ValueError(f"{rel} is {previous['kind']}; it cannot become control state")
            data = path.read_bytes()
            digest = self._store(data)
            if previous and previous["kind"] in ("frozen", "fixed") and previous["sha256"] != digest:
                raise ValueError(f"{rel} is {previous['kind']} and its content changed")
            unchanged = previous is not None and previous["sha256"] == digest
            recorded_at = previous["recorded_at"] if unchanged and "recorded_at" in previous else utc_now()
            self.entries[rel] = {"sha256": digest, "kind": kind, "reason": reason,
                                 "recorded_at": recorded_at}
            if kind in ("frozen", "fixed"):
                _make_read_only(path)
            recorded.append(rel)
        self.save()
        return recorded

    def set_fixed(self, rel_paths: Iterable[str], reason: str) -> List[str]:
        rel_paths = list(rel_paths)
        for rel in rel_paths:
            entry = self.entries.get(rel)
            if entry and entry["kind"] != "fixed":
                raise ValueError(f"{rel} is {entry['kind']}; it cannot become a fixed input")
            self.entries.pop(rel, None)
        return self.record(rel_paths, "fixed", reason)

    def freeze_tree(self, rel_dir: str, reason: str, exclude: Iterable[str] = ()) -> List[str]:
        base = self.ws.abs(rel_dir)
        if not base.is_dir():
            return []
        excluded = [e.rstrip("/") for e in exclude]
        rels = []
        for path in sorted(base.rglob("*")):
            if not path.is_file() or path.is_symlink():
                continue
            rel = self.ws.rel(path)
            if any(rel == e or rel.startswith(e + "/") for e in excluded):
                continue
            if "__pycache__" in path.parts:
                continue
            rels.append(rel)
        return self.record(rels, "frozen", reason)

    def forget(self, rel: str) -> None:
        entry = self.entries.get(rel)
        if entry and entry["kind"] != "control":
            raise ValueError(f"{rel} is {entry['kind']} and cannot be forgotten")
        self.entries.pop(rel, None)
        self.save()

    def kind_of(self, rel: str) -> Optional[str]:
        entry = self.entries.get(rel)
        return entry["kind"] if entry else None

    def audit(self, owned_globs: Iterable[str] = ()) -> List[Violation]:
        violations: List[Violation] = []
        for rel, entry in sorted(self.entries.items()):
            path = self.ws.root / rel
            if not path.is_file():
                violations.append(Violation(rel, "missing", entry["kind"]))
                continue
            if sha256_bytes(path.read_bytes()) != entry["sha256"]:
                violations.append(Violation(rel, "modified", entry["kind"]))
        known = set(self.entries)
        for pattern in owned_globs:
            for path in sorted(self.ws.root.glob(pattern)):
                if path.is_file():
                    rel = self.ws.rel(path)
                    if rel not in known:
                        violations.append(Violation(rel, "unexpected", None))
        return violations

    def restore(self, violation: Violation, quarantine_dir: Path) -> str:
        path = self.ws.root / violation.path
        if violation.problem == "unexpected":
            quarantine_dir.mkdir(parents=True, exist_ok=True)
            target = quarantine_dir / violation.path.replace("/", "__")
            os.replace(path, target)
            return f"moved unexpected {violation.path} to {self.ws.rel(target)}"
        entry = self.entries[violation.path]
        data = self.object_bytes(entry["sha256"])
        if path.exists():
            _make_writable(path)
        atomic_write_bytes(path, data)
        if entry["kind"] in ("frozen", "fixed"):
            _make_read_only(path)
        return f"restored {violation.path} ({violation.problem})"


def _make_read_only(path: Path) -> None:
    try:
        mode = path.stat().st_mode
        path.chmod(mode & ~(stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH))
    except OSError:
        pass


def _make_writable(path: Path) -> None:
    try:
        path.chmod(path.stat().st_mode | stat.S_IWUSR)
    except OSError:
        pass
