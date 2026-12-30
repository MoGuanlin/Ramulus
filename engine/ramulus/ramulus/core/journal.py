"""Append-only, hash-chained event journal (``.ramulus/journal.jsonl``)."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict, Iterator, List

from .util import sha256_bytes, utc_now

GENESIS = "0" * 64


def _last_hash(path: Path) -> str:
    if not path.exists() or path.stat().st_size == 0:
        return GENESIS
    with open(path, "rb") as handle:
        handle.seek(0, 2)
        size = handle.tell()
        block = min(size, 65536)
        while True:
            handle.seek(size - block)
            tail = handle.read(block)
            lines = tail.rstrip(b"\n").split(b"\n")
            if len(lines) > 1 or block == size:
                return sha256_bytes(lines[-1])
            block = min(size, block * 2)


def append(path: Path, event: str, actor: str, **data: Any) -> Dict[str, Any]:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    record = {"at": utc_now(), "event": event, "actor": actor, "prev": _last_hash(path), **data}
    line = json.dumps(record, ensure_ascii=False, sort_keys=False)
    with open(path, "a", encoding="utf-8") as handle:
        handle.write(line + "\n")
        handle.flush()
    return record


def read(path: Path) -> Iterator[Dict[str, Any]]:
    path = Path(path)
    if not path.exists():
        return
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            if line.strip():
                yield json.loads(line)


def tail(path: Path, count: int = 50) -> List[Dict[str, Any]]:
    events = list(read(path))
    return events[-count:]


def verify_chain(path: Path) -> List[str]:
    errors: List[str] = []
    path = Path(path)
    if not path.exists():
        return errors
    previous = GENESIS
    with open(path, "rb") as handle:
        for number, raw in enumerate(handle, start=1):
            line = raw.rstrip(b"\n")
            if not line:
                continue
            try:
                record = json.loads(line)
            except ValueError:
                errors.append(f"journal line {number}: not JSON")
                previous = sha256_bytes(line)
                continue
            if record.get("prev") != previous:
                errors.append(f"journal line {number}: hash chain broken")
            previous = sha256_bytes(line)
    return errors
