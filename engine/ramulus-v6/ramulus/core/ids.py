"""Sequential identifiers and child identities."""

from __future__ import annotations

import json
from typing import Dict, Set

from .util import read_json, utc_now, write_json
from .workspace import Workspace

_PREFIX = {"node": "N", "selector": "S", "job": "J"}


class IdentityError(ValueError):
    pass


def _counters(ws: Workspace) -> Dict[str, int]:
    data = read_json(ws.counters, None)
    if data is None:
        data = {"node": 0, "selector": 0, "job": 0}
    return data


def peek(ws: Workspace, kind: str) -> str:
    return f"{_PREFIX[kind]}{_counters(ws)[kind]:04d}"


def allocate(ws: Workspace, kind: str) -> str:
    if kind not in _PREFIX:
        raise ValueError(f"unknown id kind {kind}")
    data = _counters(ws)
    value = data[kind]
    data[kind] = value + 1
    write_json(ws.counters, data)
    return f"{_PREFIX[kind]}{value:04d}"


def bump_past(ws: Workspace, kind: str, existing: str) -> None:
    data = _counters(ws)
    number = int(existing[1:])
    if data[kind] <= number:
        data[kind] = number + 1
        write_json(ws.counters, data)


def issued_identities(ws: Workspace) -> Set[str]:
    issued: Set[str] = set()
    if ws.identities.exists():
        for line in ws.identities.read_text(encoding="utf-8").splitlines():
            if line.strip():
                issued.add(json.loads(line)["identity"])
    return issued


def issue_identity(ws: Workspace, kind: str, job_id: str) -> str:
    identity = f"/root/{kind}_{job_id}"
    if identity in issued_identities(ws) or identity in {"root", "/root"}:
        raise IdentityError(f"identity {identity} was already issued; children are never reused")
    ws.identities.parent.mkdir(parents=True, exist_ok=True)
    with open(ws.identities, "a", encoding="utf-8") as handle:
        handle.write(json.dumps({"identity": identity, "job_id": job_id, "kind": kind,
                                 "issued_at": utc_now()}) + "\n")
    return identity
