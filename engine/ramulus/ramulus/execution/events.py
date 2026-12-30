"""Reading a child's ``codex exec --json`` event log."""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional

SPAWN_ITEM_MARKERS = ("collab", "spawn_agent", "agent_spawn", "subagent", "sub_agent")
SPAWN_TOOL_NAMES = {"spawn_agent", "followup_task", "fork_thread", "create_agent"}


@dataclass
class LogAnalysis:
    session_id: Optional[str] = None
    capacity_error: bool = False
    fatal_error: bool = False
    spawn_attempt: bool = False
    failed: bool = False
    errors: List[str] = field(default_factory=list)
    spawn_evidence: List[str] = field(default_factory=list)
    lines: int = 0


def iter_events(path: Path, start_line: int = 0) -> Iterable[Dict[str, Any]]:
    if not Path(path).exists():
        return
    with open(path, encoding="utf-8", errors="replace") as handle:
        for number, line in enumerate(handle):
            if number < start_line:
                continue
            line = line.strip()
            if not line.startswith("{"):
                continue
            try:
                yield json.loads(line)
            except ValueError:
                continue


def _item(event: Dict[str, Any]) -> Dict[str, Any]:
    item = event.get("item")
    return item if isinstance(item, dict) else {}


def is_spawn_event(event: Dict[str, Any]) -> bool:
    kind = str(event.get("type", "")).lower()
    if any(marker in kind for marker in ("collab", "agent_spawn")):
        return True
    item = _item(event)
    item_type = str(item.get("type", "") or item.get("item_type", "")).lower()
    if any(marker in item_type for marker in SPAWN_ITEM_MARKERS):
        return True
    for key in ("tool", "name", "tool_name"):
        if str(item.get(key, "")).lower() in SPAWN_TOOL_NAMES:
            return True
    return False


def error_messages(event: Dict[str, Any]) -> List[str]:
    out: List[str] = []
    kind = str(event.get("type", ""))
    if kind in ("error", "turn.failed", "thread.error"):
        message = event.get("message") or (event.get("error") or {}).get("message") if isinstance(event.get("error"), dict) else event.get("message")
        if message:
            out.append(str(message))
        elif event.get("error"):
            out.append(json.dumps(event["error"]))
    item = _item(event)
    if str(item.get("type", "")) == "error" and item.get("message"):
        out.append(str(item["message"]))
    return out


def analyze(path: Path, capacity_patterns: Iterable[str], stderr_path: Optional[Path] = None,
            fatal_patterns: Iterable[str] = ()) -> LogAnalysis:
    result = LogAnalysis()
    patterns = [re.compile(p, re.I) for p in capacity_patterns]
    fatal = [re.compile(p, re.I) for p in fatal_patterns]
    for event in iter_events(path):
        result.lines += 1
        kind = str(event.get("type", ""))
        if kind == "thread.started" and result.session_id is None:
            result.session_id = event.get("thread_id") or event.get("session_id")
        if kind == "turn.failed":
            result.failed = True
        if is_spawn_event(event):
            result.spawn_attempt = True
            result.spawn_evidence.append(json.dumps(event)[:400])
        result.errors.extend(error_messages(event))
    texts = list(result.errors)
    if stderr_path and Path(stderr_path).exists():
        texts.append(Path(stderr_path).read_text(encoding="utf-8", errors="replace")[-8000:])
    result.fatal_error = any(p.search(text) for p in fatal for text in texts)
    result.capacity_error = not result.fatal_error and any(p.search(text) for p in patterns for text in texts)
    return result
