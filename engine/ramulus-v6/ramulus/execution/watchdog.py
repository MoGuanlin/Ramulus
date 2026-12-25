"""Process-tree watchdog: detect a child that launches another Codex agent."""

from __future__ import annotations

import os
import signal
from pathlib import Path
from typing import Dict, List, Optional, Tuple


def _proc_table() -> Dict[int, Tuple[int, List[str]]]:
    table: Dict[int, Tuple[int, List[str]]] = {}
    proc = Path("/proc")
    if not proc.is_dir():
        return table
    for entry in proc.iterdir():
        if not entry.name.isdigit():
            continue
        try:
            stat = (entry / "stat").read_text()
            ppid = int(stat.rsplit(")", 1)[1].split()[1])
            argv = (entry / "cmdline").read_bytes().split(b"\0")
            table[int(entry.name)] = (ppid, [a.decode("utf-8", "replace") for a in argv if a])
        except (OSError, ValueError, IndexError):
            continue
    return table


def is_codex(argv: List[str]) -> bool:
    if not argv:
        return False
    first = os.path.basename(argv[0])
    if first == "codex-linux-sandbox" or "linux-sandbox" in first:
        return False
    if first in ("codex", "codex.js"):
        return True
    if first in ("node", "nodejs") and len(argv) > 1:
        return os.path.basename(argv[1]) in ("codex", "codex.js") or "@openai/codex" in argv[1]
    return False


def descendant_agents(root_pid: int) -> List[Tuple[int, List[str]]]:
    table = _proc_table()
    if root_pid not in table:
        return []
    children: Dict[int, List[int]] = {}
    for pid, (ppid, _) in table.items():
        children.setdefault(ppid, []).append(pid)
    found: List[Tuple[int, List[str]]] = []
    stack: List[Tuple[int, bool]] = [(root_pid, True)]
    while stack:
        pid, pure = stack.pop()
        for child in children.get(pid, []):
            argv = table[child][1]
            codex = is_codex(argv)
            if codex and not pure:
                found.append((child, argv))
            stack.append((child, pure and codex))
    return found


def kill(pid: int) -> Optional[str]:
    try:
        os.kill(pid, signal.SIGTERM)
        return None
    except ProcessLookupError:
        return "already gone"
    except PermissionError as exc:
        return str(exc)
