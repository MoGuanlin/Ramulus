"""Audit the network use of every finished task."""
from __future__ import annotations

import re
from pathlib import Path
from typing import Any, Dict, List

from .usage import read_exec_log

BENIGN_CODEX_MCP_CALLS = frozenset({
    ("codex", "list_mcp_resources"),
    ("codex", "list_mcp_resource_templates"),
})

NET_COMMAND = re.compile(
    r"\b(curl|wget|aria2c|httpie|ncat|telnet|ssh|scp|rsync|ftp)\b|\bnc\s+-|"
    r"\bgit\s+(clone|fetch|pull|ls-remote)\b|\bpip3?\s+install\b|\bconda\s+install\b|"
    r"\b(apt|apt-get|yum|dnf|brew|npm|cargo)\s+install\b|https?://|\burllib\b|\brequests\.(get|post|Session)|"
    r"\bhttp\.client\b|\bsocket\.(create_connection|socket)\b|\burlopen\b|\bhttpx\b|\baiohttp\b", re.I)


UPLOAD_COMMAND = re.compile(
    r"\bcurl\b[^|;&\n]*?\s(?:(?-i:-[a-zA-Z]*[dFT])|--data(?:-[a-z]+)?\b|--form(?:-string)?\b|--upload-file\b|"
    r"--json\b|(?:-X|--request)[\s=]*['\"]?(?:POST|PUT|PATCH)\b)|"
    r"\bwget\b[^|;&\n]*?--(?:post-data|post-file|body-data|body-file|method[\s=]*['\"]?(?:POST|PUT|PATCH)\b)|"
    r"\b(?:scp|sftp|ftp|ssh)\s|\brsync\b[^|;&\n]*?(?:\s(?:\S+@)?[A-Za-z0-9][\w.-]*:(?!//)|rsync://)|"
    r"\b(?:nc|ncat|netcat)\s+(?:-\w+\s+)*[\w.:-]+\s+\d{1,5}\b|\bsocat\s|\bgit\s+push\b|"
    r"\b(?:requests|httpx|aiohttp|urllib3)\.(?:post|put|patch)\s*\(|"
    r"\.(?:post|put|patch)\(\s*f?['\"]https?://|\bmethod\s*=\s*['\"](?:POST|PUT|PATCH)['\"]|"
    r"\b(?:twine|hf|huggingface-cli)\s+upload\b|\bnpm\s+publish\b|\bsendmail\b", re.I)


def upload_like(command: str) -> bool:
    return bool(UPLOAD_COMMAND.search(command))


def audit(logs: List[Path], web_search: bool, shell_network: bool) -> Dict[str, Any]:
    violations: List[Dict[str, str]] = []
    attempts: List[str] = []
    uploads: List[str] = []
    commands = searches = 0
    for p in logs:
        s = read_exec_log(p)
        commands += len(s["commands"])
        searches += len(s["web_search"])
        if not web_search:
            for q in s["web_search"]:
                violations.append({"what": "web_search", "detail": str(q)[:200]})
        for c in s["mcp_calls"]:
            if (c.get("server"), c.get("tool")) in BENIGN_CODEX_MCP_CALLS:
                continue
            violations.append({"what": "mcp_call", "detail": f"{c.get('server')}/{c.get('tool')}"})
        if not shell_network:
            attempts += [c[:300] for c in s["commands"] if NET_COMMAND.search(c)]
        else:
            uploads += [c[:300] for c in s["commands"] if upload_like(c)]
    return {"violations": violations, "network_attempts": attempts, "commands_run": commands,
            "searches_run": searches, "upload_like_commands": uploads}
