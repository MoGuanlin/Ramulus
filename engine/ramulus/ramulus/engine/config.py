"""Campaign configuration and mutable campaign-level state (``.ramulus/campaign.json``)."""

from __future__ import annotations

import copy
from typing import Any, Dict

from ..core.schema import DEFAULT_MAX_CHILDREN, DEFAULT_MAX_OPEN_NODES, DEFAULT_MIN_OPEN_NODES
from ..core.util import read_json, write_json
from ..core.workspace import Workspace

ROLES = ("root", "route_selector", "constructor", "checker", "problem_setup")

DEFAULT_CONFIG: Dict[str, Any] = {
    "version": 1,
    "pack_id": None,
    "title": None,
    "closure_claim_key": None,
    "workspace_path": None,
    "workspace_note": "",
    "created_at": None,
    "limits": {"max_children": DEFAULT_MAX_CHILDREN, "max_open_nodes": DEFAULT_MAX_OPEN_NODES,
               "min_open_nodes": DEFAULT_MIN_OPEN_NODES},
    "setup": None,
    "initialized": False,
    "paused": False,
    "closed": False,
    "closure_node": None,
    "closure_statement": None,
    "held_reports": [],
    "next_action": None,
    "codex": {
        "bin": "codex",
        "models": {role: None for role in ROLES},
        "efforts": {role: None for role in ROLES},
        "root_sandbox": "read-only",
        "child_sandbox": "workspace-write",
        "child_network_access": True,
        "web_search": "live",
        "extra_config": [],
    },
    "capacity": {
        "max_attempts": 20,
        "initial_delay_seconds": 30,
        "max_delay_seconds": 1800,
        "patterns": [
            r"\b429\b", r"rate.?limit", r"too many requests", r"overloaded",
            r"\bcapacity\b", r"\b503\b", r"\b529\b", r"service unavailable",
            r"server_is_overloaded", r"thread limit", r"agent limit",
            r"temporarily unavailable", r"try again later",
        ],
    },
    "runner": {
        "max_continuations": 2,
        "post_submit_grace_seconds": 300,
        "watchdog_interval_seconds": 5,
        "fatal_patterns": [
            r"\b401\b", r"unauthorized", r"not logged in", r"invalid api key", r"incorrect api key",
            r"authentication (?:failed|required)", r"error loading config", r"unknown (?:configuration|config) key",
        ],
    },
    "integrity": {"auto_restore": True},
    "sources": {
        "max_bytes": 100 * 1024 * 1024,
        "timeout_seconds": 120,
        "local_proxy_port": None,
        "allow_private_hosts": False,
    },
}


def merged(base: Dict[str, Any], override: Dict[str, Any]) -> Dict[str, Any]:
    result = copy.deepcopy(base)
    for key, value in (override or {}).items():
        if isinstance(value, dict) and isinstance(result.get(key), dict):
            result[key] = merged(result[key], value)
        else:
            result[key] = copy.deepcopy(value)
    return result


def load_config(ws: Workspace) -> Dict[str, Any]:
    data = read_json(ws.campaign_json, None)
    if data is None:
        raise FileNotFoundError(f"not a Ramulus campaign (no {ws.campaign_json})")
    return merged(DEFAULT_CONFIG, data)


def save_config(ws: Workspace, config: Dict[str, Any]) -> None:
    write_json(ws.campaign_json, config)
