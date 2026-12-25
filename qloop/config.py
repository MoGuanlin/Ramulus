"""Configuration loader and validator for ``config/loop.json`` and the API key slot."""
from __future__ import annotations

import json
import os
import re
from pathlib import Path
from typing import Any, Dict, List, Optional

PKG_ROOT = Path(__file__).resolve().parents[1]
ROLES = ("proposer", "scout", "explorer", "checker", "judge", "reviser")
ROLE_LABELS = {"proposer": "Proposer", "scout": "Literature Scout", "explorer": "Explorer",
               "checker": "Checker", "judge": "Judge", "reviser": "Reviser"}
KIND_ROLE = {"screen": "judge", "sharpen": "proposer", "auditor": "checker"}
TASK_KINDS = ("proposer", "screen", "sharpen", "scout", "explorer", "checker", "auditor", "judge", "reviser")
KIND_LABELS = dict(ROLE_LABELS, screen="Screen", sharpen="Sharpen", auditor="Second Check")
SETUP_ROLE = "setup"
SETUP_DEFAULTS = {"effort": "max", "web_search": True, "shell_network": True, "timeout_minutes": None}
SETUP_KINDS = {"surveyor": "scout", "editor": "reviser", "critic": "scout", "pack_revise": "reviser",
               "controls_author": "reviser", "controls_check": "reviser", "report": "reviser"}
SETUP_KIND_LABELS = {"surveyor": "Surveyor", "editor": "Editor", "critic": "Critic", "pack_revise": "Pack Reviser",
                     "controls_author": "Controls Author", "controls_check": "Controls Checker", "report": "Report Author"}
TASK_KINDS = TASK_KINDS + tuple(SETUP_KINDS)
KIND_LABELS.update(SETUP_KIND_LABELS)
INNER_KINDS = ("inner_setup", "inner_job", "inner_report")
KIND_ROLE.update({k: "explorer" for k in INNER_KINDS})
TASK_KINDS = TASK_KINDS + INNER_KINDS
ENGINE_TASK_KINDS = ("inner_setup", "inner_selector", "inner_construction", "inner_check", "inner_root")
KIND_LABELS.update({"inner_setup": "Inner Setup", "inner_job": "Inner Research Job", "inner_report": "Inner Report",
                    "inner_selector": "Inner Route Selection", "inner_construction": "Inner Construction",
                    "inner_check": "Inner Check", "inner_root": "Inner Root", "probe": "Inner Probe"})
EXPLORE_WITH = ("explorer", "ramulus", "both")
AT_BUDGET = ("finish", "stop")
INNER_LIMIT_KEYS = ("max_children", "max_open_nodes", "min_open_nodes")
ENGINE_ROLES = ("root", "route_selector", "constructor", "checker", "problem_setup")
INNER_DEFAULTS: Dict[str, Any] = {
    "explore_with": "explorer", "engine_dir": "engine/ramulus-v6", "skip_types": ["E"], "probe_tasks": 15,
    "at_budget": "finish", "limits": {"max_children": 4, "max_open_nodes": 6, "min_open_nodes": 1},
    "parallel_probes": 2, "models": None, "efforts": None, "sandbox": None, "web_search": None,
    "child_network": None, "engine_mcp_required": True, "setup_redrafts": 1, "root_restarts": 3,
    "root_grace_seconds": 300, "stop_stuck_jobs": True, "stuck_job_stops": 2, "poll_seconds": 15,
    "view_max_file_mb": 20, "expand_tasks": None,
    "expand_limits": {"max_children": 6, "max_open_nodes": 10, "min_open_nodes": 1},
    "probe_baselines": ["statement"], "probe_auto_approve": True, "expand_auto_approve": False, "controls": False,
    "setup_fallback": False, "require_accepted": True,
    "fruitless_job_exits": 6, "allow_engine_change": False}
INNER_BOOLS = ("engine_mcp_required", "stop_stuck_jobs", "probe_auto_approve", "expand_auto_approve", "controls",
               "setup_fallback", "require_accepted", "allow_engine_change")
CONTEXT_BASELINE = "context"
STATEMENT_BASELINE = "statement"
RESERVED_EXPLORER = "ramulus"
EMPTY_BASELINES = ("inner.probe_baselines cannot be empty: the engine requires at least one baseline document. "
                   f'To provide no literature, set it to ["{STATEMENT_BASELINE}"] '
                   "(passes only the question statement as the baseline, which is the default)")
EFFORTS = ("low", "medium", "high", "xhigh", "max")
RECORD_MAX_FILE_MB = 50
LOOP_DEFAULTS = {"loops": 7, "empirical_every": 3, "max_reproposals": 2, "candidates": 5, "free_every": 0}
EMPIRICAL_MARKS = "marks"
LOOP_SWITCHES = {"screen": True, "second_check": True}
LEGACY_LOOP_KEYS = ("proposer_tasks", "questions_per_task", "empirical_per_task", "improve_top_k",
                    "fresh_proposer_tasks_per_round")
EXPLORER_MAX_DOWNLOAD_GB = 20
GPU_CHOICES = ("auto", True, False)
KEY_VAR = "CODEX_API_KEY"
SANDBOX_MODES = ("workspace-write", "danger-full-access")
_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")


class ConfigError(Exception):
    pass


def config_path() -> Path:
    return Path(os.environ.get("QLOOP_CONFIG") or PKG_ROOT / "config" / "loop.json")


def load(path: Path | str | None = None) -> Dict[str, Any]:
    path = Path(path) if path else config_path()
    try:
        cfg = json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise ConfigError(f"Configuration file not found: {path}") from exc
    except json.JSONDecodeError as exc:
        raise ConfigError(f"Configuration file {path} is not valid JSON: {exc}") from exc
    cfg["_path"] = str(path)
    if "seeds_dir" in cfg and "topic_dir" not in cfg:
        raise ConfigError(
            f'Configuration file {path} still uses legacy "seeds_dir" instead of "topic_dir": '
            'replace "seeds_dir": "seeds/dt-llm" with "topic_dir": "topics/dt-llm"; '
            "custom seed folders also need brief.md and topic.md to work as topic packs (see topics/README.md)."
        )
    check(cfg)
    return cfg


def _pos_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool) and v > 0


def _nonneg_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool) and v >= 0


def _num(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool)


def cap(cfg: Dict[str, Any], key: str) -> Optional[float]:
    v = (cfg.get("budget") or {}).get(key)
    return None if v is None else (int(v) if key == "max_tasks" else float(v))


def cap_text(v: Optional[float], unit: str = "USD") -> str:
    if v is None:
        return "no cap"
    return f"cap {v:g} {unit}".strip()


def normalize(cfg: Dict[str, Any]) -> None:
    problems = []
    if "model" in cfg:
        if "models" in cfg:
            problems.append("Use either 'model' or 'models', not both ('model' is a legacy alias for models.default)")
        else:
            cfg["models"] = {"default": cfg.pop("model")}
            cfg.setdefault("_legacy", []).append("model")
    if "online" in cfg:
        if "web_search" in cfg or "shell_network" in cfg:
            problems.append("Use either 'online' or 'web_search'/'shell_network', not both "
                            "('online' is a legacy alias setting both to the same values)")
        elif isinstance(cfg["online"], dict):
            online = cfg.pop("online")
            cfg["web_search"], cfg["shell_network"] = dict(online), dict(online)
            cfg.setdefault("_legacy", []).append("online")
    if cfg.get("sandbox_mode", "workspace-write") not in SANDBOX_MODES:
        problems.append("sandbox_mode must be 'workspace-write' or 'danger-full-access'")
    if problems:
        raise ConfigError("Invalid configuration:\n  - " + "\n  - ".join(problems))


def check(cfg: Dict[str, Any]) -> None:
    normalize(cfg)
    problems = []
    prices = cfg.get("prices_usd_per_million_tokens") or {}
    models = cfg.get("models")
    if not isinstance(models, dict) or not models:
        problems.append('models is missing: set "default" (and optional per-role overrides), '
                        'for example {"default": "gpt-6.3-astra", "scout": "gpt-6.2-sol"}')
        models = {}
    else:
        for key, v in models.items():
            if key != "default" and key not in ROLES + (SETUP_ROLE,):
                problems.append(f"models.{key} is not a recognized role (allowed: default, {', '.join(ROLES)}, {SETUP_ROLE})")
            if not isinstance(v, str) or not v.strip():
                problems.append(f"models.{key} must be a non-empty model name")
        missing = [r for r in ROLES if not models.get(r) and not models.get("default")]
        if missing:
            problems.append(f"models has no 'default' and no model set for: {', '.join(missing)}")
    checked = set()
    for role in ROLES:
        m = models.get(role) or models.get("default")
        if not isinstance(m, str) or not m:
            continue
        if m not in prices:
            if m not in checked:
                problems.append(f"Model {m} is missing from prices_usd_per_million_tokens")
            checked.add(m)
            continue
        p = prices[m]
        if m not in checked:
            for key in ("input", "cached_input", "output"):
                if not _num(p.get(key)):
                    problems.append(f"Model {m} pricing is missing numeric '{key}'")
            checked.add(m)
        est = p.get("task_estimate_usd")
        if not isinstance(est, dict) or not _num(est.get(role)):
            problems.append(f"Model {m} task_estimate_usd is missing a numeric estimate for role '{role}'")
    sm = models.get(SETUP_ROLE) or models.get("default")
    if isinstance(sm, str) and sm and sm not in prices and sm not in checked:
        problems.append(f"Model {sm} (used by setup) is missing from prices_usd_per_million_tokens")
    for m, p in prices.items() if isinstance(prices, dict) else []:
        est = p.get("task_estimate_usd") if isinstance(p, dict) else None
        for kind in KIND_ROLE:
            if isinstance(est, dict) and kind in est and not _num(est[kind]):
                problems.append(f"Model {m} task_estimate_usd.{kind} must be numeric (omit to fall back to {KIND_ROLE[kind]})")
        for kind, fallback in SETUP_KINDS.items():
            if isinstance(est, dict) and kind in est and not _num(est[kind]):
                problems.append(f"Model {m} task_estimate_usd.{kind} must be numeric (omit to fall back to {fallback})")
        for key in (est or {}) if isinstance(est, dict) else []:
            if key not in TASK_KINDS:
                problems.append(f"Model {m} task_estimate_usd.{key} is not a valid task kind (allowed: {', '.join(TASK_KINDS)})")
    for table in ("effort", "web_search", "shell_network", "timeout_minutes"):
        t = cfg.get(table)
        if not isinstance(t, dict):
            problems.append(f"{table} must be a mapping keyed by role ({', '.join(ROLES)})")
            continue
        for role in ROLES:
            if role not in t:
                problems.append(f"{table} is missing role '{role}'")
        for role in t:
            if role not in ROLES and role != SETUP_ROLE:
                problems.append(f"{table}.{role} is not a recognized role")
    for role, v in (cfg.get("effort") or {}).items():
        if v not in EFFORTS:
            problems.append(f"effort.{role} must be one of {', '.join(EFFORTS)} (got {v!r})")
    for table in ("web_search", "shell_network"):
        for role, v in (cfg.get(table) or {}).items() if isinstance(cfg.get(table), dict) else []:
            if not isinstance(v, bool):
                problems.append(f"{table}.{role} must be true or false")
    for role, v in (cfg.get("timeout_minutes") or {}).items():
        if v is not None and (not _num(v) or v <= 0):
            problems.append(f"timeout_minutes.{role} must be a positive number (minutes) or null for no limit")
    budget = cfg.get("budget")
    if budget is None:
        budget = cfg["budget"] = {}
    if not isinstance(budget, dict):
        problems.append("budget must be an object (use null or omit keys for no cap)")
        budget = {}
    for key, what in (("max_usd", "max USD per run"), ("rescore_max_usd", "max USD per rescore"),
                      ("controls_max_usd", "max USD for controls"), ("setup_max_usd", "max USD for topic pack setup"),
                      ("expand_max_usd", "max USD per expansion")):
        v = budget.get(key)
        if v is not None and (not _num(v) or v <= 0):
            problems.append(f"budget.{key} must be a positive number ({what}) or null for no cap")
    if budget.get("max_tasks") is not None and not _pos_int(budget["max_tasks"]):
        problems.append("budget.max_tasks must be a positive integer (max tasks per run) or null for no cap")
    loop = cfg.get("loop") or {}
    if not _nonneg_int(loop.get("rounds")):
        problems.append("loop.rounds must be a non-negative integer (max revision rounds per loop)")
    if not _pos_int(loop.get("variants_per_revision")):
        problems.append("loop.variants_per_revision must be a positive integer (variants written per revision)")
    if "loops" in loop and not _pos_int(loop["loops"]):
        problems.append("loop.loops must be a positive integer (parallel question loops)")
    if "empirical_every" in loop and not (_nonneg_int(loop["empirical_every"]) or loop["empirical_every"] == EMPIRICAL_MARKS):
        problems.append('loop.empirical_every must be "marks" (follow [E] marks in the domain map) or a non-negative '
                        "integer (every N-th loop proposes an empirical hypothesis; 0 = none, 1 = all)")
    if "free_every" in loop and not _nonneg_int(loop["free_every"]):
        problems.append("loop.free_every must be a non-negative integer (every N-th loop runs without the map; 0 = none)")
    if "max_reproposals" in loop and not _nonneg_int(loop["max_reproposals"]):
        problems.append("loop.max_reproposals must be a non-negative integer (max re-proposals after a duplicate)")
    if "candidates" in loop and not _pos_int(loop["candidates"]):
        problems.append("loop.candidates must be a positive integer (candidates generated in the first proposing step)")
    for key, what in (("screen", "whether an impact judge screens candidates"),
                      ("second_check", "whether settled theory questions receive a second independent check")):
        if key in loop and not isinstance(loop[key], bool):
            problems.append(f"loop.{key} must be true or false ({what})")
    if loop.get("min_score_to_improve") is not None and not _num(loop.get("min_score_to_improve")):
        problems.append("loop.min_score_to_improve must be numeric or null for no threshold")
    for key in ("stop_improving_at", "dedupe_threshold"):
        if not _num(loop.get(key)):
            problems.append(f"loop.{key} must be numeric")
    ex = loop.get("explorers")
    if not isinstance(ex, list) or not ex or any(not isinstance(x, str) or not re.match(r"^[a-z0-9_-]+$", x) for x in ex):
        problems.append("loop.explorers must be a non-empty list of explorer prompt filenames under prompts/ "
                        "(without .md, using lowercase letters, digits, underscores, and hyphens)")
    elif RESERVED_EXPLORER in ex:
        problems.append(f'loop.explorers cannot include "{RESERVED_EXPLORER}": that name is reserved for inner-layer '
                        "probes in exploration records; choose a different explorer name")
    skip = loop.get("skip_exploration_if", [])
    if not isinstance(skip, list) or any(x not in ("ANSWERED", "POSED_OPEN", "PARTIAL", "NEW", "ILL_POSED") for x in skip):
        problems.append("loop.skip_exploration_if may only contain scout verdicts: ANSWERED, POSED_OPEN, PARTIAL, NEW, ILL_POSED")
    if not _pos_int(cfg.get("parallel")):
        problems.append("parallel must be a positive integer (concurrent Codex tasks)")
    if not _pos_int(cfg.get("max_attempts_per_task", 3)):
        problems.append("max_attempts_per_task must be a positive integer")
    if cfg.get("cache_write_assumption", "30m") not in ("30m", "12h", "none"):
        problems.append("cache_write_assumption must be '30m', '12h', or 'none'")
    if not _num(cfg.get("cost_multiplier", 1.0)) or cfg.get("cost_multiplier", 1.0) <= 0:
        problems.append("cost_multiplier must be a positive number")
    if not isinstance(cfg.get("explorer_data_dir", ""), str):
        problems.append("explorer_data_dir must be a folder path string (or empty string if unused)")
    gb = cfg.get("explorer_max_download_gb", EXPLORER_MAX_DOWNLOAD_GB)
    if not _num(gb) or gb <= 0:
        problems.append("explorer_max_download_gb must be a positive number (max total download size in GB for explorers)")
    choice = cfg.get("explorer_gpu", "auto")
    if not (choice == "auto" or choice is True or choice is False):
        problems.append('explorer_gpu must be "auto" (from the latest doctor check), true, or false')
    stop = cfg.get("stop", {})
    if stop is None:
        stop = {}
    if not isinstance(stop, dict):
        problems.append('stop must be an object, e.g. {"stuck_minutes": 60}')
        stop = {}
    for key in stop:
        if key != "stuck_minutes":
            problems.append(f"Unrecognized key stop.{key} (only 'stuck_minutes' is supported)")
    v = stop.get("stuck_minutes")
    if v is not None and (not _num(v) or v <= 0):
        problems.append("stop.stuck_minutes must be a positive number (idle minutes before stopping a stuck task) or null")
    rm = cfg.get("record_max_file_mb", RECORD_MAX_FILE_MB)
    if rm is not None and (not _num(rm) or rm <= 0):
        problems.append("record_max_file_mb must be a positive number (max per-file MB copied into task records) or null")
    problems += inner_problems(cfg)
    if problems:
        raise ConfigError("Invalid configuration:\n  - " + "\n  - ".join(problems))


def inner_settings(cfg: Dict[str, Any]) -> Dict[str, Any]:
    raw = cfg.get("inner")
    out = json.loads(json.dumps(INNER_DEFAULTS))
    if isinstance(raw, dict):
        for k, v in raw.items():
            if k.startswith("_"):
                continue
            if k in ("limits", "expand_limits") and isinstance(v, dict):
                out[k] = dict(out[k], **v)
            else:
                out[k] = v
    return out


def _limits_problems(name: str, v: Any) -> List[str]:
    if not isinstance(v, dict):
        return [f'inner.{name} must be an object: {{"max_children": 4, "max_open_nodes": 6, "min_open_nodes": 1}}']
    out = []
    for key in v:
        if key not in INNER_LIMIT_KEYS:
            out.append(f"Unrecognized key inner.{name}.{key} (allowed: {', '.join(INNER_LIMIT_KEYS)})")
    for key in INNER_LIMIT_KEYS:
        x = v.get(key, INNER_DEFAULTS[name][key])
        if key == "min_open_nodes":
            if not _nonneg_int(x):
                out.append(f"inner.{name}.{key} must be a non-negative integer")
        elif not _pos_int(x):
            out.append(f"inner.{name}.{key} must be a positive integer")
    mx, mo, mn = (v.get(k, INNER_DEFAULTS[name][k]) for k in INNER_LIMIT_KEYS)
    if _pos_int(mo) and _nonneg_int(mn) and mn > mo:
        out.append(f"inner.{name}.min_open_nodes cannot exceed max_open_nodes")
    return out


def inner_problems(cfg: Dict[str, Any]) -> List[str]:
    raw = cfg.get("inner")
    if raw is None:
        return []
    if not isinstance(raw, dict):
        return ["inner must be an object (inner-layer settings; see README)"]
    out: List[str] = []
    for key in raw:
        if key not in INNER_DEFAULTS and not key.startswith("_"):
            out.append(f"Unrecognized key inner.{key} (allowed: {', '.join(INNER_DEFAULTS)})")
    s = inner_settings(cfg)
    if s["explore_with"] not in EXPLORE_WITH:
        out.append("inner.explore_with must be 'explorer' (single explorer), 'ramulus' (inner probe only), or 'both'")
    if not isinstance(s["engine_dir"], str) or not s["engine_dir"].strip():
        out.append("inner.engine_dir must be a non-empty engine directory path (relative to package root or absolute)")
    if not isinstance(s["skip_types"], list) or any(not isinstance(t, str) or t not in "FCAXKE" or len(t) != 1
                                                    for t in s["skip_types"]):
        out.append("inner.skip_types must be a list of single-letter question types (F, C, A, X, K, E)")
    if s["probe_tasks"] is not None and not _pos_int(s["probe_tasks"]):
        out.append("inner.probe_tasks must be a positive integer (max research jobs per probe) or null")
    if s["at_budget"] not in AT_BUDGET:
        out.append("inner.at_budget must be 'finish' (let running jobs complete) or 'stop' (halt running jobs)")
    out += _limits_problems("limits", s["limits"]) + _limits_problems("expand_limits", s["expand_limits"])
    for key, what in (("parallel_probes", "max concurrent probes"), ("setup_redrafts", None),
                      ("root_restarts", "consecutive root exits before closing"),
                      ("stuck_job_stops", "stuck stops on the same job before closing"),
                      ("poll_seconds", "polling interval in seconds")):
        v = s[key]
        if key == "setup_redrafts":
            if not _nonneg_int(v):
                out.append("inner.setup_redrafts must be a non-negative integer (max setup redrafts after invalid drafts)")
        elif not (_pos_int(v) if key != "poll_seconds" else (_num(v) and v > 0)):
            out.append(f"inner.{key} must be a positive {'number' if key == 'poll_seconds' else 'integer'} ({what})")
    for key, what in (("root_grace_seconds", "seconds to let the root exit cleanly after pause"),
                      ("view_max_file_mb", "max per-file MB in the campaign view copied for the report task")):
        v = s[key]
        if not _num(v) or v < 0:
            out.append(f"inner.{key} must be a non-negative number ({what})")
    if s["expand_tasks"] is not None and not _pos_int(s["expand_tasks"]):
        out.append("inner.expand_tasks must be a positive integer (max research jobs for expansion) or null")
    for key in INNER_BOOLS:
        if not isinstance(s[key], bool):
            out.append(f"inner.{key} must be true or false")
    pb = s["probe_baselines"]
    if not isinstance(pb, list) or any(not isinstance(x, str) or not x.strip() for x in pb):
        out.append("inner.probe_baselines must be a list of file paths (relative to package root or absolute), "
                   f'"{STATEMENT_BASELINE}" (use the question statement as baseline; default), '
                   f'or "{CONTEXT_BASELINE}" (use the question background document as baseline)')
    elif len(set(pb)) != len(pb):
        out.append("inner.probe_baselines contains duplicate entries")
    fx = s["fruitless_job_exits"]
    if fx is not None and not _pos_int(fx):
        out.append("inner.fruitless_job_exits must be a positive integer (consecutive empty exits before stopping) or null")
    for key in ("web_search", "child_network"):
        if s[key] is not None and not isinstance(s[key], bool):
            out.append(f"inner.{key} must be true, false, or null (inherit from explorer)")
    prices = cfg.get("prices_usd_per_million_tokens") or {}
    for key, allowed in (("models", None), ("efforts", EFFORTS)):
        v = s[key]
        if v is None:
            continue
        table = v if isinstance(v, dict) else None
        if isinstance(v, str):
            table = {r: v for r in ENGINE_ROLES}
        if table is None:
            out.append(f"inner.{key} must be null (inherit from explorer), a single string for all engine roles, "
                       f"or a mapping keyed by engine role ({', '.join(ENGINE_ROLES)})")
            continue
        for role, x in table.items():
            if role not in ENGINE_ROLES:
                out.append(f"inner.{key}.{role} is not an engine role (allowed: {', '.join(ENGINE_ROLES)})")
            elif allowed is not None and x not in allowed:
                out.append(f"inner.{key}.{role} must be one of {', '.join(allowed)}")
            elif allowed is None and (not isinstance(x, str) or not x.strip()):
                out.append(f"inner.{key}.{role} must be a non-empty model name")
            elif allowed is None and isinstance(prices, dict) and x not in prices:
                out.append(f"Model {x} (used by inner.models.{role}) is missing from prices_usd_per_million_tokens")
    sb = s["sandbox"]
    if sb is not None:
        if not isinstance(sb, dict) or set(sb) - {"root", "child"}:
            out.append('inner.sandbox must be null (inherit sandbox_mode) or {"root": "...", "child": "..."}')
        else:
            for k, x in sb.items():
                if x not in ("read-only", "workspace-write", "danger-full-access"):
                    out.append(f"inner.sandbox.{k} must be 'read-only', 'workspace-write', or 'danger-full-access'")
    return out


def explore_with(cfg: Dict[str, Any]) -> str:
    return inner_settings(cfg)["explore_with"]


def inner_model(cfg: Dict[str, Any], role: str) -> str:
    v = inner_settings(cfg)["models"]
    if isinstance(v, str) and v.strip():
        return v
    if isinstance(v, dict) and v.get(role):
        return v[role]
    return role_model(cfg, "explorer")


def inner_effort(cfg: Dict[str, Any], role: str) -> str:
    v = inner_settings(cfg)["efforts"]
    if isinstance(v, str) and v.strip():
        return v
    if isinstance(v, dict) and v.get(role):
        return v[role]
    return role_effort(cfg, "explorer")


def role_model(cfg: Dict[str, Any], role: str) -> str:
    models = cfg.get("models") or {}
    return models.get(role) or models["default"]


def _setting(cfg: Dict[str, Any], table: str, role: str) -> Any:
    t = cfg.get(table) or {}
    if role == SETUP_ROLE and role not in t:
        return SETUP_DEFAULTS[table]
    return t[role]


def role_effort(cfg: Dict[str, Any], role: str) -> str:
    return _setting(cfg, "effort", role)


def web_search(cfg: Dict[str, Any], role: str) -> bool:
    return bool(_setting(cfg, "web_search", role))


def shell_network(cfg: Dict[str, Any], role: str) -> bool:
    return bool(_setting(cfg, "shell_network", role))


def timeout(cfg: Dict[str, Any], role: str) -> Optional[float]:
    v = (cfg.get("timeout_minutes") or {}).get(role)
    return None if v is None else float(v)


def stuck_minutes(cfg: Dict[str, Any]) -> Optional[float]:
    v = (cfg.get("stop") or {}).get("stuck_minutes")
    return None if v is None else float(v)


def stop_text(cfg: Dict[str, Any]) -> str:
    limits = {r: timeout(cfg, r) for r in ROLES}
    set_ = [f"{ROLE_LABELS[r]} {m:g} min" for r, m in limits.items() if m is not None]
    parts = [
        "stopped at time limit (" + ", ".join(set_) + ")"
        + ("; no time limit for other roles" if len(set_) < len(ROLES) else "")
        if set_ else "no time limit"
    ]
    stuck = stuck_minutes(cfg)
    if stuck is not None:
        parts.append(
            f"stopped as stuck after {stuck:g} min with no activity "
            "(no changes to logs, session files, or workspace; no CPU, disk I/O, or socket traffic)"
        )
    else:
        parts.append("stuck detection disabled")
    return ("; ".join(parts)
            + ". Stopped explorations salvage their last saved report; other roles retry on stuck or "
              "time-limit stops, whereas tasks stopped via stop-task are not retried in the same command.")


def stop_rule_text(rule: Optional[str], cfg: Dict[str, Any], limit_minutes: Optional[float] = None) -> str:
    if rule == "stuck":
        stuck = stuck_minutes(cfg)
        return f"stuck (no activity for {stuck:g} min)" if stuck is not None else "stuck"
    if rule == "hard_limit":
        return f"time limit reached ({limit_minutes:g} min)" if limit_minutes is not None else "time limit reached"
    if rule == "by_hand":
        return "stopped manually (stop-task)"
    return ""


TIME_RULE_FREE = "There is no time limit: take the time the work needs."
TIME_RULE_STUCK = (TIME_RULE_FREE + " The only automatic stop is for a task that has shown no activity of any kind "
                   "for {m} minutes, which is taken to mean that it is stuck.")
TIME_RULE_LIMIT = ("You have about {n} minutes of wall-clock time; the task is ended without warning when they "
                   "run out.")


def time_rule(cfg: Dict[str, Any], minutes: Optional[float]) -> str:
    if minutes is not None:
        return TIME_RULE_LIMIT.format(n=time_limit(minutes))
    stuck = stuck_minutes(cfg)
    return TIME_RULE_FREE if stuck is None else TIME_RULE_STUCK.format(m=f"{stuck:g}")


def time_values(cfg: Dict[str, Any], minutes: Optional[float]) -> Dict[str, Any]:
    return {"time_rule": time_rule(cfg, minutes),
            "time_limit_minutes": None if minutes is None else time_limit(minutes)}


def record_max_bytes(cfg: Dict[str, Any]) -> Optional[int]:
    v = cfg.get("record_max_file_mb", RECORD_MAX_FILE_MB)
    return None if v is None else int(float(v) * 1024 * 1024)


def time_limit(timeout_minutes: float) -> int:
    return max(5, int(float(timeout_minutes) - 5))


def models_in_use(cfg: Dict[str, Any]) -> List[str]:
    out: List[str] = []
    for role in ROLES:
        m = role_model(cfg, role)
        if m not in out:
            out.append(m)
    return out


def loop_setting(cfg: Dict[str, Any], key: str) -> int:
    v = (cfg.get("loop") or {}).get(key)
    return int(LOOP_DEFAULTS[key] if v is None else v)


def empirical_every(cfg: Dict[str, Any]) -> Any:
    v = (cfg.get("loop") or {}).get("empirical_every")
    if v == EMPIRICAL_MARKS:
        return EMPIRICAL_MARKS
    return int(LOOP_DEFAULTS["empirical_every"] if v is None else v)


def free_every(cfg: Dict[str, Any]) -> int:
    return loop_setting(cfg, "free_every")


def loop_switch(cfg: Dict[str, Any], key: str) -> bool:
    v = (cfg.get("loop") or {}).get(key)
    return bool(LOOP_SWITCHES[key] if v is None else v)


def loops(cfg: Dict[str, Any]) -> int:
    return loop_setting(cfg, "loops")


def empirical(cfg: Dict[str, Any], k: int) -> bool:
    every = empirical_every(cfg)
    return every != EMPIRICAL_MARKS and every > 0 and k % every == 0


def min_score_to_improve(cfg: Dict[str, Any]) -> Optional[float]:
    v = (cfg.get("loop") or {}).get("min_score_to_improve")
    return None if v is None else float(v)


def legacy_loop_keys(cfg: Dict[str, Any]) -> List[str]:
    return [k for k in LEGACY_LOOP_KEYS if k in (cfg.get("loop") or {})]


def legacy_text(keys: List[str]) -> str:
    return (f"Obsolete loop key(s) {', '.join(keys)} have no effect "
            "(each loop proposes one question: use loop.loops, loop.empirical_every, and loop.rounds) "
            "and can be removed.")


def explorer_max_download_gb(cfg: Dict[str, Any]) -> float:
    return float(cfg.get("explorer_max_download_gb", EXPLORER_MAX_DOWNLOAD_GB))


def price(cfg: Dict[str, Any], model: str) -> Dict[str, Any]:
    table = cfg["prices_usd_per_million_tokens"]
    if model not in table:
        raise ConfigError(f"Model {model} is missing from prices_usd_per_million_tokens")
    p = dict(table[model])
    p.setdefault("cache_write_assumption", cfg.get("cache_write_assumption", "30m"))
    return p


def kind_role(kind: str) -> str:
    return KIND_ROLE.get(kind, kind)


def task_estimate(cfg: Dict[str, Any], kind: str, model: Optional[str] = None) -> float:
    if kind in SETUP_KINDS:
        model = model or role_model(cfg, SETUP_ROLE)
        keys = (kind, SETUP_KINDS[kind])
    else:
        role = kind_role(kind)
        model = model or role_model(cfg, role)
        keys = (kind, role)
    est = price(cfg, model).get("task_estimate_usd") or {}
    for key in keys:
        if _num(est.get(key)):
            return float(est[key])
    raise ConfigError(f"Model {model} task_estimate_usd is missing an estimate for '{keys[-1]}'")


def _dir(cfg: Dict[str, Any], key: str, env: str, default: str) -> Path:
    p = Path(os.environ.get(env) or cfg.get(key) or default)
    return p if p.is_absolute() else PKG_ROOT / p


def runs_dir(cfg: Dict[str, Any]) -> Path:
    return _dir(cfg, "runs_dir", "QLOOP_RUNS", "runs")


def prompts_dir(cfg: Dict[str, Any]) -> Path:
    return _dir(cfg, "prompts_dir", "QLOOP_PROMPTS", "prompts")


def topic_dir(cfg: Dict[str, Any]) -> Path:
    return _dir(cfg, "topic_dir", "QLOOP_TOPIC", "topics/dt-llm")


def topics_root() -> Path:
    return PKG_ROOT / "topics"


def explorer_data_dir(cfg: Dict[str, Any]) -> Optional[Path]:
    text = str(cfg.get("explorer_data_dir") or "").strip()
    if not text:
        return None
    p = Path(text).expanduser()
    return p if p.is_absolute() else PKG_ROOT / p


def codex_bin(cfg: Dict[str, Any]) -> str:
    return os.environ.get("QLOOP_CODEX_BIN") or cfg.get("codex_bin") or "codex"


def min_codex_version(cfg: Dict[str, Any]):
    text = cfg.get("min_codex_version")
    return tuple(int(x) for x in re.findall(r"\d+", text)[:3]) if text else None


def secrets_path() -> Path:
    return Path(os.environ.get("QLOOP_SECRETS") or PKG_ROOT / "config" / "secrets.env")


def read_secrets(path: Optional[Path] = None) -> Dict[str, str]:
    path = path or secrets_path()
    out: Dict[str, str] = {}
    try:
        text = path.read_text(encoding="utf-8")
    except OSError:
        return out
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        if line.startswith("export "):
            line = line[len("export "):].strip()
        name, _, value = line.partition("=")
        name, value = name.strip(), value.strip()
        if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
            value = value[1:-1]
        if _NAME.match(name) and value:
            out[name] = value
    return out


def codex_env_additions() -> Dict[str, str]:
    return {k: v for k, v in read_secrets().items() if not os.environ.get(k)}


def api_key_source() -> Optional[str]:
    if os.environ.get(KEY_VAR):
        return "env"
    if read_secrets().get(KEY_VAR):
        return "file"
    return None
