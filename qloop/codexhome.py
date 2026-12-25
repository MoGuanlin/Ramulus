"""The Codex home folder of a run, ``runs/<run>/codex_home``."""
from __future__ import annotations

import hashlib
import json
import os
import re
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from .config import ConfigError

_HEADER = re.compile(r"^\s*\[\[?\s*(?P<key>[^\[\]#]+?)\s*\]\]?\s*(?:#.*)?$")
_FIRST_KEY = re.compile(r"""\s*(?:"(?P<dq>[^"]*)"|'(?P<sq>[^']*)'|(?P<bare>[A-Za-z0-9_-]+))""")
_MCP_KEYVAL = re.compile(r"""^\s*(?:"mcp_servers"|'mcp_servers'|mcp_servers)\s*[.=]""")
_PROVIDER_KEYVAL = re.compile(r"""^\s*(?:"model_provider"|'model_provider'|model_provider)\s*=""")
_UNSAFE_ENDPOINT_KEYS = ("http_headers", "env_http_headers", "query_params", "experimental_bearer_token", "bearer_token")
_STANDARD_OPENAI_ENV_KEYS = ("", "OPENAI_API_KEY", "CODEX_API_KEY")


def user_home() -> Path:
    return Path(os.environ.get("CODEX_HOME") or Path.home() / ".codex")


def _first_key(dotted: str) -> Tuple[str, str]:
    parts = []
    rest = dotted
    for _ in range(2):
        m = _FIRST_KEY.match(rest)
        if not m:
            break
        parts.append(m.group("dq") if m.group("dq") is not None else
                     m.group("sq") if m.group("sq") is not None else m.group("bare"))
        rest = rest[m.end():].lstrip()
        if not rest.startswith("."):
            break
        rest = rest[1:]
    while len(parts) < 2:
        parts.append("")
    return parts[0], parts[1]


def _depth(line: str) -> int:
    d, quote, i = 0, "", 0
    while i < len(line):
        c = line[i]
        if quote:
            if c == "\\" and quote == '"':
                i += 2
                continue
            if c == quote:
                quote = ""
        elif c in "\"'":
            quote = c
        elif c == "#":
            break
        elif c in "[{":
            d += 1
        elif c in "]}":
            d -= 1
        i += 1
    return d


def strip_mcp(text: str) -> Tuple[str, List[str]]:
    out: List[str] = []
    removed: List[str] = []
    skipping, depth = False, 0
    for line in text.splitlines(keepends=True):
        if depth > 0:
            depth += _depth(line)
            continue
        m = _HEADER.match(line)
        if m:
            first, second = _first_key(m.group("key"))
            skipping = first == "mcp_servers"
            if skipping:
                removed.append(second or "mcp_servers")
                continue
            out.append(line)
            continue
        if skipping:
            continue
        if _MCP_KEYVAL.match(line):
            key = line.split("=", 1)[0]
            removed.append(_first_key(key.strip())[1] or "mcp_servers")
            depth = max(_depth(line.split("=", 1)[1]) if "=" in line else 0, 0)
            continue
        out.append(line)
    return "".join(out), sorted(set(removed))


def _parse_toml_scalar(raw: str) -> Any:
    v = raw.strip()
    if not v:
        return ""
    out, quote, i = [], "", 0
    while i < len(v):
        c = v[i]
        if quote:
            if c == "\\" and quote == '"' and i + 1 < len(v):
                out.append(v[i:i + 2])
                i += 2
                continue
            if c == quote:
                quote = ""
            out.append(c)
        elif c in "\"'":
            quote = c
            out.append(c)
        elif c == "#":
            break
        else:
            out.append(c)
        i += 1
    v = "".join(out).strip()
    if v == "true":
        return True
    if v == "false":
        return False
    if len(v) >= 2 and v[0] == '"' and v[-1] == '"':
        try:
            return json.loads(v)
        except ValueError:
            return v[1:-1]
    if len(v) >= 2 and v[0] == "'" and v[-1] == "'":
        return v[1:-1]
    try:
        return int(v)
    except ValueError:
        pass
    try:
        return float(v)
    except ValueError:
        pass
    return v


def _load_toml_fallback(text: str) -> Dict[str, Any]:
    root_data: Dict[str, Any] = {}
    cur: Dict[str, Any] = root_data
    depth = 0
    for line in text.splitlines():
        if depth > 0:
            depth += _depth(line)
            continue
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        m = _HEADER.match(line)
        if m:
            rest = m.group("key").strip()
            parts: List[str] = []
            while rest:
                km = _FIRST_KEY.match(rest)
                if not km:
                    break
                parts.append(km.group("dq") if km.group("dq") is not None else
                             km.group("sq") if km.group("sq") is not None else km.group("bare"))
                rest = rest[km.end():].lstrip()
                if rest.startswith("."):
                    rest = rest[1:].lstrip()
                else:
                    break
            cur = root_data
            for part in parts:
                nxt = cur.get(part)
                if not isinstance(nxt, dict):
                    nxt = {}
                    cur[part] = nxt
                cur = nxt
            continue
        if "=" in line:
            kraw, vraw = line.split("=", 1)
            depth = max(_depth(vraw), 0)
            km = _FIRST_KEY.match(kraw.strip())
            if not km:
                continue
            k = km.group("dq") if km.group("dq") is not None else km.group("sq") if km.group("sq") is not None else km.group("bare")
            rest_k = kraw.strip()[km.end():].lstrip()
            if rest_k.startswith("."):
                sub = cur.get(k)
                if not isinstance(sub, dict):
                    sub = {}
                    cur[k] = sub
                k2m = _FIRST_KEY.match(rest_k[1:].lstrip())
                if k2m:
                    k2 = k2m.group("dq") if k2m.group("dq") is not None else k2m.group("sq") if k2m.group("sq") is not None else k2m.group("bare")
                    sub[k2] = _parse_toml_scalar(vraw)
            else:
                cur[k] = _parse_toml_scalar(vraw)
    return root_data


def _load_toml(text: str) -> Optional[Dict[str, Any]]:
    toml_mod = None
    try:
        import tomllib as toml_mod
    except ImportError:
        try:
            import tomli as toml_mod  # type: ignore[no-redef]
        except ImportError:
            toml_mod = None
    if toml_mod is not None:
        try:
            data = toml_mod.loads(text)
            return data if isinstance(data, dict) else None
        except Exception:
            return None
    return _load_toml_fallback(text)


def normalize_openai_endpoint(text: str) -> Tuple[str, Optional[Dict[str, str]]]:
    data = _load_toml(text)
    if not data:
        return text, None
    pid = data.get("model_provider")
    if not isinstance(pid, str) or not pid or pid == "openai":
        return text, None
    if data.get("openai_base_url"):
        return text, None
    providers = data.get("model_providers")
    if not isinstance(providers, dict):
        return text, None
    prov = providers.get(pid)
    if not isinstance(prov, dict):
        return text, None
    base_url = prov.get("base_url")
    if not isinstance(base_url, str) or not base_url.strip():
        return text, None
    if str(prov.get("wire_api") or "responses").strip().lower() != "responses":
        return text, None
    if prov.get("requires_openai_auth") is not True:
        return text, None
    env_key = str(prov.get("env_key") or "").strip()
    if env_key not in _STANDARD_OPENAI_ENV_KEYS:
        return text, None
    if any(prov.get(k) for k in _UNSAFE_ENDPOINT_KEYS):
        return text, None

    out: List[str] = []
    in_root = True
    replaced = False
    for line in text.splitlines(keepends=True):
        if _HEADER.match(line):
            in_root = False
        if in_root and not replaced and _PROVIDER_KEYVAL.match(line):
            nl = "\r\n" if line.endswith("\r\n") else "\n" if line.endswith("\n") else "\n"
            out.append(f'model_provider = "openai"{nl}')
            out.append(f"openai_base_url = {json.dumps(base_url.strip())}{nl}")
            replaced = True
            continue
        out.append(line)
    if not replaced:
        return text, None
    new_text = "".join(out)
    parsed = _load_toml(new_text)
    if not parsed or parsed.get("model_provider") != "openai" or parsed.get("openai_base_url") != base_url.strip():
        return text, None
    return new_text, {"from": pid, "base_url": base_url.strip()}


def _has_mcp(text: str) -> bool:
    data = _load_toml(text)
    if data is not None:
        if "mcp_servers" in data:
            return True
        return any(isinstance(p, dict) and "mcp_servers" in p for p in (data.get("profiles") or {}).values())
    return any(re.search(r"\bmcp_servers\b", ln.split("#", 1)[0]) for ln in text.splitlines())


def _parses(text: str) -> Optional[bool]:
    try:
        import tomllib
    except ImportError:
        return None
    try:
        tomllib.loads(text)
        return True
    except tomllib.TOMLDecodeError:
        return False


def copy_config(src_home: Path, dst_home: Path) -> Dict[str, Any]:
    dst_home.mkdir(parents=True, exist_ok=True)
    (dst_home / "sessions").mkdir(exist_ok=True)
    src = src_home / "config.toml"
    info: Dict[str, Any] = {"source": str(src), "source_exists": src.is_file(), "mcp_servers_left_out": [],
                            "openai_provider_normalized": None, "custom_model_provider": None,
                            "copied_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    dst = dst_home / "config.toml"
    if not src.is_file():
        if dst.exists():
            dst.unlink()
        return info
    text = src.read_text(encoding="utf-8")
    new, removed = strip_mcp(text)
    if _parses(text) and _parses(new) is False:
        raise ConfigError(f"After stripping MCP settings, the copy of {src} is no longer valid TOML. Remove MCP "
                          "servers from this config (or point CODEX_HOME to a directory without MCP servers) and "
                          "try again. Your original file was not modified.")
    if _has_mcp(new):
        raise ConfigError(f"Failed to cleanly strip MCP settings from the copy of {src}. Remove MCP servers from "
                          "this config (or point CODEX_HOME to a directory without MCP servers) and try again. "
                          "Your original file was not modified.")
    new, normalized = normalize_openai_endpoint(new)
    parsed_final = _load_toml(new) or {}
    final_provider = parsed_final.get("model_provider")
    custom_provider = final_provider if isinstance(final_provider, str) and final_provider and final_provider != "openai" else None
    tmp = dst.with_suffix(".toml.tmp")
    tmp.write_text(new, encoding="utf-8")
    os.replace(tmp, dst)
    info.update({"source_sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                 "copy_sha256": hashlib.sha256(new.encode("utf-8")).hexdigest(),
                 "mcp_servers_left_out": removed,
                 "openai_provider_normalized": normalized,
                 "custom_model_provider": custom_provider})
    return info


def prepare(run_dir: Path, log=print) -> Dict[str, Any]:
    src = user_home()
    home = Path(run_dir) / "codex_home"
    if src.resolve() == home.resolve():
        raise ConfigError(f"CODEX_HOME points to this run's own directory {home}. Point it to your usual Codex "
                          "directory (or leave it unset to default to ~/.codex).")
    p = home / "qloop_home.json"
    old: Dict[str, Any] = {}
    if p.exists():
        try:
            old = json.loads(p.read_text(encoding="utf-8"))
        except ValueError:
            old = {}
    info = copy_config(src, home)
    if info.get("mcp_servers_left_out") and info["mcp_servers_left_out"] != old.get("mcp_servers_left_out"):
        log(f"Excluded MCP servers {info['mcp_servers_left_out']} from this run's Codex config copy "
            "(agents use only built-in Codex tools; your original file was not modified).")
    norm = info.get("openai_provider_normalized")
    if norm and norm != old.get("openai_provider_normalized"):
        log(f"Normalized this run's Codex config copy from model_provider={norm['from']!r} to built-in 'openai' + "
            f"openai_base_url={norm['base_url']!r} (to enable native web_search; your original file was not modified).")
    p.write_text(json.dumps(info, ensure_ascii=False, indent=1), encoding="utf-8")
    return info
