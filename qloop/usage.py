"""Token usage, cost, model and Codex version of every task, read from the logs."""
from __future__ import annotations

import json
import re
import threading
from collections import Counter
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional

USAGE_KEYS = ("input_tokens", "cached_input_tokens", "output_tokens", "reasoning_output_tokens",
              "cache_write_input_tokens")
CACHE_WRITE_KEYS = ("cache_write_input_tokens", "cache_write_tokens", "cache_creation_input_tokens")
MODEL_ERROR = re.compile(
    r"model[^\n]{0,80}(does not exist|not found|not supported|unsupported|not available|is not enabled|"
    r"no access|do not have access|not allowed)|unknown model|invalid model|model_not_found|"
    r"unsupported_model", re.I)
FATAL_ERROR = re.compile(r"\b401\b|unauthorized|invalid api key|incorrect api key|not logged in|"
                         r"authentication (failed|required)|insufficient_quota|exceeded your current quota|"
                         r"billing|quota exceeded|reached its spend limit|spend_limit_exceeded|"
                         r"credit_balance_exhausted", re.I)
QUOTA_ERROR = re.compile(r"insufficient_quota|quota exceeded|exceeded your current quota|billing|"
                         r"spend limit|spend_limit|credit_balance", re.I)


def _usage(d: Dict[str, Any] | None) -> Counter:
    c: Counter = Counter()
    d = d or {}
    for k in USAGE_KEYS:
        v = d.get(k)
        if isinstance(v, (int, float)):
            c[k] += int(v)
    details = d.get("input_tokens_details") if isinstance(d.get("input_tokens_details"), dict) else {}
    for src in (d, details):
        for k in CACHE_WRITE_KEYS:
            v = src.get(k)
            if isinstance(v, (int, float)):
                if k != "cache_write_input_tokens" or src is details:
                    c["cache_write_input_tokens"] += int(v)
                c["cache_write_reported"] = 1
                break
    return c


def _rates(price: Dict[str, Any], long: bool) -> Dict[str, float]:
    m = (price.get("long_context_multipliers") or {}) if long else {}
    mode = str(price.get("cache_write_assumption") or "30m")
    cw = price.get("cache_write_12h") if mode == "12h" else price.get("cache_write")
    return {"input": price["input"] * float(m.get("input", 1)),
            "cached_input": price["cached_input"] * float(m.get("cached_input", 1)),
            "cache_write": float(cw or price["input"]) * float(m.get("cache_write", 1)),
            "output": price["output"] * float(m.get("output", 1))}


def cost_usd(usage: Dict[str, int], price: Dict[str, Any], *, long: bool = False) -> float:
    inp = usage.get("input_tokens", 0)
    cached = usage.get("cached_input_tokens", 0)
    out = usage.get("output_tokens", 0)
    uncached = max(inp - cached, 0)
    mode = str(price.get("cache_write_assumption") or "30m")
    if usage.get("cache_write_reported"):
        cw = min(usage.get("cache_write_input_tokens", 0), uncached)
    elif mode in ("30m", "12h") and price.get("cache_write"):
        cw = uncached
    else:
        cw = 0
    r = _rates(price, long)
    total = (uncached - cw) * r["input"] + cached * r["cached_input"] + cw * r["cache_write"] + out * r["output"]
    return total / 1e6


def requests_cost(requests: List[Dict[str, int]], price: Dict[str, Any]) -> Dict[str, Any]:
    limit = price.get("long_context_threshold")
    usd, long_n = 0.0, 0
    for u in requests:
        long = bool(limit) and u.get("input_tokens", 0) > int(limit)
        long_n += long
        usd += cost_usd(u, price, long=long)
    return {"usd": usd, "long_context_requests": long_n, "requests": len(requests)}


class LogSummary(dict):
    pass


_cache: Dict[str, Any] = {}
_lock = threading.Lock()


def read_exec_log(path: Path) -> LogSummary:
    path = Path(path)
    try:
        st = path.stat()
    except OSError:
        return LogSummary(thread_id=None, threads=[], turn_usages=[], usage=Counter(), turns=0, started=0,
                          completed=0, failed=0, errors=[], model_errors=[], fatal_errors=[], items=Counter(),
                          web_search=[], mcp_calls=[], commands=[], models=[])
    key = (str(path), st.st_size, st.st_mtime_ns)
    with _lock:
        if _cache.get(str(path), (None,))[0] == key:
            return _cache[str(path)][1]
    s = LogSummary(thread_id=None, threads=[], turn_usages=[], usage=Counter(), turns=0, started=0, completed=0,
                   failed=0, errors=[], model_errors=[], fatal_errors=[], items=Counter(), web_search=[],
                   mcp_calls=[], commands=[], models=[])
    current: Optional[str] = None
    with open(path, encoding="utf-8", errors="replace") as fh:
        for line in fh:
            line = line.strip()
            if not line.startswith("{"):
                continue
            try:
                ev = json.loads(line)
            except ValueError:
                continue
            kind = str(ev.get("type", ""))
            if kind == "thread.started":
                current = ev.get("thread_id") or ev.get("session_id") or None
                if current and not s["thread_id"]:
                    s["thread_id"] = current
                if current and current not in s["threads"]:
                    s["threads"].append(current)
            for k in ("model", "model_slug"):
                if isinstance(ev.get(k), str) and ev[k] not in s["models"]:
                    s["models"].append(ev[k])
            if kind == "turn.started":
                s["started"] += 1
            elif kind == "turn.completed":
                s["completed"] += 1
                u = _usage(ev.get("usage"))
                s["usage"].update(u)
                s["turn_usages"].append((current, u))
            elif kind == "turn.failed":
                s["failed"] += 1
            msgs = []
            if kind in ("error", "turn.failed", "thread.error"):
                err = ev.get("error")
                msgs.append(str(ev.get("message") or (err.get("message") if isinstance(err, dict) else err) or ""))
            item = ev.get("item") if isinstance(ev.get("item"), dict) else {}
            itype = str(item.get("type", "") or item.get("item_type", "")).lower()
            if itype == "error" and item.get("message"):
                msgs.append(str(item["message"]))
            for m in msgs:
                if m:
                    s["errors"].append(m[:500])
                    if MODEL_ERROR.search(m):
                        s["model_errors"].append(m[:500])
                    if FATAL_ERROR.search(m):
                        s["fatal_errors"].append(m[:500])
            if kind == "item.completed" and itype:
                s["items"][itype] += 1
                if "web_search" in itype or "websearch" in itype:
                    q = item.get("query") or item.get("action") or ""
                    s["web_search"].append(str(q)[:200])
                elif "mcp" in itype:
                    s["mcp_calls"].append({"server": item.get("server"), "tool": item.get("tool"),
                                           "error": bool(item.get("error")) or bool(item.get("is_error"))})
                elif itype == "command_execution":
                    s["commands"].append(str(item.get("command", ""))[:4000])
            if "web_search" in kind.lower():
                s["web_search"].append(kind)
    s["turns"] = s["completed"]
    with _lock:
        _cache[str(path)] = (key, s)
    return s


class RolloutIndex:
    def __init__(self, codex_home: Path, since: Optional[str] = None):
        self.root = Path(codex_home) / "sessions"
        self.since = since
        self.by_thread: Dict[str, List[Path]] = {}
        self._scanned: Dict[str, float] = {}

    def _day_dirs(self) -> Iterable[Path]:
        if not self.root.is_dir():
            return []
        out = []
        for y in sorted(self.root.iterdir()):
            if not y.is_dir():
                continue
            for m in sorted(y.iterdir()):
                if not m.is_dir():
                    continue
                for d in sorted(m.iterdir()):
                    if not d.is_dir():
                        continue
                    stamp = f"{y.name}-{m.name}-{d.name}"
                    if self.since and stamp < self.since:
                        continue
                    out.append(d)
        return out

    def refresh(self) -> None:
        for d in self._day_dirs():
            try:
                mt = d.stat().st_mtime
            except OSError:
                continue
            if self._scanned.get(str(d)) == mt:
                continue
            self._scanned[str(d)] = mt
            for f in d.glob("rollout-*.jsonl"):
                m = re.search(r"([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})\.jsonl$", f.name)
                if m:
                    lst = self.by_thread.setdefault(m.group(1), [])
                    if f not in lst:
                        lst.append(f)

    def files(self, thread_id: Optional[str]) -> List[Path]:
        if not thread_id:
            return []
        if thread_id not in self.by_thread:
            self.refresh()
        return sorted(self.by_thread.get(thread_id, []))


def _find_key(obj: Any, key: str):
    if isinstance(obj, dict):
        if key in obj:
            return obj[key]
        for v in obj.values():
            r = _find_key(v, key)
            if r is not None:
                return r
    elif isinstance(obj, list):
        for v in obj:
            r = _find_key(v, key)
            if r is not None:
                return r
    return None


def read_rollout(path: Path) -> Dict[str, Any]:
    path = Path(path)
    try:
        st = path.stat()
    except OSError:
        return {}
    key = ("rollout", str(path), st.st_size, st.st_mtime_ns)
    with _lock:
        if _cache.get("R" + str(path), (None,))[0] == key:
            return _cache["R" + str(path)][1]
    out: Dict[str, Any] = {"cli_version": None, "model_provider": None, "models": [], "efforts": [],
                           "first_total": None, "last_total": None, "totals": []}
    with open(path, encoding="utf-8", errors="replace") as fh:
        for line in fh:
            line = line.strip()
            if not line.startswith("{"):
                continue
            try:
                ev = json.loads(line)
            except ValueError:
                continue
            kind = ev.get("type")
            payload = ev.get("payload") if isinstance(ev.get("payload"), dict) else ev
            if kind == "session_meta" or "cli_version" in payload:
                out["cli_version"] = out["cli_version"] or payload.get("cli_version") or _find_key(payload, "cli_version")
                out["model_provider"] = out["model_provider"] or payload.get("model_provider")
            if kind == "turn_context":
                m, e = payload.get("model"), payload.get("effort") or payload.get("reasoning_effort")
                if isinstance(m, str) and m not in out["models"]:
                    out["models"].append(m)
                if isinstance(e, str) and e not in out["efforts"]:
                    out["efforts"].append(e)
            total = _find_key(payload, "total_token_usage") if (payload.get("type") == "token_count"
                                                               or kind == "token_count") else None
            if isinstance(total, dict):
                u = _usage(total)
                if out["first_total"] is None:
                    out["first_total"] = u
                out["last_total"] = u
                if not out["totals"] or out["totals"][-1] != u:
                    out["totals"].append(u)
    with _lock:
        _cache["R" + str(path)] = (key, out)
    return out


def rollout_usage(files: List[Path]) -> Dict[str, Any]:
    info: Dict[str, Any] = {"found": bool(files), "cli_version": None, "models": [], "efforts": [], "usage": None,
                            "requests": []}
    total: Optional[Counter] = None
    prev_last: Optional[Counter] = None
    for f in files:
        r = read_rollout(f)
        info["cli_version"] = r.get("cli_version") or info["cli_version"]
        for m in r.get("models", []):
            if m not in info["models"]:
                info["models"].append(m)
        for e in r.get("efforts", []):
            if e not in info["efforts"]:
                info["efforts"].append(e)
        last, first = r.get("last_total"), r.get("first_total")
        if last is None:
            continue
        continues = (total is not None and prev_last is not None and first is not None
                     and first.get("input_tokens", 0) >= prev_last.get("input_tokens", 0))
        if total is None:
            total = Counter(last)
        elif continues:
            total = Counter(last)
        else:
            total.update(last)
        before: Counter = Counter(prev_last) if continues else Counter()
        for t in r.get("totals") or []:
            if t.get("input_tokens", 0) < before.get("input_tokens", 0):
                before = Counter()
            step = {k: max(t.get(k, 0) - before.get(k, 0), 0) for k in USAGE_KEYS}
            if t.get("cache_write_reported"):
                step["cache_write_reported"] = 1
            if any(step.get(k) for k in ("input_tokens", "output_tokens")):
                info["requests"].append(step)
            before = Counter(t)
        prev_last = last
    info["usage"] = dict(total) if total is not None else None
    return info


def combine(logged: Counter, rollout: Optional[Dict[str, int]]) -> Counter:
    if not rollout:
        return Counter(logged)
    return Counter({k: max(logged.get(k, 0), rollout.get(k, 0)) for k in set(logged) | set(rollout)})


def _grows(a: Counter, b: Counter) -> bool:
    return all(b.get(k, 0) >= a.get(k, 0) for k in USAGE_KEYS)


def thread_totals(turn_usages: List[Any]) -> Dict[str, Counter]:
    seqs: Dict[str, List[Counter]] = {}
    out: Dict[str, Counter] = {}
    loose = 0
    for tid, u in turn_usages:
        if not tid:
            loose += 1
            out[f"?{loose}"] = Counter(u)
            continue
        seqs.setdefault(tid, []).append(Counter(u))
    for tid, seq in seqs.items():
        if all(_grows(a, b) for a, b in zip(seq, seq[1:])):
            out[tid] = Counter(seq[-1])
        else:
            total: Counter = Counter()
            for u in seq:
                total.update(u)
            out[tid] = total
    return out


def task_record(task_id: str, kind: str, logs: List[Path], *, price: Dict[str, Any],
                rollouts: Optional[RolloutIndex], requested_model: Optional[str],
                running: bool = False, extra_threads: Iterable[str] = (),
                estimate_usd: Optional[float] = None) -> Dict[str, Any]:
    turn_usages: List[Any] = []
    threads: List[str] = [t for t in extra_threads if t]
    incomplete = 0
    errors, model_errors, fatal = [], [], []
    for p in logs:
        s = read_exec_log(p)
        turn_usages += s["turn_usages"]
        for t in s["threads"]:
            if t not in threads:
                threads.append(t)
        if s["started"] > s["completed"] + s["failed"]:
            incomplete += 1
        errors += s["errors"][-3:]
        model_errors += s["model_errors"]
        fatal += s["fatal_errors"]
    if running and not logs:
        incomplete += 1
    by_thread = thread_totals(turn_usages)
    logged: Counter = Counter()
    for u in by_thread.values():
        logged.update(u)
    keys = threads + [k for k in by_thread if k not in threads]
    usage: Counter = Counter()
    session_usage: Counter = Counter()
    cost, long_n, priced = 0.0, 0, set()
    found = 0
    cli_version, models, efforts = None, [], []
    for t in keys:
        ro: Dict[str, Any] = {"found": False, "usage": None}
        if rollouts is not None and not t.startswith("?"):
            files = rollouts.files(t)
            if files:
                ro = rollout_usage(files)
                found += 1
                cli_version = ro.get("cli_version") or cli_version
                models += [m for m in ro.get("models", []) if m not in models]
                efforts += [e for e in ro.get("efforts", []) if e not in efforts]
        u = combine(by_thread.get(t, Counter()), ro["usage"])
        writes = 1 if u.get("cache_write_input_tokens", 0) > 0 else 0
        u["cache_write_reported"] = writes
        c = cost_usd(u, price)
        if ro.get("requests"):
            rc = requests_cost([dict(r, cache_write_reported=writes) for r in ro["requests"]], price)
            long_n += rc["long_context_requests"]
            c = max(c, rc["usd"])
            priced.add("requests")
        elif u:
            priced.add("totals")
        if ro["usage"]:
            session_usage.update(ro["usage"])
        usage.update(u)
        cost += c
    for c in (usage, logged, session_usage):
        c.pop("cache_write_reported", None)
    real = [t for t in keys if not t.startswith("?")]
    est = estimate_usd if estimate_usd is not None else price.get("task_estimate_usd", 1.0)
    est = float(est if not isinstance(est, dict) else max(est.values()))
    estimated = 0.0
    if incomplete and not session_usage:
        estimated = incomplete * est
    if running:
        estimated = max(estimated, est - cost)
    mismatch = [m for m in models if requested_model and m != requested_model]
    return {"task": task_id, "kind": kind, "attempts": len(logs), "incomplete_attempts": incomplete,
            "running": running, "threads": real, "usage": dict(usage), "logged_usage": dict(logged),
            "session_file_found": bool(real) and found == len(real),
            "session_files_missing": len(real) - found,
            "session_usage": dict(session_usage) if found else None, "cost_usd": round(cost, 6),
            "priced_by": "+".join(sorted(priced)) or "totals", "long_context_requests": long_n,
            "estimated_usd": round(estimated, 6), "total_usd": round(cost + estimated, 6),
            "requested_model": requested_model, "models_seen": models, "efforts_seen": efforts,
            "model_mismatch": mismatch, "cli_version": cli_version, "errors": errors[-5:],
            "model_errors": model_errors[-3:], "fatal_errors": fatal[-3:]}


def summarize(records: List[Dict[str, Any]]) -> Dict[str, Any]:
    usage: Counter = Counter()
    for r in records:
        usage.update(r["usage"])
    return {"tasks": len([r for r in records if r["kind"] != "root"]),
            "usage": dict(usage),
            "cost_usd": round(sum(r["cost_usd"] for r in records), 4),
            "estimated_usd": round(sum(r["estimated_usd"] for r in records), 4),
            "total_usd": round(sum(r["total_usd"] for r in records), 4),
            "model_mismatch": sorted({m for r in records for m in r["model_mismatch"]}),
            "models_seen": sorted({m for r in records for m in r["models_seen"]}),
            "cli_versions": sorted({r["cli_version"] for r in records if r.get("cli_version")}),
            "model_errors": [e for r in records for e in r["model_errors"]][:5],
            "fatal_errors": [e for r in records for e in r["fatal_errors"]][:5]}
