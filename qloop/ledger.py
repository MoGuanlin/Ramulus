"""The spending of a run, and whether the run may launch another task."""
from __future__ import annotations

import datetime as dt
import threading
from collections import Counter
from pathlib import Path
from typing import Any, Dict, List, Optional

from . import inner_usage, usage
from .config import ROLES, ConfigError, price, role_model, task_estimate
from .util import read_json


class Stop(Exception):
    pass


class BudgetStop(Stop):
    pass


class FatalStop(Stop):
    pass


class Interrupted(Stop):
    pass


class Crashed(Stop):
    pass


class Ledger:
    def __init__(self, cfg: Dict[str, Any], run_dir: Path, scope: str, cap_usd: Optional[float],
                 cap_tasks: Optional[int], *,
                 scopes: Optional[List[str]] = None, parent: Optional["Ledger"] = None, name: str = ""):
        self.cfg, self.run_dir, self.scope = cfg, Path(run_dir), scope
        self.scopes = list(scopes) if scopes else [scope]
        self.roots = [self.run_dir / "tasks" / s for s in self.scopes]
        self.root = self.roots[0]
        self.parent, self.name = parent, name
        self.cap_usd = None if cap_usd is None else float(cap_usd)
        self.cap_tasks = None if cap_tasks is None else int(cap_tasks)
        self.multiplier = float(cfg.get("cost_multiplier") or 1.0)
        since = (dt.date.today() - dt.timedelta(days=int(cfg.get("session_lookback_days", 30)))).isoformat()
        self.rollouts = usage.RolloutIndex(self.run_dir / "codex_home", since=since)
        self.lock = threading.RLock()
        self.running: Dict[str, Path] = {}
        self.running_info: Dict[Path, Dict[str, Any]] = {}
        self.inner_reserved: Dict[str, float] = {}

    def _model(self, role: Optional[str], model: Optional[str]) -> Optional[str]:
        if model:
            return model
        return role_model(self.cfg, role) if role in ROLES else None

    def _price(self, role: Optional[str], model: Optional[str]):
        m = self._model(role, model)
        for cand in (m, role_model(self.cfg, role) if role in ROLES else None, role_model(self.cfg, "judge")):
            if not cand:
                continue
            try:
                return price(self.cfg, cand), cand
            except ConfigError:
                continue
        raise ConfigError("No usable model found in the pricing table")

    def estimate(self, role: Optional[str], model: Optional[str] = None) -> float:
        if role not in ROLES:
            return 1.0
        for cand in (self._model(role, model), None):
            try:
                return task_estimate(self.cfg, role, cand)
            except ConfigError:
                continue
        return 1.0

    def task_dirs(self) -> List[Path]:
        found = set()
        for root in self.roots:
            if root.is_dir():
                for p in root.rglob("events-*.jsonl"):
                    if "home" in p.relative_to(root).parts[:-1]:
                        continue
                    found.add(p.parent)
        with self.lock:
            found |= {Path(p) for p in self.running.values()}
        return sorted(found)

    def task_record(self, d: Path) -> Dict[str, Any]:
        d = Path(d)
        logs = sorted(d.glob("events-*.jsonl"))
        info = read_json(d / "task.json", {}) or {}
        with self.lock:
            running = d in {Path(p) for p in self.running.values()}
            pending = dict(self.running_info.get(d) or {})
        role = info.get("role") or pending.get("role")
        model = self._model(role, info.get("model") or pending.get("model"))
        prices, priced_as = self._price(role, model)
        est = info.get("estimate_usd", pending.get("estimate"))
        if est is None:
            est = self.estimate(role, model)
        rel = str(d.relative_to(self.run_dir)) if str(d).startswith(str(self.run_dir)) else str(d)
        kind = info.get("kind") or pending.get("kind") or role or "task"
        rec = usage.task_record(rel, kind, logs, price=prices, rollouts=self.rollouts,
                                requested_model=model, running=running, estimate_usd=est)
        rec["model"] = model
        if priced_as != model:
            rec["priced_as"] = priced_as
        return rec

    def inner_records(self):
        recs: List[Dict[str, Any]] = []
        reserved = 0.0
        with self.lock:
            held = dict(self.inner_reserved)
        for owner in inner_usage.owners(self.run_dir, self.scopes):
            mine = inner_usage.owner_records(self, self.run_dir, owner)
            recs += mine
            est = held.pop(str(owner), None)
            if est is not None:
                reserved += max(0.0, est - sum(r["total_usd"] for r in mine))
        reserved += sum(held.values())
        return recs, reserved

    def totals(self) -> Dict[str, Any]:
        recs = [self.task_record(d) for d in self.task_dirs()]
        inner_recs, reserved = self.inner_records()
        recs += inner_recs
        usd = sum(r["total_usd"] for r in recs) + reserved
        by_role: Dict[str, Dict[str, float]] = {}
        by_model: Dict[str, Dict[str, float]] = {}
        for r in recs:
            for key, table in ((r["kind"], by_role), (r.get("model") or "?", by_model)):
                b = table.setdefault(key, {"tasks": 0, "attempts": 0, "usd": 0.0})
                b["tasks"] += 1
                b["attempts"] += max(r["attempts"], 1 if r["running"] else 0)
                b["usd"] = round(b["usd"] + r["total_usd"], 4)
        pairs = sorted({f"{r.get('model')} → {m}" for r in recs for m in r["model_mismatch"]})
        return {"usd": round(usd, 4), "usd_logged": round(sum(r["cost_usd"] for r in recs), 4),
                "usd_estimated": round(sum(r["estimated_usd"] for r in recs) + reserved, 4),
                "inner_usd": round(sum(r["total_usd"] for r in inner_recs) + reserved, 4),
                "inner_tasks": sum(max(r["attempts"], 1 if r["running"] else 0) for r in inner_recs),
                "tasks": sum(max(r["attempts"], 1 if r["running"] else 0) for r in recs),
                "by_role": by_role, "by_model": by_model, "cap_usd": self.cap_usd, "cap_tasks": self.cap_tasks,
                "multiplier": self.multiplier,
                "model_errors": [e for r in recs for e in r["model_errors"]][:3],
                "fatal_errors": [e for r in recs for e in r["fatal_errors"]][:3],
                "model_mismatch": sorted({m for r in recs for m in r["model_mismatch"]}),
                "mismatch_pairs": pairs,
                "unpriced_models": sorted({r["model"] for r in recs if r.get("priced_as")}),
                "models_seen": sorted({m for r in recs for m in r.get("models_seen", [])}),
                "cli_versions": sorted({r["cli_version"] for r in recs if r.get("cli_version")}),
                "no_session_file": sum(1 for r in recs if not r["running"] and r["attempts"]
                                       and not r.get("session_file_found")),
                "usage": dict(sum((Counter(r["usage"]) for r in recs), Counter()))}

    def problem(self, extra_tasks: int = 0, extra_usd: float = 0.0) -> Optional[str]:
        t = self.totals()
        if t["model_mismatch"] and not self.cfg.get("allow_model_mismatch", False):
            where = self.cfg.get("_path") or "config"
            raise FatalStop(f"Codex recorded a different response model than requested ({'; '.join(t['mismatch_pairs'])}) "
                            f"(this can happen when a custom endpoint rewrites model names; if expected, set "
                            f"allow_model_mismatch to true in {where})")
        who = f"{self.name} " if self.name else ""
        if self.cap_usd is not None and (t["usd"] + extra_usd) * self.multiplier >= self.cap_usd:
            reserve = f", and reserving ${extra_usd:g} for the next task would exceed it" if extra_usd else ""
            return (f"{who}spend cap reached: ~${t['usd']:.2f} spent (including ${t['usd_estimated']:.2f} estimated)"
                    f"{reserve}; cap is ${self.cap_usd:g}")
        if self.cap_tasks is not None and t["tasks"] + extra_tasks > self.cap_tasks:
            return f"{who}task cap reached: {t['tasks']} started, cap is {self.cap_tasks}"
        if self.parent is not None:
            return self.parent.problem(extra_tasks, extra_usd)
        return None

    def _add_running(self, task_id: str, d: Path, info: Dict[str, Any]) -> None:
        with self.lock:
            self.running[task_id] = Path(d)
            self.running_info[Path(d)] = info
        if self.parent is not None:
            self.parent._add_running(task_id, d, info)

    def reserve(self, task_id: str, d: Path, role: str, model: Optional[str] = None,
                estimate: Optional[float] = None, kind: Optional[str] = None) -> None:
        est = self.estimate(role, model) if estimate is None else float(estimate)
        with self.lock:
            why = self.problem(extra_tasks=1, extra_usd=est)
            if why:
                raise BudgetStop(why)
            info = {"role": role, "model": model, "estimate": est}
            if kind:
                info["kind"] = kind
            self._add_running(task_id, d, info)

    def _add_inner(self, owner: str, est: float) -> None:
        with self.lock:
            self.inner_reserved[owner] = est
        if self.parent is not None:
            self.parent._add_inner(owner, est)

    def reserve_inner(self, owner: Path, estimate: float) -> None:
        est = max(0.0, float(estimate))
        owner = Path(owner)
        spent = (sum(r["total_usd"] for r in inner_usage.owner_records(self, self.run_dir, owner))
                 if (owner / "probe.json").is_file() else 0.0)
        with self.lock:
            why = self.problem(extra_tasks=1, extra_usd=max(0.0, est - spent))
            if why:
                raise BudgetStop(why)
            self._add_inner(str(owner), est)

    def release_inner(self, owner: Path) -> None:
        with self.lock:
            self.inner_reserved.pop(str(owner), None)
        if self.parent is not None:
            self.parent.release_inner(owner)

    def release(self, task_id: str) -> None:
        with self.lock:
            d = self.running.pop(task_id, None)
            if d is not None:
                self.running_info.pop(d, None)
        if self.parent is not None:
            self.parent.release(task_id)
