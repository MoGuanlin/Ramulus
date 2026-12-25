"""Usage and cost accounting for inner-layer campaigns."""
from __future__ import annotations

from collections import Counter
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional

from . import config, inner, usage
from .util import now_iso, read_json, write_json

KIND_OF = {"setup": "inner_setup", "selector": "inner_selector", "construction": "inner_construction",
           "repair": "inner_construction", "salvage": "inner_construction", "check": "inner_check"}
ROLE_OF = {"setup": "problem_setup", "selector": "route_selector", "construction": "constructor",
           "repair": "constructor", "salvage": "constructor", "check": "checker"}
CUT_STATES = ("cut", "reported")
ROOT = "root"


def kind_of(job_kind: Any) -> str:
    return KIND_OF.get(str(job_kind), f"inner_{job_kind}")


def job_logs(camp: Path, job_id: str) -> List[Path]:
    return sorted((Path(camp) / ".ramulus" / "jobs" / job_id / "logs").glob("attempt*.jsonl"))


def root_logs(camp: Path) -> List[Path]:
    return sorted((Path(camp) / ".ramulus" / "root").glob("turn*.jsonl"))


def started(camp: Path, job: Dict[str, Any]) -> bool:
    return bool(job_logs(camp, job["job_id"])) or bool(job.get("runner_pid")) or \
        job.get("state") in ("running", "exited", "processed", "superseded")


def owned_jobs(camp: Path) -> List[str]:
    return [j["job_id"] for j in inner.jobs(camp) if started(camp, j)]


def _requested(cfg: Dict[str, Any], pj: Dict[str, Any], role: str) -> Optional[str]:
    models = ((pj.get("overrides") or {}).get("codex") or {}).get("models") or {}
    return models.get(role) or config.inner_model(cfg, role)


def job_record(ledger, camp: Path, job: Dict[str, Any], pj: Dict[str, Any]) -> Dict[str, Any]:
    role = ROLE_OF.get(str(job.get("kind")), "constructor")
    model = job.get("model") or _requested(ledger.cfg, pj, role)
    prices, priced_as = ledger._price("explorer", model)
    logs = job_logs(camp, job["job_id"])
    running = job.get("state") == "running" and (inner.pid_alive(job.get("runner_pid"))
                                                 or inner.pid_alive(job.get("codex_pid")))
    rec = usage.task_record(job["job_id"], kind_of(job.get("kind")), logs, price=prices, rollouts=ledger.rollouts,
                            requested_model=model, running=running, extra_threads=[job.get("session_id")],
                            estimate_usd=0.0)
    rec["attempts"] = 1 if (logs or running) else 0
    rec.update(model=model, job_state=job.get("state"), outcome=job.get("outcome"), engine_kind=job.get("kind"),
               target=job.get("target"))
    if priced_as != model:
        rec["priced_as"] = priced_as
    return rec


def _minus(full: Dict[str, Any], base: Dict[str, Any]) -> Dict[str, Any]:
    out = dict(full)
    u = Counter(full.get("usage") or {})
    u.subtract(Counter(base.get("usage") or {}))
    out["usage"] = {k: v for k, v in u.items() if v > 0}
    for k in ("cost_usd", "estimated_usd", "total_usd"):
        out[k] = round(max(0.0, float(full.get(k) or 0) - float(base.get(k) or 0)), 6)
    seen = set(base.get("threads") or [])
    out["threads"] = [t for t in full.get("threads") or [] if t not in seen]
    out["attempts"] = 1 if out["threads"] or full.get("running") else 0
    for k in ("model_errors", "fatal_errors", "errors"):
        old = list(base.get(k) or [])
        out[k] = [e for e in full.get(k) or [] if e not in old]
    return out


def root_record(ledger, camp: Path, pj: Dict[str, Any], running: bool = False,
                base: Optional[Dict[str, Any]] = None) -> Optional[Dict[str, Any]]:
    logs = root_logs(camp)
    if not logs and not running:
        return None
    model = _requested(ledger.cfg, pj, "root")
    prices, priced_as = ledger._price("explorer", model)
    rec = usage.task_record(ROOT, "inner_root", logs, price=prices, rollouts=ledger.rollouts, requested_model=model,
                            running=running, estimate_usd=0.0)
    rec["attempts"] = 1 if (logs or running) else 0
    rec["model"] = model
    if priced_as != model:
        rec["priced_as"] = priced_as
    if base:
        rec = _minus(rec, base)
    return rec


def owners(run_dir: Path, scopes: Iterable[str]) -> List[Path]:
    out = []
    for s in scopes:
        root = Path(run_dir) / "inner" / s
        if (root / "probe.json").is_file():
            out.append(root)
        elif root.is_dir():
            out += sorted(p.parent for p in root.glob("*/probe.json"))
    return out


def campaign_of(run_dir: Path, owner: Path, pj: Dict[str, Any]) -> Path:
    rel = pj.get("campaign_dir")
    return Path(run_dir) / rel if rel else Path(owner) / "campaign"


def _frozen(owner: Path) -> Dict[str, Dict[str, Any]]:
    out = {}
    for p in sorted((Path(owner) / "usage").glob("*.json")):
        r = read_json(p, None)
        if isinstance(r, dict):
            out[p.stem] = r
    return out


def _base(run_dir: Path, pj: Dict[str, Any]):
    rel = pj.get("continues")
    if not rel:
        return set(), None
    probe_dir = Path(run_dir) / rel
    ppj = read_json(probe_dir / "probe.json", {}) or {}
    return set(ppj.get("owned_jobs") or []), read_json(probe_dir / "usage" / f"{ROOT}.json", None)


def owner_records(ledger, run_dir: Path, owner: Path, root_running: bool = False) -> List[Dict[str, Any]]:
    owner = Path(owner)
    pj = read_json(owner / "probe.json", {}) or {}
    camp = campaign_of(run_dir, owner, pj)
    frozen = _frozen(owner)
    exclude, base_root = _base(run_dir, pj)
    owned = set(pj.get("owned_jobs") or []) if pj.get("state") in CUT_STATES and pj.get("owned_jobs") is not None \
        else None
    out = []
    for job in inner.jobs(camp) if (camp / ".ramulus").is_dir() else []:
        jid = job["job_id"]
        if jid in exclude or (owned is not None and jid not in owned):
            continue
        if jid in frozen:
            out.append(frozen[jid])
            continue
        if not started(camp, job):
            continue
        out.append(job_record(ledger, camp, job, pj))
    if ROOT in frozen and (pj.get("state") in CUT_STATES or not root_running):
        out.append(frozen[ROOT])
    elif (camp / ".ramulus").is_dir():
        r = root_record(ledger, camp, pj, running=root_running, base=base_root)
        if r is not None and (r["attempts"] or r["total_usd"]):
            out.append(r)
    return out


def freeze(ledger, run_dir: Path, owner: Path, *, root_done: bool = True) -> List[str]:
    owner = Path(owner)
    pj = read_json(owner / "probe.json", {}) or {}
    camp = campaign_of(run_dir, owner, pj)
    d = owner / "usage"
    frozen = _frozen(owner)
    exclude, base_root = _base(run_dir, pj)
    done = []
    for job in inner.jobs(camp) if (camp / ".ramulus").is_dir() else []:
        jid = job["job_id"]
        if jid in exclude or jid in frozen or not started(camp, job):
            continue
        alive = job.get("state") in ("running", "queued") and (inner.pid_alive(job.get("runner_pid"))
                                                               or inner.pid_alive(job.get("codex_pid")))
        if alive or job.get("state") == "running":
            continue
        rec = job_record(ledger, camp, job, pj)
        rec["frozen_at"] = now_iso()
        write_json(d / f"{jid}.json", rec)
        done.append(jid)
    if root_done and (camp / ".ramulus").is_dir():
        r = root_record(ledger, camp, pj, base=base_root)
        if r is not None:
            r["frozen_at"] = now_iso()
            r["turn_logs"] = [p.name for p in root_logs(camp)]
            write_json(d / f"{ROOT}.json", r)
            done.append(ROOT)
    return done


def summarize(recs: List[Dict[str, Any]]) -> Dict[str, Any]:
    u: Counter = Counter()
    by_kind: Dict[str, Dict[str, Any]] = {}
    for r in recs:
        u.update(r.get("usage") or {})
        b = by_kind.setdefault(r["kind"], {"tasks": 0, "usd": 0.0, "usage": Counter()})
        b["tasks"] += int(r.get("attempts") or 0)
        b["usd"] = round(b["usd"] + float(r.get("total_usd") or 0), 4)
        b["usage"].update(r.get("usage") or {})
    for b in by_kind.values():
        b["usage"] = dict(b["usage"])
    return {"usd": round(sum(float(r.get("total_usd") or 0) for r in recs), 4),
            "usd_logged": round(sum(float(r.get("cost_usd") or 0) for r in recs), 4),
            "usd_estimated": round(sum(float(r.get("estimated_usd") or 0) for r in recs), 4),
            "tasks": sum(int(r.get("attempts") or 0) for r in recs), "usage": dict(u), "by_kind": by_kind,
            "models_seen": sorted({m for r in recs for m in r.get("models_seen") or []}),
            "model_mismatch": sorted({m for r in recs for m in r.get("model_mismatch") or []})}
