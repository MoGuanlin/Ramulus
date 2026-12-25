"""Re-audit completed tasks with the current ``netcheck`` rules and rebuild scores/reports."""
from __future__ import annotations

from pathlib import Path
from typing import Any, Callable, Dict, List

from . import netcheck
from .judge import aggregate, judge_specs
from .loop import load_run_config
from .questions import Store
from .report import write_leaderboard
from .topic import run_prompts
from .util import read_json, write_json


def recheck_run(run_dir: Path, log: Callable[[str], None] = print) -> Dict[str, Any]:
    run_dir = Path(run_dir)
    meta = read_json(run_dir / "run.json", {})
    if not meta:
        raise FileNotFoundError(f"Run not found: {run_dir}")
    rcfg = load_run_config(run_dir)
    version = meta["scoring_version"]
    prompts = run_prompts(run_dir, rcfg["loop"]["explorers"])
    store = Store(run_dir)

    updated_tasks = 0
    tasks_root = run_dir / "tasks"
    if tasks_root.is_dir():
        for res_path in sorted(tasks_root.rglob("result.json")):
            d = res_path.parent
            if (d / "running.json").exists():
                continue
            res = read_json(res_path)
            if not res:
                continue
            attempt = int(res.get("attempt") or 1)
            ev = d / f"events-{attempt:02d}.jsonl"
            if not ev.is_file():
                evs = sorted(d.glob("events-*.jsonl"))
                if not evs:
                    continue
                ev = evs[-1]
            found = netcheck.audit([ev], bool(res.get("web_search", True)), bool(res.get("shell_network", False)))
            if (res.get("violations") or []) != found["violations"]:
                res["violations"] = found["violations"]
                write_json(res_path, res)
                updated_tasks += 1
    log(f"Re-audited completed tasks: updated violation records in {updated_tasks} result.json file(s).")

    judges = prompts.judges()
    rubric = prompts.rubric()
    examples = prompts.calibration_examples()
    changes: List[Dict[str, Any]] = []
    for q in store.all():
        qid = q["qid"]
        score_path = store.path(qid) / "scores" / f"{version}.json"
        if not score_path.is_file():
            continue
        old = read_json(score_path, {})
        expl = store.exploration(qid)
        specs = judge_specs(q, expl, judges, rubric, examples, rcfg, f"loop/{qid}", prompts.topic_values)
        results = {s.task_id: read_json(run_dir / "tasks" / s.task_id / "result.json") for s in specs}
        if any(results.get(s.task_id) is None for s in specs):
            continue
        new = aggregate(q, results, specs, judges, rubric, version, (expl or {}).get("status"))
        write_json(score_path, new)
        veto_old = [v.get("veto") for v in old.get("vetoes") or []]
        veto_new = [v.get("veto") for v in new.get("vetoes") or []]
        changed = (old.get("score") != new.get("score")
                   or len(old.get("excluded") or []) != len(new.get("excluded") or [])
                   or old.get("gates_failed") != new.get("gates_failed") or veto_old != veto_new)
        changes.append({"qid": qid, "old_score": old.get("score"), "new_score": new.get("score"),
                        "old_excluded": len(old.get("excluded") or []), "new_excluded": len(new.get("excluded") or []),
                        "old_gates": old.get("gates_failed"), "new_gates": new.get("gates_failed"),
                        "changed": changed})
        if changed:
            log(f"  {qid}: score {old.get('score')} -> {new.get('score')} | "
                f"excluded samples {len(old.get('excluded') or [])} -> {len(new.get('excluded') or [])} | "
                f"gates {old.get('gates_failed')} -> {new.get('gates_failed')}"
                + (f" | vetoes {veto_old or 'none'} -> {veto_new or 'none'}" if veto_old != veto_new else ""))
    log(f"Re-aggregated scores for {len(changes)} question(s) ({sum(1 for c in changes if c['changed'])} changed).")

    write_leaderboard(run_dir, version)
    log(f"Refreshed leaderboard and check results: {run_dir / 'leaderboard.md'}")
    return {"updated_tasks": updated_tasks, "reaggregated": len(changes),
            "changed": sum(1 for c in changes if c["changed"]), "details": changes}
