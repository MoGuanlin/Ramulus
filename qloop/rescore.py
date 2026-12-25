"""Score existing questions again with other scoring prompts."""
from __future__ import annotations

import shutil
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional

from .codex import Runner, parallel
from .judge import Scorer
from .ledger import Ledger
from .questions import Store
from .templates import PromptSet
from .util import now_iso, write_json


class _Ctx:
    def __init__(self, cfg, store, runner, scope):
        self.cfg, self.store, self.runner, self.scope = cfg, store, runner, scope


def snapshot_scoring(prompts: PromptSet, run_dir: Path, source: Path, cfg: Dict[str, Any]) -> str:
    version = prompts.scoring_version(cfg)
    dst = Path(run_dir) / "scoring_versions" / version
    if not (dst / "version.json").exists():
        tmp = dst.with_name(dst.name + ".tmp")
        if tmp.exists():
            shutil.rmtree(tmp)
        tmp.mkdir(parents=True)
        for rel, text in prompts.scoring_texts().items():
            p = tmp / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text, encoding="utf-8")
        topic = prompts.topic
        if topic is not None:
            try:
                card = (Path(topic.root) / "topic.md").read_text(encoding="utf-8")
            except OSError:
                card = ""
            (tmp / "topic.md").write_text(card, encoding="utf-8")
        write_json(tmp / "version.json", {"version": version, "created_at": now_iso(), "source": str(source),
                                          "files": prompts.scoring_files(), "filled": topic is not None,
                                          "topic": ({"name": topic.name, "source": str(topic.root),
                                                     "pack_version": topic.version} if topic is not None else None),
                                          "judge_settings": prompts.judge_settings(cfg)})
        if dst.exists():
            shutil.rmtree(dst)
        tmp.rename(dst)
    return version


def rescore(run_dir: Path, cfg: Dict[str, Any], prompts: PromptSet, prompts_src: Path, qids: List[str],
            cap_usd: Optional[float], log: Callable[[str], None] = print) -> Dict[str, Any]:
    run_dir = Path(run_dir)
    version = snapshot_scoring(prompts, run_dir, prompts_src, cfg)
    store = Store(run_dir)
    scope = f"rescore-{version}"
    ledger = Ledger(cfg, run_dir, scope, cap_usd, None)
    runner = Runner(cfg, run_dir, ledger, log=log)
    ctx = _Ctx(cfg, store, runner, scope)
    scorer = Scorer(ctx, prompts, version, scope)
    skipped = []
    todo = []
    for qid in qids:
        q = store.get(qid)
        expl = store.exploration(qid)
        if not q or not expl or not expl.get("complete"):
            skipped.append(qid)
            continue
        todo.append((q, expl))
    res = parallel(runner, lambda qe: scorer.run(*qe), todo)
    results = {todo[i][0]["qid"]: r for i, r in res.items()}
    return {"version": version, "scores": results, "skipped": skipped, "spend": ledger.totals(), "runner": runner}
