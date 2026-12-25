"""Scoring: judge agents evaluate each question against the rubric and aggregate scores."""
from __future__ import annotations

from pathlib import Path
from typing import Any, Dict, List, Optional

from . import config
from .codex import TaskSpec, answer_text
from .explore import LEGACY_SOLVED, checks_passed, record_gaps, record_text
from .questions import card
from .templates import Judge, Rubric, network_rule, render
from .util import last_json, now_iso, read_json, sha256_text, write_json

CONFIDENCE = ("low", "medium", "high")


VETO_REASON = ("<if a veto is yes: the concrete flaw, with the source, the numbers, the false statement or the step; "
               "otherwise an empty string>")


def output_format(dims: List[str], facts: Optional[List[str]] = None, vetoes: Optional[List[str]] = None) -> str:
    lines = []
    if facts:
        lines.append('"facts": {' + ", ".join(f'"{f}": "<...>"' for f in facts) + "}")
    lines.append('"scores": {' + ", ".join(f'"{d}": <integer 1-10>' for d in dims) + "}")
    lines.append('"confidence": {' + ", ".join(f'"{d}": "low | medium | high"' for d in dims) + "}")
    lines.append('"reasons": {' + ", ".join(f'"{d}": "<the reason for this score, in at least one sentence>"' for d in dims) + "}")
    if vetoes:
        lines.append('"vetoes": {' + ", ".join(f'"{v}": "yes | no"' for v in vetoes) + "}")
        lines.append(f'"veto_reason": "{VETO_REASON}"')
    lines.append('"suggestions": "<the changes that would most improve this question>"')
    out = "Answer with one JSON object and nothing after it, in exactly this form:\n{" + ",\n ".join(lines) + "}"
    if facts:
        out += ("\nFill in the facts first, in this order, and base your scores on them. Each fact is a string; "
                "write \"none\" or \"unknown\" rather than leaving one out.")
    return out


def _text(v: Any) -> str:
    if isinstance(v, list):
        return "\n".join(str(x).strip() for x in v if str(x).strip())
    if isinstance(v, dict):
        return "; ".join(f"{k}: {x}" for k, x in v.items())
    return str(v if v is not None else "").strip()


def parse_judgement(text: str, dims: List[str], facts: Optional[List[str]] = None,
                    vetoes: Optional[List[str]] = None) -> Optional[Dict[str, Any]]:
    obj = last_json(text)
    if not isinstance(obj, dict):
        return None
    raw = obj.get("scores") if isinstance(obj.get("scores"), dict) else obj
    scores: Dict[str, float] = {}
    for d in dims:
        try:
            v = float(raw[d])
        except (KeyError, TypeError, ValueError):
            return None
        if not 1 <= v <= 10:
            return None
        scores[d] = v
    reasons = obj.get("reasons") if isinstance(obj.get("reasons"), dict) else {}
    conf_raw = obj.get("confidence") if isinstance(obj.get("confidence"), dict) else {}
    confidence = {}
    for d in dims:
        c = str(conf_raw.get(d) or "").strip().lower()
        if c in CONFIDENCE:
            confidence[d] = c
    facts_raw = obj.get("facts") if isinstance(obj.get("facts"), dict) else {}
    names = list(facts or []) + [k for k in facts_raw if k not in (facts or [])]
    got_facts = {k: _text(facts_raw.get(k)) for k in names if k in facts_raw}
    out = {"scores": scores, "reasons": {d: str(reasons.get(d) or "").strip() for d in dims},
           "confidence": confidence, "facts": got_facts,
           "suggestions": _text(obj.get("suggestions") or obj.get("critique"))}
    if vetoes:
        raw_v = obj.get("vetoes") if isinstance(obj.get("vetoes"), dict) else {}
        out["vetoes"] = {v: str(raw_v.get(v) or "").strip().lower() == "yes" for v in vetoes}
        out["veto_reason"] = _text(obj.get("veto_reason"))
    if str(obj.get("recognized") or "").strip():
        out["recognized"] = str(obj["recognized"]).strip()
    return out


def calibration_block(examples: str) -> str:
    if not examples.strip():
        return ""
    return ("Here are questions that expert reviewers in our group have already scored on the same rubric, "
            "with their reasons. Use them to calibrate your scale; do not copy their scores.\n\n" + examples.strip())


def record_for(expl: Optional[Dict[str, Any]], sees: List[str]) -> str:
    parts = tuple(p for p in ("scout", "exploration") if p in sees)
    if not parts:
        return "Not shown to you."
    return record_text(expl, parts=parts)


def judge_specs(q: Dict[str, Any], expl: Optional[Dict[str, Any]], judges: List[Judge], rubric: Rubric,
                examples: str, cfg: Dict[str, Any], base: str,
                topic_values: Optional[Dict[str, str]] = None) -> List[TaskSpec]:
    specs = []
    minutes = config.timeout(cfg, "judge")
    for j in judges:
        st = j.settings(cfg)
        prompt = render(j.body, {
            **(topic_values or {}),
            "question": card(q, with_why="motivation" in j.sees),
            "record": record_for(expl, j.sees),
            "rubric": rubric.render(j.dims),
            "output_format": output_format(j.dims, j.facts, j.vetoes),
            "calibration_examples": calibration_block(examples),
            "judge_name": j.name,
            "dimensions": ", ".join(j.dims),
            **config.time_values(cfg, minutes),
            "network_rule": network_rule(st["web_search"], st["shell_network"]),
        }, name=j.path)
        for k in range(1, j.samples + 1):
            specs.append(TaskSpec(
                task_id=f"{base}/judge-{j.name}-s{k}", prompt=prompt, role="judge", timeout_minutes=minutes,
                model=st["model"], effort=st["effort"], web_search=st["web_search"],
                shell_network=st["shell_network"],
                check=(lambda dims, facts: (lambda t: parse_judgement(t, dims, facts) is not None))(
                    list(j.dims), list(j.facts)),
                expect={"dims": list(j.dims), "facts": list(j.facts), "vetoes": list(j.vetoes)},
                meta={"qid": q["qid"], "judge": j.name, "sample": k}))
    return specs


def aggregate(q: Dict[str, Any], results: Dict[str, Optional[Dict[str, Any]]], specs: List[TaskSpec],
              judges: List[Judge], rubric: Rubric, version: str, status: Optional[str]) -> Dict[str, Any]:
    by_judge_samples: Dict[str, List[Dict[str, float]]] = {}
    veto_votes: Dict[Any, List[Any]] = {}
    judgements, missing, excluded = [], [], []
    for s in specs:
        r = results.get(s.task_id)
        j = s.meta["judge"]
        if r is None or not r.get("usable"):
            missing.append({"task": s.task_id, "why": (r or {}).get("problem") or "not_run"})
            continue
        if r.get("violations"):
            excluded.append({"task": s.task_id, "why": "network_violation"})
            continue
        judge = next(x for x in judges if x.name == j)
        v = parse_judgement(answer_text(r), judge.dims, judge.facts, judge.vetoes)
        if v is None:
            missing.append({"task": s.task_id, "why": "unparsable_answer"})
            continue
        by_judge_samples.setdefault(j, []).append(v["scores"])
        for name, cast in (v.get("vetoes") or {}).items():
            veto_votes.setdefault((j, name), []).append((cast, v.get("veto_reason") or ""))
        judgements.append(dict(v, judge=j, sample=s.meta["sample"], task=s.task_id,
                               commands_run=int(r.get("commands_run") or 0),
                               searches_run=int(r.get("searches_run") or 0),
                               model=r.get("model"), effort=r.get("effort")))
    by_judge = {j: {d: round(sum(x[d] for x in rows) / len(rows), 3) for d in rows[0]}
                for j, rows in by_judge_samples.items() if rows}
    weights = {j.name: j.weight for j in judges}
    dims: Dict[str, Optional[float]] = {}
    for d in rubric.dims:
        num = sum(weights[j] * s[d] for j, s in by_judge.items() if d in s)
        den = sum(weights[j] for j, s in by_judge.items() if d in s)
        dims[d] = round(num / den, 3) if den else None
    score = rubric.score(dims)
    vetoes = []
    for (j, name), votes in sorted(veto_votes.items()):
        yes = [why for cast, why in votes if cast]
        if 2 * len(yes) > len(votes):
            vetoes.append({"veto": name, "judge": j, "votes": len(yes), "samples": len(votes),
                           "reason": next((w for w in yes if w), "")})
    return {"qid": q["qid"], "version": version, "dims": dims, "score": score,
            "gates_failed": rubric.check_gates(dims), "status": status, "by_judge": by_judge,
            "vetoes": vetoes, "samples": len(judgements), "missing": missing, "excluded": excluded,
            "judgements": judgements, "scored_at": now_iso()}


DELIVERABLE_STATUSES = ("open", "posed_open", None, "settled", "guess_settled", "disputed")
LEGACY_DELIVERABLE = ("proved", "refuted")
VETO_TEXT = "No (fatal flaw flagged by referee)"
SETTLED_TEXT = {
    2: "Yes (settled, checked twice by same model, unverified by human)",
    1: "Yes (settled, checked once by same model, unverified by human)",
    0: "Yes (settled, unchecked)",
}
LEGACY_LABELS = {"proved": "proved", "refuted": "refuted"}


def vetoed(scores: Optional[Dict[str, Any]]) -> List[Dict[str, Any]]:
    return list((scores or {}).get("vetoes") or [])


def finished(scores: Optional[Dict[str, Any]], expl: Optional[Dict[str, Any]] = None,
             check_record: bool = True) -> bool:
    ok = bool(scores) and scores.get("score") is not None and not scores.get("gates_failed") \
        and not vetoed(scores) and scores.get("status") in DELIVERABLE_STATUSES + LEGACY_DELIVERABLE
    if ok and check_record:
        ok = not record_gaps(expl)
    return ok


def deliverable_text(scores: Optional[Dict[str, Any]], expl: Optional[Dict[str, Any]]) -> str:
    if vetoed(scores):
        return VETO_TEXT
    if not finished(scores, expl, check_record=False):
        return "No"
    gaps = record_gaps(expl)
    if "scout" in gaps:
        return "No (missing literature scout)"
    if "exploration" in gaps:
        return "No (missing exploration record)"
    st = (scores or {}).get("status")
    if st == "settled":
        return SETTLED_TEXT[checks_passed(expl)]
    if st == "guess_settled":
        return "Yes (only conjecture settled; question remains open)"
    if st == "disputed":
        return "Yes (disputed: checks disagree)"
    if st in LEGACY_SOLVED:
        return (f"Yes ({LEGACY_LABELS[st]}, "
                + ("checked once by same model, unverified by human"
                   if checks_passed(dict(expl or {}, status=st))
                   else "unchecked") + ")")
    return "Yes"


def deliverable_mark(row: Dict[str, Any], blank: str = "") -> str:
    text = row.get("deliverable") or "No"
    if row.get("finished"):
        if text.startswith("Yes"):
            return "Deliverable" + text[3:]
        return f"Deliverable ({text})" if text and text != "No" else "Deliverable"
    if text.startswith("No"):
        rest = text[2:].strip()
        return rest or blank
    return text or blank


def veto_text(scores: Optional[Dict[str, Any]]) -> str:
    out = []
    for v in vetoed(scores):
        name = "fatal flaw" if v.get("veto") == "fatal_flaw" else v.get("veto")
        out.append(f"Judge {v.get('judge')} flagged {name} ({v.get('veto')}, "
                   f"{v.get('votes')}/{v.get('samples')} samples): "
                   + (v.get("reason") or "no reason given"))
    return "; ".join(out)


class Scorer:
    def __init__(self, ctx, prompts, version: str, scope: str):
        self.ctx, self.prompts, self.version, self.scope = ctx, prompts, version, scope
        self.rubric = prompts.rubric()
        self.judges = prompts.judges()
        self.examples = prompts.calibration_examples()

    @staticmethod
    def _candidates(tasks: Path, qid: str, name: str):
        if not tasks.is_dir():
            return
        for scope_dir in sorted(p for p in tasks.iterdir() if p.is_dir()):
            yield scope_dir / qid / name
            for sub in sorted(p for p in scope_dir.iterdir() if p.is_dir() and p.name.startswith(("judges-", "rescore-"))):
                yield sub / qid / name

    def _reuse(self, spec: TaskSpec) -> None:
        runner = self.ctx.runner
        target = runner.task_dir(spec)
        if (target / "result.json").exists():
            return
        tasks = runner.run_dir / "tasks"
        want = sha256_text(spec.prompt)
        name = Path(spec.task_id).name
        model = spec.model or config.role_model(self.ctx.cfg, "judge")
        effort = spec.effort or config.role_effort(self.ctx.cfg, "judge")
        for cand in self._candidates(tasks, spec.meta["qid"], name):
            if cand == target or not (cand / "prompt.txt").is_file():
                continue
            res = read_json(cand / "result.json")
            if not res or not res.get("usable") or res.get("violations"):
                continue
            if res.get("model") != model or res.get("effort") != effort:
                continue
            if "web_search" in res and spec.web_search is not None and bool(res["web_search"]) != bool(spec.web_search):
                continue
            if sha256_text((cand / "prompt.txt").read_text(encoding="utf-8")) != want:
                continue
            target.mkdir(parents=True, exist_ok=True)
            (target / "prompt.txt").write_text(spec.prompt, encoding="utf-8")
            write_json(target / "result.json", dict(res, task_id=spec.task_id, cost_usd=0.0, estimated_usd=0.0,
                                                    reused_cost_usd=res.get("cost_usd"),
                                                    reused_from=res.get("reused_from") or str(cand.relative_to(tasks))))
            return

    def run(self, q: Dict[str, Any], expl: Optional[Dict[str, Any]]) -> Optional[Dict[str, Any]]:
        store, runner = self.ctx.store, self.ctx.runner
        old = store.scores(q["qid"], self.version)
        if old and not old.get("incomplete"):
            return old
        note = getattr(self.ctx, "note_stage", None)
        if note:
            note(q, "judge")
        specs = judge_specs(q, expl, self.judges, self.rubric, self.examples, self.ctx.cfg,
                            f"{self.scope}/{q['qid']}", self.prompts.topic_values)
        for s in specs:
            self._reuse(s)
        results = runner.run_many(specs)
        if any(results.get(s.task_id) is None for s in specs):
            return None
        agg = aggregate(q, results, specs, self.judges, self.rubric, self.version, (expl or {}).get("status"))
        write_json(store.path(q["qid"]) / "scores" / f"{self.version}.json", agg)
        return agg


def judgements_text(scores: Optional[Dict[str, Any]]) -> str:
    if not scores or not scores.get("judgements"):
        return "No judgements are available."
    out = []
    for jd in scores["judgements"]:
        conf = jd.get("confidence") or {}
        line = ", ".join(f"{d} {v:g}" + (f" ({conf[d]} confidence)" if conf.get(d) else "")
                         for d, v in jd["scores"].items())
        block = [f'Judge "{jd["judge"]}" (sample {jd["sample"]}): {line}']
        for k, v in (jd.get("facts") or {}).items():
            if v:
                block.append(f"  Fact {k}: {v}")
        for d, why in jd.get("reasons", {}).items():
            if why:
                block.append(f"  {d}: {why}")
        for name, cast in (jd.get("vetoes") or {}).items():
            if cast:
                block.append(f"  Veto {name}: yes. " + (jd.get("veto_reason") or "(no reason given)"))
        sugg = jd.get("suggestions") or jd.get("critique")
        if sugg:
            block.append(f"  What would most improve the question: {sugg}")
        if jd.get("recognized"):
            block.append(f"  Recognized as: {jd['recognized']}")
        out.append("\n".join(block))
    s = scores.get("score")
    out.append(f"Combined score: {s:.1f} out of 10." if s is not None else "Combined score: not available.")
    if scores.get("gates_failed"):
        out.append("Minimum scores not reached: " + "; ".join(scores["gates_failed"]) + ".")
    for v in vetoed(scores):
        out.append(f'Veto in effect: {v.get("veto")}, cast by judge "{v.get("judge")}". '
                   + (v.get("reason") or "(no reason given)"))
    return "\n\n".join(out)
