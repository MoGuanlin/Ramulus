"""How well the model judges agree with human reviewers across scoring versions."""
from __future__ import annotations

import itertools
import math
import random
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .explore import checks_passed
from .questions import Store
from .review import load_reviews
from .templates import PromptSet
from .topic import run_prompts
from .util import fmt_score, now_iso, read_json, write_json, write_text

SEED = 42


def avg_ranks(xs: Sequence[float]) -> List[float]:
    order = sorted(range(len(xs)), key=lambda i: xs[i])
    ranks = [0.0] * len(xs)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and xs[order[j + 1]] == xs[order[i]]:
            j += 1
        for k in range(i, j + 1):
            ranks[order[k]] = (i + j) / 2 + 1
        i = j + 1
    return ranks


def pearson(x: Sequence[float], y: Sequence[float]) -> Optional[float]:
    n = len(x)
    if n < 3:
        return None
    mx, my = sum(x) / n, sum(y) / n
    sxx = sum((a - mx) ** 2 for a in x)
    syy = sum((b - my) ** 2 for b in y)
    if sxx == 0 or syy == 0:
        return None
    return sum((a - mx) * (b - my) for a, b in zip(x, y)) / math.sqrt(sxx * syy)


def spearman(x: Sequence[float], y: Sequence[float]) -> Optional[float]:
    return pearson(avg_ranks(x), avg_ranks(y))


def concordance(x: Sequence[float], y: Sequence[float]) -> Optional[float]:
    agree = total = 0
    for i, j in itertools.combinations(range(len(x)), 2):
        dx, dy = x[i] - x[j], y[i] - y[j]
        if dx == 0 or dy == 0:
            continue
        total += 1
        agree += (dx > 0) == (dy > 0)
    return agree / total if total else None


def bootstrap(x: Sequence[float], y: Sequence[float], fn, n: int = 2000, seed: int = SEED) -> Tuple[Optional[float], Optional[float]]:
    if len(x) < 4:
        return None, None
    rng = random.Random(seed)
    vals = []
    idx = list(range(len(x)))
    for _ in range(n):
        s = [rng.choice(idx) for _ in idx]
        v = fn([x[i] for i in s], [y[i] for i in s])
        if v is not None:
            vals.append(v)
    if len(vals) < n // 2:
        return None, None
    vals.sort()
    return vals[int(0.05 * (len(vals) - 1))], vals[int(0.95 * (len(vals) - 1))]


def _f(x: Optional[float], digits: int = 2) -> str:
    return "–" if x is None else f"{x:.{digits}f}"


def human_means(ratings: List[Dict[str, Any]]) -> Dict[str, Dict[str, Tuple[float, int]]]:
    acc: Dict[str, Dict[str, List[float]]] = {}
    for r in ratings:
        for d, v in r["scores"].items():
            acc.setdefault(r["qid"], {}).setdefault(d, []).append(v)
    return {q: {d: (sum(v) / len(v), len(v)) for d, v in ds.items()} for q, ds in acc.items()}


def inter_rater(ratings: List[Dict[str, Any]], dims: List[str]) -> Dict[str, Dict[str, Any]]:
    by: Dict[str, Dict[str, Dict[str, float]]] = {}
    for r in ratings:
        for d, v in r["scores"].items():
            by.setdefault(d, {}).setdefault(r["reviewer"], {})[r["qid"]] = v
    out = {}
    for d in dims:
        rv = by.get(d, {})
        rhos = []
        for a, b in itertools.combinations(sorted(rv), 2):
            common = sorted(set(rv[a]) & set(rv[b]))
            if len(common) >= 4:
                rho = spearman([rv[a][q] for q in common], [rv[b][q] for q in common])
                if rho is not None:
                    rhos.append(rho)
        out[d] = {"pairs": len(rhos), "mean_rho": sum(rhos) / len(rhos) if rhos else None,
                  "reviewers": len(rv)}
    return out


def version_sources(run_dir: Path) -> List[Tuple[str, Path]]:
    run_dir = Path(run_dir)
    meta = read_json(run_dir / "run.json", {})
    out = [(meta.get("scoring_version"), run_dir / "prompts")]
    base = run_dir / "scoring_versions"
    if base.is_dir():
        extra = sorted((p for p in base.iterdir() if p.is_dir()), key=lambda p: (read_json(p / "version.json", {})
                                                                               .get("created_at", ""), p.name))
        out += [(p.name, p) for p in extra if p.name != meta.get("scoring_version")]
    return [(v, p) for v, p in out if v]


def _agree(model: Dict[str, float], human: Dict[str, float]) -> Dict[str, Any]:
    qs = sorted(set(model) & set(human))
    x, y = [model[q] for q in qs], [human[q] for q in qs]
    lo, hi = bootstrap(x, y, spearman)
    diffs = [a - b for a, b in zip(x, y)]
    return {"n": len(qs), "rho": spearman(x, y), "ci": [lo, hi], "concordance": concordance(x, y),
            "bias": sum(diffs) / len(diffs) if diffs else None,
            "mae": sum(abs(d) for d in diffs) / len(diffs) if diffs else None}


def calibrate(run_dir: Path, versions: Optional[List[str]] = None) -> Tuple[str, Dict[str, Any]]:
    run_dir = Path(run_dir)
    store = Store(run_dir)
    reviews = load_reviews(run_dir)
    ratings, pairs = reviews["ratings"], reviews["pairs"]
    hm = human_means(ratings)
    dims_h = sorted({d for r in ratings for d in r["scores"]})
    sources = version_sources(run_dir)
    if versions:
        sources = [(v, p) for v, p in sources if v in versions]
    data: Dict[str, Any] = {"created_at": now_iso(), "reviewed": len(hm), "ratings": len(ratings),
                            "pair_judgements": len(pairs), "reviewers": sorted({r["reviewer"] for r in ratings + pairs}),
                            "versions": {}, "inter_rater": inter_rater(ratings, dims_h)}
    for v, src in sources:
        try:
            ps = run_prompts(run_dir) if Path(src) == run_dir / "prompts" else PromptSet.load(src)
            excluded = set(ps.calibration_qids())
        except Exception:
            excluded = set()
        model = {q: store.scores(q, v) for q in store.ids()}
        model = {q: s for q, s in model.items() if s and s.get("score") is not None and q not in excluded}
        vd: Dict[str, Any] = {"excluded_as_examples": sorted(excluded), "scored": len(model), "dims": {},
                              "judges": {}, "score_vs_O": None, "pairs": None}
        for d in dims_h:
            m = {q: s["dims"].get(d) for q, s in model.items() if s["dims"].get(d) is not None}
            h = {q: x[d][0] for q, x in hm.items() if d in x}
            vd["dims"][d] = _agree(m, h)
        if "O" in dims_h:
            vd["score_vs_O"] = _agree({q: s["score"] for q, s in model.items()},
                                      {q: x["O"][0] for q, x in hm.items() if "O" in x})
            judges = sorted({j for s in model.values() for j in s.get("by_judge", {})})
            for j in judges:
                m = {q: s["by_judge"][j]["O"] for q, s in model.items() if "O" in s.get("by_judge", {}).get(j, {})}
                if m:
                    vd["judges"][j] = _agree(m, {q: x["O"][0] for q, x in hm.items() if "O" in x})
        if pairs:
            agree = decided = ties = 0
            for p in pairs:
                sa, sb = (model.get(p["a"]) or {}).get("score"), (model.get(p["b"]) or {}).get("score")
                if p["winner"] is None or sa is None or sb is None:
                    continue
                if sa == sb:
                    ties += 1
                    continue
                decided += 1
                agree += (p["winner"] == p["a"]) == (sa > sb)
            vd["pairs"] = {"decided": decided, "agree": agree, "rate": agree / decided if decided else None,
                           "model_ties": ties}
        data["versions"][v] = vd
    data["controls"] = {}
    for v, _src in version_sources(run_dir):
        c = read_json(run_dir / "controls" / f"{v}.json")
        if c:
            data["controls"][v] = {"passed": c.get("passed"), "complete": c.get("complete"), "total": c.get("total"),
                                   "failed": [r["cid"] for r in c.get("controls", []) if r.get("complete") and not r.get("passed")]}
    md = _markdown(run_dir, store, data, hm, ratings, sources)
    return md, data


def _disagreements(store: Store, version: str, hm, ratings, k: int = 5) -> List[str]:
    model = {q: store.scores(q, version) for q in store.ids()}
    common = [q for q in hm if "O" in hm[q] and model.get(q) and model[q].get("score") is not None]
    if len(common) < 3:
        return []
    mr = dict(zip(common, avg_ranks([model[q]["score"] for q in common])))
    hr = dict(zip(common, avg_ranks([hm[q]["O"][0] for q in common])))
    worst = sorted(common, key=lambda q: -abs(mr[q] - hr[q]))[:k]
    out = []
    for q in worst:
        s, qq = model[q], store.get(q)
        side = "model ranked higher than humans" if mr[q] > hr[q] else "model ranked lower than humans"
        out.append(f"### {q}: {qq['title']} ({side})")
        out.append(f"Model: selection score {fmt_score(s['score'])}, "
                   + ", ".join(f"{d} {fmt_score(x)}" for d, x in s["dims"].items())
                   + f"; Humans: O mean {hm[q]['O'][0]:.1f} ({hm[q]['O'][1]} reviewers)")
        for r in ratings:
            if r["qid"] == q and r.get("comment"):
                out.append(f"- Reviewer {r['reviewer']}: {r['comment']}")
        for jd in s.get("judgements", []):
            why = jd.get("reasons", {}).get("O") or ""
            out.append(f"- Judge {jd['judge']} (O {jd['scores'].get('O', '–')}): {why}")
        out.append("")
    return out


def _markdown(run_dir: Path, store: Store, data: Dict[str, Any], hm, ratings, sources) -> str:
    meta = read_json(run_dir / "run.json", {})
    lines = [f"# Scoring Calibration: Run {meta.get('name', run_dir.name)} ({data['created_at']})", "",
             f"Human reviews: {data['reviewed']} questions, {data['ratings']} ratings, "
             f"{data['pair_judgements']} pairwise comparisons, "
             f"reviewers: {', '.join(data['reviewers']) or 'none'}.", ""]
    if data.get("controls"):
        lines.append("Control questions (known-answer benchmarks, `./qloop.sh controls`): " + "; ".join(
            f"version {v} passed {c['passed']}/{c['total']} ({c['complete']} completed"
            + (f", failed: {', '.join(c['failed'])}" if c.get("failed") else "") + f", see controls/{v}.md)"
            for v, c in data["controls"].items())
            + ". Failures on control questions often pinpoint rubric or judge prompt issues more directly than human agreement metrics.")
        lines.append("")
    else:
        lines += ["Control questions: not run yet (`./qloop.sh controls --name <run>`).", ""]
    if not data["versions"]:
        lines.append("No scoring versions available to compare yet.")
        return "\n".join(lines) + "\n"
    ir = data["inter_rater"]
    if any(x["pairs"] for x in ir.values()):
        lines += ["## Inter-Rater Agreement (Ceiling Reference)", "",
                  "| Dimension | Reviewers | Reviewer pairs | Mean Spearman |", "|---|---|---|---|"]
        for d, x in ir.items():
            lines.append(f"| {d} | {x['reviewers']} | {x['pairs']} | {_f(x['mean_rho'])} |")
        lines.append("")
    lines += ["## Agreement Between Scoring Versions and Human Reviewers", "",
              "rho is Spearman's rank correlation (with a 90% bootstrap interval), concordance is the share of "
              "question pairs ordered identically by both sides (0.5 is chance), and bias is the mean "
              "model-minus-human difference (positive means the model scores higher).", ""]
    for v, _src in sources:
        vd = data["versions"].get(v)
        if vd is None:
            continue
        mark = " (run default)" if v == meta.get("scoring_version") else ""
        lines += [f"### Version {v}{mark}", ""]
        if vd["excluded_as_examples"]:
            lines.append(f"Excluded: {', '.join(vd['excluded_as_examples'])} "
                         "(used as calibration examples in this version).")
        lines += ["| Comparison | Questions | rho | 90% CI | Concordance | Bias | MAE |", "|---|---|---|---|---|---|---|"]
        rows = [(f"Dimension {d}", x) for d, x in vd["dims"].items()]
        if vd["score_vs_O"]:
            rows.append(("Selection score vs. human O", vd["score_vs_O"]))
        rows += [(f"Judge {j} O", x) for j, x in vd["judges"].items()]
        for name, x in rows:
            lo, hi = x["ci"]
            lines.append(f"| {name} | {x['n']} | {_f(x['rho'])} | {_f(lo)} to {_f(hi)} | {_f(x['concordance'])} | "
                         f"{_f(x['bias'], 1)} | {_f(x['mae'], 1)} |")
        if vd["pairs"]:
            p = vd["pairs"]
            lines.append(f"\nPairwise comparisons: of {p['decided']} decided human pairs, the model agreed on "
                         f"{p['agree']} ({_f(p['rate'])}); {p['model_ties']} model ties.")
        lines.append("")
    latest = sources[-1][0]
    dis = _disagreements(store, latest, hm, ratings)
    if dis:
        lines += [f"## Largest Model-Human Disagreements (Version {latest}, by O Rank Difference)", "",
                  "Focus on this section when refining scoring prompts: considerations cited by human reviewers "
                  "but missed by model judges usually point to gaps in the rubric or judge instructions.", ""]
        lines += dis
    return "\n".join(lines) + "\n"


STATE_EN = {"settled": "settled", "disputed": "disputed (the second check found a gap)",
            "guess_settled": "only the conjecture settled", "answered": "already answered in the literature",
            "ill_posed": "judged ill-posed by the scout", "posed_open": "open", "open": "open"}


def suggest_examples(run_dir: Path, k: int = 4) -> str:
    store = Store(run_dir)
    ratings = load_reviews(run_dir)["ratings"]
    hm = human_means(ratings)
    spread: Dict[str, float] = {}
    for q in hm:
        vals = [r["scores"]["O"] for r in ratings if r["qid"] == q and "O" in r["scores"]]
        if vals:
            spread[q] = max(vals) - min(vals)
    cands = sorted((q for q in spread if spread[q] <= 2), key=lambda q: -hm[q]["O"][0])
    pack = ((read_json(Path(run_dir) / "run.json", {}) or {}).get("topic") or {}).get("name") or "<topic-pack>"
    pick = cands[:k // 2] + [q for q in cands[::-1][:k - k // 2] if q not in cands[:k // 2]]
    out = ["<!-- Candidate calibration examples selected from human reviews: high- and low-scoring questions",
           "with strong reviewer agreement (O range <= 2 points).",
           f"To use them, copy the desired sections below into topics/{pack}/calibration_examples.md and run rescore to compare.",
           "Questions included as calibration examples are automatically excluded from agreement statistics for that version. -->", ""]
    for q in pick:
        qq = store.get(q)
        expl = store.exploration(q) or {}
        scout = (expl.get("scout") or {}).get("verdict") or "none"
        outcomes = ", ".join(e.get("outcome") or "no report" for e in expl.get("explorers", [])) or "not made"
        scores = ", ".join(f"{d} {x[0]:.1f}" for d, x in sorted(hm[q].items()))
        reasons = [r["comment"] for r in ratings if r["qid"] == q and r.get("comment")]
        state = STATE_EN.get(expl.get("status") or "")
        if expl.get("status") == "settled":
            state += {2: " (checked twice by models of the same kind)", 1: " (checked once by a model of the same kind)",
                      0: " (not checked)"}[checks_passed(expl)]
        record = (f"literature scout {scout}; exploration: {state}." if state
                  else f"literature scout {scout}; preliminary attempt {outcomes}.")
        out += [f"### Example: {q}"] + ([f"Problem: {qq['problem']}"] if qq.get("problem") else []) + [
                f"Question: {qq['title']}. {qq['statement']}",
                f"Record: {record}",
                f"Reviewers' scores (mean of {hm[q].get('O', (0, 0))[1]}): {scores}",
                "Reviewers' reasons: " + (" / ".join(reasons) if reasons else "(none given)"), ""]
    return "\n".join(out) + "\n"


def write_report(run_dir: Path, versions: Optional[List[str]] = None) -> Tuple[Path, Dict[str, Any]]:
    md, data = calibrate(run_dir, versions)
    stamp = data["created_at"].replace(":", "").replace("-", "")
    out = Path(run_dir) / "calibration"
    write_text(out / f"report-{stamp}.md", md)
    write_json(out / f"report-{stamp}.json", data)
    write_text(out / "latest.md", md)
    write_text(out / "suggested_examples.md", suggest_examples(run_dir))
    return out / f"report-{stamp}.md", data
