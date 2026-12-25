"""Summary of the lessons from earlier questions for the proposers (``{{lessons}}``)."""
from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .explore import checks_passed
from .judge import vetoed
from .questions import Store

MAX_CHARS = 6000
CUT = 200
NONE_YET = "None yet."
REASON_DIMS = ("S", "I", "F", "N", "T")
FALLBACK_NAMES = {"S": "Stakes of the problem", "I": "Impact", "V": "Value", "N": "Novelty", "F": "Fit",
                  "T": "Tractability"}
CHECKED_EN = {2: "checked twice by models of the same kind", 1: "checked once by models of the same kind",
              0: "not checked"}
SOLVED = (("settled", "answered by the preliminary exploration ({checked}); it stays in the pool as a result"),)
SOLVED_HEADING = ('Questions that the preliminary exploration settled (each is now a result: build on it or cite it '
                  'under "known", and do not propose it again):')
GUESS = (("guess_settled", "only the proposer's guess was settled; the question is still open"),)
GUESS_HEADING = ("Proposals in which only the proposer's guess was settled (the question is still open; ask for the "
                 "thing itself, and keep your guess apart):")
REJECTED = (("answered", "already answered in the literature"),
            ("ill_posed", "ill-posed as written"))
REJECTED_HEADING = "Questions that turned out to be already answered or ill-posed:"
SETTLED = SOLVED + GUESS + REJECTED


def reason_dims(rubric: Any = None) -> List[Tuple[str, str]]:
    if rubric is None:
        return [(d, FALLBACK_NAMES[d]) for d in REASON_DIMS]
    dims = getattr(rubric, "dims", {}) or {}
    wanted = [("V" if d == "I" and "I" not in dims else d) for d in REASON_DIMS]
    return [(d, dims[d].name) for d in wanted if d in dims]


def _cut(text: str, n: int = CUT) -> str:
    text = re.sub(r"\s+", " ", str(text or "")).strip()
    return text if len(text) <= n else text[:n - 1].rstrip() + "…"


def _reason(scores: Dict[str, Any], dim: str, judge_dims: Dict[str, int]) -> str:
    best: Optional[Tuple[int, int, str]] = None
    for jd in scores.get("judgements") or []:
        why = (jd.get("reasons") or {}).get(dim)
        if not why:
            continue
        key = (judge_dims.get(jd.get("judge"), 99), int(jd.get("sample") or 1), str(why))
        if best is None or key[:2] < best[:2]:
            best = key
    return _cut(best[2]) if best else ""


def _why_settled(status: str, expl: Dict[str, Any]) -> str:
    scout = expl.get("scout") or {}
    if status == "ill_posed":
        return _cut(scout.get("issues") or scout.get("summary") or "")
    if status == "answered" and scout.get("verdict") == "ANSWERED":
        return _cut(scout.get("summary") or "")
    want = {"settled": ("SETTLED",), "answered": ("KNOWN",),
            "guess_settled": ("CONJECTURE_ONLY", "SETTLED", "KNOWN")}.get(status, ())
    for e in expl.get("explorers") or []:
        if e.get("outcome") in want:
            return _cut(e.get("answer") or e.get("summary") or e.get("evidence") or "")
    return _cut(scout.get("summary") or "")


def _flaw(x: Dict[str, Any]) -> str:
    v = vetoed(x["scores"])
    return f"; fatal flaw found by the referee: {_cut(v[0].get('reason') or '(no reason given)')}" if v else ""


def _status(x: Dict[str, Any]) -> Optional[str]:
    return (x.get("expl") or {}).get("status") or x["scores"].get("status")


def collect(sources: Sequence[Tuple], version: str) -> List[Dict[str, Any]]:
    out = []
    for src in sources:
        run_dir, before_round = src[0], src[1]
        ver = src[2] if len(src) > 2 and src[2] else version
        store = Store(run_dir)
        for q in store.all():
            if q.get("duplicate_of"):
                continue
            if before_round is not None and int(q.get("round") or 0) >= before_round:
                continue
            s = store.scores(q["qid"], ver)
            if not s:
                continue
            out.append({"q": q, "scores": s, "expl": store.exploration(q["qid"]) or {},
                        "run": Path(run_dir).name})
    return out


def build(items: List[Dict[str, Any]], judge_dims: Dict[str, int], max_chars: int = MAX_CHARS,
          dims_quoted: Optional[List[Tuple[str, str]]] = None) -> str:
    scored = sorted((x for x in items if x["scores"].get("score") is not None),
                    key=lambda x: (-x["scores"]["score"], x["run"], x["q"]["qid"]))
    settled = [x for x in items if _status(x) in {s for s, _ in SETTLED}]
    if not scored and not settled:
        return NONE_YET
    top = scored[:3]
    bottom = [x for x in scored[3:]][-3:]

    def entry(i: int, x: Dict[str, Any]) -> str:
        s = x["scores"]
        dims = ", ".join(f"{d} {v:.1f}" for d, v in (s.get("dims") or {}).items() if v is not None)
        lines = [f'{i}. "{_cut(x["q"]["title"], 120)}" (selection score {s["score"]:.1f}; {dims}{_flaw(x)})',
                 f"   Statement: {_cut(x['q']['statement'])}"]
        for d, name in (dims_quoted if dims_quoted is not None else reason_dims()):
            why = _reason(s, d, judge_dims)
            if why:
                lines.append(f"   {name} ({d}): {why}")
        return "\n".join(lines)

    blocks: List[str] = []
    if top:
        blocks.append("Highest-scored questions so far (selection score out of 10):")
        blocks += [entry(i, x) for i, x in enumerate(top, 1)]
    if bottom:
        blocks.append("Lowest-scored questions so far:")
        blocks += [entry(i, x) for i, x in enumerate(reversed(bottom), 1)]
    order = sorted(settled, key=lambda x: (x["run"], x["q"]["qid"]))
    solved = [x for x in order if _status(x) in dict(SOLVED)]
    if solved:
        blocks.append(SOLVED_HEADING)
        for x in solved:
            st, sc = _status(x), x["scores"].get("score")
            label = dict(SOLVED)[st].format(checked=CHECKED_EN[checks_passed(dict(x["expl"], status=st))])
            why = _why_settled(st, x["expl"])
            blocks.append(f'- "{_cut(x["q"]["title"], 120)}"' + (f" (selection score {sc:.1f})" if sc is not None else "")
                          + f": {label}{_flaw(x)}" + (f". {why}" if why else ""))
    guessed = [x for x in order if _status(x) in dict(GUESS)]
    if guessed:
        blocks.append(GUESS_HEADING)
        for x in guessed:
            st, sc = _status(x), x["scores"].get("score")
            why = _why_settled(st, x["expl"])
            blocks.append(f'- "{_cut(x["q"]["title"], 120)}"' + (f" (selection score {sc:.1f})" if sc is not None else "")
                          + f": {dict(GUESS)[st]}{_flaw(x)}" + (f". {why}" if why else ""))
    rejected = [x for x in order if _status(x) in dict(REJECTED)]
    if rejected:
        blocks.append(REJECTED_HEADING)
        for x in rejected:
            st = _status(x)
            why = _why_settled(st, x["expl"])
            blocks.append(f'- "{_cut(x["q"]["title"], 120)}": {dict(REJECTED)[st]}{_flaw(x)}' + (f". {why}" if why else ""))
    out = ""
    for b in blocks:
        nxt = (out + "\n" + b) if out else b
        if len(nxt) > max_chars:
            break
        out = nxt
    return out or NONE_YET


def own_version(run_dir: Path, default: str) -> str:
    try:
        meta = json.loads((Path(run_dir) / "run.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return default
    if not isinstance(meta, dict):
        return default
    return meta.get("scoring_version") or default


def lessons(run_dir: Path, before_round: Optional[int], others: Sequence[Path], version: str,
            judges: Sequence[Any], rubric: Any = None) -> str:
    sources: List[Tuple] = [(Path(run_dir), before_round, version)]
    sources += [(Path(o), None, own_version(Path(o), version)) for o in others
                if Path(o).resolve() != Path(run_dir).resolve()]
    judge_dims = {j.name: len(j.dims) for j in judges}
    return build(collect(sources, version), judge_dims, dims_quoted=reason_dims(rubric))
