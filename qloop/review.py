"""Human review: export questions for reviewers and import completed review forms."""
from __future__ import annotations

import csv
import random
import re
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from . import inner_fmt
from .explore import record_text
from .questions import Store, card_md
from .report import leaderboard
from .templates import PromptSet
from .topic import run_prompts
from .util import now_iso, read_json, write_json, write_text

KEY_FILE = "key_DO_NOT_SHARE.json"
SAME = {"same", "tie", "=", "equal", "c"}


def choose(run_dir: Path, version: str, top: int, spread: int, seed: int) -> List[str]:
    rows = [r for r in leaderboard(run_dir, version) if r["score"] is not None]
    chosen = [r["best"] for r in rows[:top]]
    rest = rows[top:]
    k = min(spread, len(rest))
    if k:
        rng = random.Random(seed)
        size = len(rest) / k
        for i in range(k):
            part = rest[int(round(i * size)):int(round((i + 1) * size))]
            if part:
                chosen.append(rng.choice(part)["best"])
    return chosen


def _safe(name: str) -> str:
    s = re.sub(r"[^\w.-]+", "_", name.strip(), flags=re.U)
    return s or "reviewer"


INSTRUCTIONS_RATINGS = """Please rate each question according to the rubric below: assign a score from 1 to 10 for every dimension ({dims}); decimals are allowed, and you may leave a cell blank if unsure. Please write 1-2 sentences of rationale in the `comment` column—especially where the rubric conflicts with your intuition, misses an important factor, or where you recognize a known problem. These comments are the primary basis for refining the scoring prompts and are often more valuable than the numbers alone.

- Judge solely from the question statement and attached record; no external literature search is required. The rubric introduction defines what this pipeline targets: problems whose resolution would contribute most to the field, prioritizing impact first and tractability second. Difficulty or a long research timeline is not a reason to deduct points.
- Each card has two levels: the **Problem** is the broader need in practice or theory, and the **First step (Question)** is the specific question to be answered now. Score `S` for the significance of the Problem and `I` for how much of the Problem an answer to the First step would resolve.
- Some questions were already resolved during preliminary exploration: the final paragraph `STATE OF THE QUESTION AFTER THE CHECKS` states `settled`. Follow the "What the exploration found" section of the rubric and evaluate the question together with its answer: do not penalize it for being solved quickly, and score impact based on the result obtained. Those results were verified only by models of the same family and have not been checked by a human: please inspect the proof or counterexample in the record, note any gap in `comment`, and mention whether the result was already known.
- If the final paragraph states `only the conjecture is settled`, only the proposer's conjecture was resolved while the question itself remains open: evaluate it as an open question.
- Each question includes the literature scout and preliminary exploration record—identical to what the model judges see. The record may contain errors; use your own judgement on how much to trust it.
- Question order is randomized and labels (A01, etc.) do not reflect rank; model scores are hidden.
- Fill in `{form}`, one row per question: enter dimension scores in their matching columns, approximate time spent in `minutes`, and rationale in `comment`. Do not alter other columns. Return the completed file saved as UTF-8 CSV (in Excel, choose "CSV UTF-8")."""

INSTRUCTIONS_PAIRS = """Below are {n} pairs of research questions, labeled A and B. For each pair, answer: **If a research group could invest in only one of these two questions, which would contribute more to its field?** (Prioritize impact first; when impact is comparable, prefer the one with a clearer way in.) If both are equally strong (or equally unworthy), answer `same`. Please write 1-2 sentences of rationale in the `comment` column, as these notes are our main basis for refining the scoring prompts.

- Judge solely from the question statements and attached records; no external search is required. Each question includes the exact literature scout and preliminary exploration record seen by the model judges.
- Each card has two levels: the **Problem** is the broader need, and the **First step (Question)** is the specific question to be answered. When comparing impact, weigh both the significance of the Problem (`S`) and how much of it the First step resolves (`I`).
- Questions whose final paragraph `STATE OF THE QUESTION AFTER THE CHECKS` says `settled` were already resolved during preliminary exploration: compare them together with their answers, without penalizing them for already being solved. Because verification was performed only by models of the same family, please inspect the proof or counterexample and note any flaws in `comment`. Questions marked `only the conjecture is settled` should be compared as open questions.
- Both pair order and A/B placement within each pair are randomized; model scores are hidden.
- Fill in `{form}`, one row per pair: enter `A`, `B`, or `same` in `choice`, approximate time spent in `minutes`, and rationale in `comment`. Do not alter other columns. Return the completed file saved as UTF-8 CSV (in Excel, choose "CSV UTF-8")."""

INSTRUCTIONS_RATINGS_LEGACY = """Please rate each question according to the rubric below: assign a score from 1 to 10 for every dimension ({dims}); decimals are allowed, and you may leave a cell blank if unsure. Please write 1-2 sentences of rationale in the `comment` column—especially where the rubric conflicts with your intuition, misses an important factor, or where you recognize a known problem. These comments are the primary basis for refining the scoring prompts and are often more valuable than the numbers alone.

- Judge solely from the question statement and attached record; no external literature search is required. The rubric introduction defines what this pipeline targets: problems whose resolution would contribute most to the field, prioritizing impact first and tractability second. Difficulty or a long research timeline is not a reason to deduct points.
- Some questions were already resolved during preliminary exploration: the record states `claimed outcome: PROVED` (or `REFUTED`) with `Independent check of the claimed outcome: CONFIRMED`. Follow the "already settled" section of the rubric and evaluate the question together with its answer: do not penalize it for being solved quickly, and score impact based on the result obtained. Because verification was performed only by models of the same family, please inspect the proof or counterexample and note in `comment` whether it holds and whether the result was already known.
- Each question includes the literature scout and preliminary exploration record—identical to what the model judges see. The record may contain errors; use your own judgement on how much to trust it.
- Question order is randomized and labels (A01, etc.) do not reflect rank; model scores are hidden.
- Fill in `{form}`, one row per question: enter dimension scores in their matching columns, approximate time spent in `minutes`, and rationale in `comment`. Do not alter other columns. Return the completed file saved as UTF-8 CSV (in Excel, choose "CSV UTF-8")."""

INSTRUCTIONS_PAIRS_LEGACY = """Below are {n} pairs of research questions, labeled A and B. For each pair, answer: **If a research group could invest in only one of these two questions, which would contribute more to its field?** (Prioritize impact first; when impact is comparable, prefer the one with a clearer way in.) If both are equally strong (or equally unworthy), answer `same`. Please write 1-2 sentences of rationale in the `comment` column, as these notes are our main basis for refining the scoring prompts.

- Judge solely from the question statements and attached records; no external search is required. Each question includes the exact literature scout and preliminary exploration record seen by the model judges.
- Questions already resolved during preliminary exploration (`PROVED` or `REFUTED` with check `CONFIRMED`) should be compared together with their answers, without penalizing them for already being solved. Verification was performed only by models of the same family and has not been human-checked.
- Both pair order and A/B placement within each pair are randomized; model scores are hidden.
- Fill in `{form}`, one row per pair: enter `A`, `B`, or `same` in `choice`, approximate time spent in `minutes`, and rationale in `comment`. Do not alter other columns. Return the completed file saved as UTF-8 CSV (in Excel, choose "CSV UTF-8")."""


def instructions(run_dir: Path, mode: str) -> str:
    from .loop import TWO_LEVEL_FROM, version_tuple
    old = version_tuple((read_json(Path(run_dir) / "run.json", {}) or {}).get("qloop_version") or "0.1") < TWO_LEVEL_FROM
    if mode == "ratings":
        return INSTRUCTIONS_RATINGS_LEGACY if old else INSTRUCTIONS_RATINGS
    return INSTRUCTIONS_PAIRS_LEGACY if old else INSTRUCTIONS_PAIRS


def demote(markdown: str, levels: int = 2) -> str:
    return re.sub(r"^(#{1,6})(?=\s)", lambda m: "#" * min(6, len(m.group(1)) + levels), markdown, flags=re.M)


def _question_block(store: Store, qid: str, label: str, with_record: bool) -> str:
    q = store.get(qid)
    out = [card_md(q, heading=f"### {label}")]
    if with_record:
        expl = store.exploration(qid)
        for e in (expl or {}).get("explorers") or []:
            if inner_fmt.has_inner(e):
                out.append("\n".join(inner_fmt.lines(e, store.dir.parent, blind=True)))
        out.append("Literature scout and preliminary exploration record (identical to what the judges see):\n\n```text\n"
                   + record_text(expl, parts=("scout", "exploration")) + "\n```")
    return "\n\n".join(out)


def _inner_dirs(store: Store, qids: List[str]) -> Dict[str, List[str]]:
    out: Dict[str, List[str]] = {}
    for qid in qids:
        for e in (store.exploration(qid) or {}).get("explorers") or []:
            if inner_fmt.has_inner(e) and inner_fmt.campaign_dir(e["inner"]):
                out.setdefault(qid, []).append(inner_fmt.campaign_dir(e["inner"]))
    return out


def export(run_dir: Path, version: str, qids: List[str], reviewers: List[str], *, mode: str = "ratings",
           n_pairs: Optional[int] = None, batch: Optional[str] = None, with_record: bool = True,
           seed: int = 42, prompts: Optional[PromptSet] = None) -> Path:
    run_dir = Path(run_dir)
    store = Store(run_dir)
    missing = [q for q in qids if store.get(q) is None]
    if missing:
        raise ValueError(f"Unknown question IDs: {', '.join(missing)}")
    if len(set(qids)) != len(qids):
        raise ValueError("Duplicate question IDs")
    batch = batch or "batch-" + now_iso().replace(":", "").replace("-", "")[:13]
    out = run_dir / "reviews" / batch
    if (out / KEY_FILE).exists():
        raise ValueError(f"Batch {batch} already exists; choose a different --batch name")
    prompts = prompts or run_prompts(run_dir)
    rubric = prompts.rubric()
    dims = list(rubric.dims)
    rng = random.Random(seed)
    order = list(qids)
    rng.shuffle(order)
    labels = {qid: f"A{i + 1:02d}" for i, qid in enumerate(order)}
    key: Dict[str, Any] = {"batch": batch, "created_at": now_iso(), "version": version, "mode": mode,
                           "dims": dims, "items": {lab: qid for qid, lab in labels.items()},
                           "reviewers": {}, "with_record": with_record,
                           "model_scores": {qid: (store.scores(qid, version) or {}).get("dims") for qid in qids},
                           "model_score": {qid: (store.scores(qid, version) or {}).get("score") for qid in qids}}
    dirs = _inner_dirs(store, qids) if with_record else {}
    if dirs:
        key["inner_dirs"] = dirs
    pairs: List[Tuple[str, str]] = []
    if mode == "pairs":
        allp = [(a, b) for i, a in enumerate(order) for b in order[i + 1:]]
        rng.shuffle(allp)
        pairs = allp[:n_pairs or len(qids)]
        key["pairs"] = {f"D{i + 1:02d}": [labels[a], labels[b]] for i, (a, b) in enumerate(pairs)}
    for name in reviewers:
        fname = _safe(name)
        r_rng = random.Random(f"{seed}:{batch}:{name}")
        form = f"form-{fname}.csv"
        lines = [f"# Question Review (Batch {batch}, Reviewer: {name})", ""]
        if mode == "ratings":
            mine = sorted(labels.values())
            r_rng.shuffle(mine)
            lines += [instructions(run_dir, mode).format(form=form, dims=", ".join(dims)), "",
                      "## Scoring Rubric (identical to what the judges see)", "",
                      demote(rubric.render()), "", f"## Questions ({len(mine)} total)", ""]
            inv = {lab: qid for qid, lab in labels.items()}
            for lab in mine:
                lines += [_question_block(store, inv[lab], lab, with_record), "", "---", ""]
            with open(out_path(out, form), "w", encoding="utf-8-sig", newline="") as fh:
                w = csv.writer(fh)
                w.writerow(["item", "reviewer"] + dims + ["minutes", "comment"])
                for lab in mine:
                    w.writerow([lab, name] + [""] * len(dims) + ["", ""])
            key["reviewers"][name] = {"form": form, "order": mine}
        else:
            ids = list(key["pairs"])
            r_rng.shuffle(ids)
            sides = {}
            for pid in ids:
                a, b = key["pairs"][pid]
                if r_rng.random() < 0.5:
                    a, b = b, a
                sides[pid] = [a, b]
            inv = {lab: qid for qid, lab in labels.items()}
            lines += [instructions(run_dir, mode).format(n=len(ids), form=form), "",
                      "## Scoring Rubric (for reference, identical to what the judges see)",
                      "", demote(rubric.render()), "", "## Question Pairs", ""]
            for pid in ids:
                a, b = sides[pid]
                lines += [f"## {pid}", "", _question_block(store, inv[a], f"{pid} · A", with_record), "",
                          _question_block(store, inv[b], f"{pid} · B", with_record), "", "---", ""]
            with open(out_path(out, form), "w", encoding="utf-8-sig", newline="") as fh:
                w = csv.writer(fh)
                w.writerow(["pair", "reviewer", "choice", "minutes", "comment"])
                for pid in ids:
                    w.writerow([pid, name, "", "", ""])
            key["reviewers"][name] = {"form": form, "order": ids, "sides": sides}
        write_text(out / f"packet-{fname}.md", "\n".join(lines) + "\n")
    write_json(out / KEY_FILE, key)
    write_text(out / "README.md", _batch_readme(out, run_dir.name, batch, mode, reviewers, len(qids), len(pairs)))
    return out


def out_path(folder: Path, name: str) -> Path:
    folder.mkdir(parents=True, exist_ok=True)
    return folder / name


def _batch_readme(folder: Path, run: str, batch: str, mode: str, reviewers: List[str], n: int, n_pairs: int) -> str:
    what = f"{n} questions, rated by dimension" if mode == "ratings" else f"{n_pairs} pairs drawn from {n} questions, pairwise comparison"
    return (f"# Review Batch {batch}\n\nContents: {what}; reviewers: {', '.join(reviewers)}.\n\n"
            "Send each reviewer only two files: `packet-<name>.md` (to read) and `form-<name>.csv` (to fill in). "
            f"`{KEY_FILE}` maps blind labels to question IDs and model scores — **do not share it with reviewers**.\n\n"
            "Once completed forms are returned, place them back into this folder (keeping their filenames) and run:\n\n"
            f"```bash\n./qloop.sh import-review --name {run} {folder}/form-*.csv\n./qloop.sh calibrate --name {run}\n```\n")


def _number(cell: str) -> Tuple[Optional[float], Optional[str]]:
    cell = (cell or "").strip()
    if not cell:
        return None, None
    try:
        v = float(cell)
    except ValueError:
        return None, f'"{cell}" is not a number'
    if not 1 <= v <= 10:
        return None, f"{cell} is outside 1 to 10"
    return v, None


def import_forms(run_dir: Path, paths: List[Path], batch: Optional[str] = None) -> Dict[str, Any]:
    run_dir = Path(run_dir)
    summary: Dict[str, Any] = {"files": 0, "rows": 0, "problems": []}
    for path in paths:
        path = Path(path)
        bdir = run_dir / "reviews" / batch if batch else path.parent
        key = read_json(bdir / KEY_FILE)
        if key is None:
            summary["problems"].append(
                f"{path}: cannot find batch {KEY_FILE} (place the form back in its export batch directory, or pass --batch)")
            continue
        rows, why = None, ""
        for enc in ("utf-8-sig", "gb18030", "cp1252"):
            try:
                with open(path, encoding=enc, newline="") as fh:
                    rows = list(csv.DictReader(fh))
                break
            except UnicodeDecodeError as exc:
                why = str(exc)
            except (OSError, csv.Error) as exc:
                why = str(exc)
                break
        if rows is None:
            summary["problems"].append(f"{path}: cannot read file ({why}); please save as UTF-8 CSV")
            continue
        m = re.match(r"form-(.+)\.csv$", path.name)
        by_form = {v["form"]: k for k, v in key["reviewers"].items()}
        default_reviewer = by_form.get(path.name) or (m.group(1) if m else path.stem)
        out_rows, problems = [], []
        for i, row in enumerate(rows, 2):
            row = {(k or "").strip().lower(): (v or "") for k, v in row.items()}
            reviewer = row.get("reviewer", "").strip() or default_reviewer
            if key["mode"] == "ratings":
                lab = row.get("item", "").strip().upper()
                qid = key["items"].get(lab)
                if not qid:
                    if lab:
                        problems.append(f"row {i}: unrecognized item label {lab}")
                    continue
                scores = {}
                for d in key["dims"]:
                    v, err = _number(row.get(d.lower(), ""))
                    if err:
                        problems.append(f"row {i} ({lab}) {d}: {err}")
                    if v is not None:
                        scores[d] = v
                minutes, _ = _number_free(row.get("minutes", ""))
                if not scores and not row.get("comment", "").strip():
                    continue
                out_rows.append({"item": lab, "qid": qid, "reviewer": reviewer, "scores": scores,
                                 "minutes": minutes, "comment": row.get("comment", "").strip()})
            else:
                pid = row.get("pair", "").strip().upper()
                sides = (key["reviewers"].get(reviewer) or key["reviewers"].get(default_reviewer) or {}).get("sides", {})
                if pid not in sides:
                    if pid:
                        problems.append(f"row {i}: unrecognized pair ID {pid}")
                    continue
                choice = row.get("choice", "").strip()
                if not choice:
                    continue
                a, b = (key["items"][x] for x in sides[pid])
                c = choice.lower()
                if c in ("a", "b"):
                    winner = a if c == "a" else b
                elif c in SAME:
                    winner = None
                else:
                    problems.append(f'row {i} ({pid}): choice must be A, B, or same; got "{choice}"')
                    continue
                minutes, _ = _number_free(row.get("minutes", ""))
                out_rows.append({"pair": pid, "a": a, "b": b, "winner": winner, "reviewer": reviewer,
                                 "minutes": minutes, "comment": row.get("comment", "").strip()})
        reviewer = out_rows[0]["reviewer"] if out_rows else default_reviewer
        write_json(bdir / "responses" / f"{_safe(reviewer)}.json",
                   {"batch": key["batch"], "reviewer": reviewer, "mode": key["mode"], "file": str(path),
                    "imported_at": now_iso(), "rows": out_rows, "problems": problems})
        summary["files"] += 1
        summary["rows"] += len(out_rows)
        summary["problems"] += [f"{path.name}: {p}" for p in problems]
    return summary


def _number_free(cell: str) -> Tuple[Optional[float], Optional[str]]:
    cell = (cell or "").strip()
    if not cell:
        return None, None
    try:
        return float(cell), None
    except ValueError:
        return None, "not a number"


def load_reviews(run_dir: Path) -> Dict[str, List[Dict[str, Any]]]:
    out: Dict[str, List[Dict[str, Any]]] = {"ratings": [], "pairs": []}
    base = Path(run_dir) / "reviews"
    if not base.is_dir():
        return out
    for p in sorted(base.glob("*/responses/*.json")):
        data = read_json(p, {})
        for row in data.get("rows", []):
            out["ratings" if data.get("mode") == "ratings" else "pairs"].append(dict(row, batch=data.get("batch")))
    return out


def reviewed_qids(run_dir: Path) -> List[str]:
    r = load_reviews(run_dir)
    found = {x["qid"] for x in r["ratings"]} | {x["a"] for x in r["pairs"]} | {x["b"] for x in r["pairs"]}
    return sorted(found)
