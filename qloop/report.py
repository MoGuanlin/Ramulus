"""Outputs of a run: the leaderboard, the verified findings, the candidates and the status."""
from __future__ import annotations

import fcntl
import os
import re
from pathlib import Path
from typing import Any, Dict, List, Optional

from .config import KIND_LABELS as TASK_KIND_LABELS, ROLE_LABELS, ROLES, TASK_KINDS, cap_text, stop_rule_text, stuck_minutes
from .explore import CLAIMS, LEGACY_CLAIMS, LEGACY_SOLVED, SOLVED, record_text, status_label
from .judge import deliverable_mark, deliverable_text, finished, veto_text, vetoed
from . import inner_fmt
from .questions import Store, card_md
from .templates import Rubric
from .util import fmt_score, read_json, write_json, write_text

CLAIM_LABELS = {"SETTLED": "settled", "CONJECTURE_ONLY": "conjecture only", "KNOWN": "known in literature",
                "PROVED": "proved", "REFUTED": "refuted"}
CHECK_LABELS = {"CONFIRMED": "confirmed", "CONJECTURE_ONLY": "conjecture only", "REJECTED": "rejected", "GAP": "gap found"}
AUDIT_SKIP_LABELS = {"empirical": "skipped (empirical question)", "off": "skipped (disabled)", "failed": "incomplete"}
TAGGED = SOLVED + ("disputed", "guess_settled") + tuple(LEGACY_SOLVED)


def loop_label(k: Optional[int]) -> str:
    return f"L{int(k)}" if k is not None else "–"


def loop_modes(run_dir: Path) -> Dict[int, str]:
    return {k: rec["mode"] for k, rec in loop_records(run_dir).items() if rec.get("mode")}


def loop_tag(k: Optional[int], modes: Dict[int, str]) -> str:
    return loop_label(k) + (" (free)" if k is not None and modes.get(int(k)) == "free" else "")


def text_width(text: str) -> int:
    import unicodedata
    return sum(2 if unicodedata.east_asian_width(c) in ("W", "F") else 1 for c in str(text))


def padded(labels: List[str]) -> List[str]:
    w = max([text_width(x) for x in labels] + [0])
    return [x + " " * (w - text_width(x) + 1) for x in labels]


COMPARISON_NOTE = "Sample sizes are small; treat this comparison as a signal rather than a conclusion."
MODE_LABELS = (("guided", "Guided loops"), ("free", "Free loops"))
FIT_DIM = "F"
FIT_ONLY_TITLE = "Questions passing impact gates but failing only on fit"
FIT_ONLY_NOTE = ("These questions are not deliverable. They passed all impact gates and failed only on topic fit "
                 "(without failing reality checks). They indicate potentially worthwhile questions near the "
                 "boundary of the topic; whether to adjust the topic scope is up to you.")
FIT_ONLY_NONE = "None"


def _median(xs: List[float]) -> Optional[float]:
    xs = sorted(xs)
    n = len(xs)
    if not n:
        return None
    return xs[n // 2] if n % 2 else (xs[n // 2 - 1] + xs[n // 2]) / 2


def mode_comparison(run_dir: Path, version: str, rows: Optional[List[Dict[str, Any]]] = None,
                    modes: Optional[Dict[int, str]] = None) -> str:
    rows = leaderboard(run_dir, version) if rows is None else rows
    modes = loop_modes(run_dir) if modes is None else modes
    parts = []
    for mode, name in MODE_LABELS:
        mine = [r for r in rows if r.get("loop") is not None and modes.get(int(r["loop"])) == mode]
        if not mine:
            continue
        n_loops = sum(1 for m in modes.values() if m == mode)
        med = _median([float(r["score"]) for r in mine if r.get("score") is not None])
        parts.append(f"{name}: {n_loops} loop(s), {len(mine)} question(s), "
                     f"{sum(1 for r in mine if r.get('finished'))} deliverable, median selection score "
                     + (fmt_score(med) if med is not None else "n/a (not yet scored)"))
    if not parts:
        return ""
    return "Guided vs. free loops (counting the leaderboard version per loop): " + "; ".join(parts) + ". " + COMPARISON_NOTE


def fails_reality(scores: Optional[Dict[str, Any]]) -> bool:
    for j in (scores or {}).get("judgements") or []:
        v = (j.get("facts") or {}).get("reality_check")
        if isinstance(v, str) and re.sub(r"^[\s\"'`\u201c\u201d\u2018\u2019]+", "", v).lower().startswith("fails"):
            return True
    return False


def fit_only(run_dir: Path, version: str, modes: Optional[Dict[int, str]] = None) -> List[Dict[str, Any]]:
    store = Store(run_dir)
    modes = loop_modes(run_dir) if modes is None else modes
    out = []
    for q in store.all():
        if q.get("duplicate_of"):
            continue
        sc = store.scores(q["qid"], version)
        if not sc or sc.get("score") is None or vetoed(sc):
            continue
        gates = [str(g) for g in sc.get("gates_failed") or []]
        if not gates or any((g.split() or [""])[0] != FIT_DIM for g in gates):
            continue
        if fails_reality(sc):
            continue
        dims = sc.get("dims") or {}
        out.append({"qid": q["qid"], "loop": q.get("loop"), "free": modes.get(int(q["loop"])) == "free"
                    if q.get("loop") is not None else False, "score": sc["score"], "S": dims.get("S"),
                    "I": dims.get("I"), "F": dims.get("F"), "title": q.get("title") or "", "gates_failed": gates})
    out.sort(key=lambda r: (-float(r["score"]), r["qid"]))
    return out


def fit_only_md(rows: List[Dict[str, Any]], modes: Dict[int, str]) -> List[str]:
    out = [f"## {FIT_ONLY_TITLE}", ""]
    if not rows:
        return out + [FIT_ONLY_NONE + "."]
    out += [FIT_ONLY_NOTE, "", "| QID | Loop | Score | S | I | F | Title |", "|---|---|---|---|---|---|---|"]
    for r in rows:
        out.append(f"| {r['qid']} | {loop_tag(r.get('loop'), modes)} | {fmt_score(r['score'])} | {fmt_score(r.get('S'))} | "
                   f"{fmt_score(r.get('I'))} | {fmt_score(r.get('F'))} | {r['title'].replace('|', '/')} |")
    return out


def leaderboard(run_dir: Path, version: str) -> List[Dict[str, Any]]:
    store = Store(run_dir)
    lines: Dict[str, List[Dict[str, Any]]] = {}
    for q in store.all():
        if q.get("duplicate_of"):
            continue
        lines.setdefault(q.get("lineage") or q["qid"], []).append(q)
    rows = []
    for line, qs in lines.items():
        versions = []
        for q in qs:
            s = store.scores(q["qid"], version)
            expl = store.exploration(q["qid"])
            st = (s or {}).get("status") or ((expl or {}).get("status"))
            versions.append({"qid": q["qid"], "round": q.get("round"), "loop": q.get("loop"),
                             "title": q["title"], "type": q.get("type", ""),
                             "score": (s or {}).get("score"), "dims": (s or {}).get("dims") or {},
                             "status": st, "status_label": status_label(st, expl),
                             "finished": finished(s, expl), "deliverable": deliverable_text(s, expl),
                             "vetoes": vetoed(s), "parent": q.get("parent"), "move": q.get("move", ""),
                             "change_note": q.get("change_note", ""), "gates_failed": (s or {}).get("gates_failed")})
        scored = [v for v in versions if v["score"] is not None]
        pool = [v for v in scored if v["finished"]] or scored
        best = sorted(pool, key=lambda v: (-v["score"], v["qid"]))[0] if pool else versions[0]
        rows.append(dict(best, lineage=line, best=best["qid"], versions=sorted(versions, key=lambda v: v["qid"])))
    rows.sort(key=lambda r: (r["score"] is None, -(r["score"] or 0), r["best"]))
    return rows


def run_rubric(run_dir: Path, version: Optional[str] = None) -> Optional[Rubric]:
    run_dir = Path(run_dir)
    for d in ([run_dir / "scoring_versions" / version] if version else []) + [run_dir / "prompts"]:
        try:
            if (d / "rubric.md").is_file():
                return Rubric.parse((d / "rubric.md").read_text(encoding="utf-8"))
        except Exception:  # noqa: BLE001
            continue
    return None


def why_not(row: Dict[str, Any]) -> str:
    parts = []
    if row.get("gates_failed"):
        parts.append(", ".join(row["gates_failed"]))
    if row.get("vetoes"):
        parts.append("referee vetoed (fatal flaw)")
    if not parts:
        d = row.get("deliverable") or ""
        m = re.match(r"^No\s*\((.+)\)$", d)
        if m and "fatal" not in m.group(1).lower() and "veto" not in m.group(1).lower():
            parts.append(m.group(1))
        elif row.get("score") is None:
            parts.append("not yet scored")
        elif row.get("status") not in (None, "open", "posed_open", "settled", "guess_settled", "disputed",
                                       "proved", "refuted"):
            parts.append(f'status is "{row.get("status_label") or row.get("status")}", not deliverable')
    return "; ".join(parts) or "–"


def pass_sentence(run_dir: Path, version: str, rows: Optional[List[Dict[str, Any]]] = None) -> str:
    rows = leaderboard(run_dir, version) if rows is None else rows
    versions = [v for r in rows for v in r["versions"]]
    n_ok = sum(1 for v in versions if v["finished"])
    if n_ok:
        return f"{n_ok} of {len(versions)} question(s) are deliverable."
    rubric = run_rubric(run_dir, version)
    gates = (rubric.gates_text if rubric is not None else "") or "(no gates)"
    scored = [v for v in versions if v["score"] is not None]
    head = f"No questions passed in this run. Requirements: gates {gates} and no referee fatal-flaw veto."
    if not scored:
        return head + " No questions have been scored yet."
    top = sorted(scored, key=lambda v: (-v["score"], v["qid"]))[0]
    return head + f" Highest-scoring question is {top['qid']} ({fmt_score(top['score'])}), which failed: {why_not(top)}."


def _evidence_file(run_dir: Path, task_id: Optional[str]) -> Optional[str]:
    if not task_id:
        return None
    d = Path(run_dir) / "tasks" / task_id
    res = read_json(d / "result.json", {}) or {}
    if res.get("salvaged"):
        p = d / "home" / "REPORT.json"
    else:
        p = d / f"last-{int(res.get('attempt') or 1):02d}.md"
    return str(p.relative_to(run_dir)) if p.exists() else str(d.relative_to(run_dir))


def impact_dim(dims: List[str]) -> str:
    return "V" if "I" not in dims and "V" in dims else "I"


def _check_passed(e: Dict[str, Any], check_claims: bool) -> bool:
    c = e.get("check")
    return c in ("CONFIRMED", "CONJECTURE_ONLY") or (not check_claims and c is None)


def findings(run_dir: Path, version: Optional[str] = None) -> List[Dict[str, Any]]:
    run_dir = Path(run_dir)
    store = Store(run_dir)
    meta = read_json(run_dir / "run.json", {}) or {}
    version = version or meta.get("scoring_version")
    check_claims = ((read_json(run_dir / "config.json", {}) or {}).get("loop") or {}).get("check_claims", True)
    out = []
    for q in store.all():
        expl = store.exploration(q["qid"]) or {}
        s = store.scores(q["qid"], version) if version else None
        for e in expl.get("explorers") or []:
            if e.get("outcome") not in CLAIMS + LEGACY_CLAIMS or not _check_passed(e, check_claims):
                continue
            if e["outcome"] in LEGACY_CLAIMS and e.get("check") != "CONFIRMED" and check_claims:
                continue
            conclusion = CLAIM_LABELS["CONJECTURE_ONLY"] if e.get("check") == "CONJECTURE_ONLY" else CLAIM_LABELS[e["outcome"]]
            audit = e.get("audit")
            second = (f"{audit} ({CHECK_LABELS.get(audit, audit)})" if audit else
                      AUDIT_SKIP_LABELS.get(e.get("audit_skip") or "", "–"))
            if e["outcome"] != "SETTLED" or e.get("check") != "CONFIRMED":
                second = "–"
            first = e.get("check")
            out.append({"qid": q["qid"], "title": q["title"], "outcome": e["outcome"], "conclusion": conclusion,
                        "checked": first in ("CONFIRMED", "CONJECTURE_ONLY"), "explorer": e.get("name"),
                        "salvaged": bool(e.get("salvaged")), "summary": e.get("summary", ""),
                        "answer": e.get("answer", ""), "conjecture": e.get("conjecture") or "",
                        "experiment": (e.get("experiment") or "") if q.get("type") == "E" else "",
                        "first_check": f"{first} ({CHECK_LABELS.get(first, first)})" if first else "not checked",
                        "second_check": second, "audit": audit, "status": expl.get("status"),
                        "score": (s or {}).get("score"), "dims": dict((s or {}).get("dims") or {}),
                        "deliverable": deliverable_text(s, expl) if s else "–",
                        "evidence": [f for f in (_evidence_file(run_dir, e.get("task")),
                                                 _evidence_file(run_dir, e.get("check_task")),
                                                 _evidence_file(run_dir, e.get("audit_task"))) if f]})
            if inner_fmt.has_inner(e):
                ev = (e["inner"] or {}).get("evidence_dir")
                if ev:
                    out[-1]["evidence"].append(ev)
                out[-1]["inner"] = inner_fmt.short(e)
    code = impact_dim([d for f in out for d in f["dims"]])
    for f in out:
        dims = f.pop("dims")
        f["impact_dim"], f["impact"], f["S"] = code, dims.get(code), dims.get("S")
    out.sort(key=lambda f: (f["score"] is None, -(f["score"] or 0), f["qid"]))
    return out


def findings_md(run_dir: Path, rows: List[Dict[str, Any]]) -> str:
    meta = read_json(Path(run_dir) / "run.json", {}) or {}
    code = rows[0].get("impact_dim", "I") if rows else "I"
    lines = [f"# Verified Findings: Run {meta.get('name', Path(run_dir).name)}", "",
             'Claims from preliminary exploration ("settled", "conjecture only", or "known in literature") '
             "that were not rejected by the first check (if the first check finds only the conjecture settled, "
             'the conclusion is recorded as "conjecture only"). '
             'Theory questions claimed "settled" undergo a second independent check: questions confirmed by both '
             'checks are marked "settled", while those where the second check finds a gap are marked "disputed". '
             '**Results marked "settled" were verified only by models of the same family and have not been '
             "human-checked: experts should inspect the proof or counterexample directly.** "
             "Evidence paths are relative to the run directory: explorer report, first check response, and second check response. "
             f'Score, S, {code}, and Deliverable reflect the run\'s scoring version. '
             'Settled questions meeting all gates are delivered together with their answers; "known in literature" questions are not deliverable.', ""]
    if not rows:
        lines.append("None yet.")
    else:
        lines += [f"| QID | Title | Conclusion | Score | S | {code} | Deliverable | Conjecture | Experiment | First check | Second check | Evidence |",
                  "|" + "---|" * 12]
        for f in rows:
            first = f.get("first_check") or ("confirmed" if f["checked"] else "not checked (disabled in config)")
            if f.get("salvaged"):
                first += "; salvaged report after interruption"
            lines.append(f"| {f['qid']} | {f['title'].replace('|', '/')} | {f['conclusion']} | {fmt_score(f.get('score'))} | "
                         f"{fmt_score(f.get('S'))} | {fmt_score(f.get('impact'))} | {f.get('deliverable') or '–'} | "
                         f"{f.get('conjecture') or '–'} | {f.get('experiment') or '–'} | {first} | "
                         f"{f.get('second_check') or '–'} | " + "<br>".join(f"`{x}`" for x in f["evidence"]) + " |")
        inner_rows = [f for f in rows if f.get("inner")]
        if inner_rows:
            lines += ["", "The findings below came from inner-layer probes: the question was handed to a multi-agent "
                          "Ramulus engine campaign, and a separate read-only reporting agent summarized the campaign; "
                          "the final evidence entry is the assembled evidence directory for verification.", ""]
            lines += [f"- {f['qid']}: {f['inner']}" for f in inner_rows]
    return "\n".join(lines) + "\n"


EXPLORE_TITLE = {"explorer": "single explorer", "ramulus": "inner-layer probe", "both": "single explorer + inner-layer probe"}
EXPLORE_SENTENCE = {
    "ramulus": " Exploration mode: inner-layer probe (questions whose types are not in inner.skip_types run as multi-agent "
               "Ramulus engine campaigns summarized by a separate read-only reporter; other types use a single explorer).",
    "both": " Exploration mode: both single explorer and inner-layer probe run side by side "
            "(types in inner.skip_types use a single explorer only)."}


def explore_mode_of(run_dir: Path) -> str:
    from .loop import explore_mode
    mode = explore_mode(Path(run_dir))
    return mode if mode in EXPLORE_TITLE else "explorer"


def _dims_order(dims: List[str]) -> List[str]:
    if "S" in dims and "I" in dims:
        dims = [d for d in dims if d != "S"]
        dims.insert(dims.index("I"), "S")
    return dims


def write_leaderboard(run_dir: Path, version: str) -> List[Dict[str, Any]]:
    rows = leaderboard(run_dir, version)
    found = findings(run_dir, version)
    meta = read_json(Path(run_dir) / "run.json", {})
    dims: List[str] = []
    for r in rows:
        for d in r["dims"]:
            if d not in dims:
                dims.append(d)
    dims = _dims_order(dims)
    looped = any(r.get("loop") is not None for r in rows)
    modes = loop_modes(run_dir)
    comparison = mode_comparison(run_dir, version, rows, modes)
    second = fit_only(run_dir, version, modes)
    unit = "question loop (one proposer question and its revisions)" if looped else "question lineage (one proposer question and its revisions)"
    mode = explore_mode_of(run_dir)
    how = f"; exploration: {EXPLORE_TITLE[mode]}" if mode != "explorer" else ""
    lines = [f"# Leaderboard: Run {meta.get('name', Path(run_dir).name)} (scoring version {version}{how})", "",
             pass_sentence(run_dir, version, rows), ""] + ([comparison, ""] if comparison else []) + [
             f"Each {unit} shows one version: the highest-scoring deliverable version, or the highest-scoring "
             "version overall when none is deliverable. "
             '"Deliverable" means the question meets all rubric gates, has no referee fatal-flaw veto, is neither '
             "already answered in the literature nor ill-posed, and has a complete record (literature scout plus "
             "exploration, unless exploration was skipped by config). "
             "Questions answered during exploration and confirmed by independent check(s) are also deliverable "
             "together with their answers (see Verified Findings below; checks were run by models of the same "
             "family without human verification). Disputed answers (second check found a gap) should be treated "
             "as unproven; conjecture-only outcomes leave the main question open."
             + (' "Rev" is the revision round within the loop (0 = initial proposal).' if looped else "")
             + (' Loops marked "(free)" ran without the topic domain map and chose their own direction.'
                if "free" in modes.values() else "")
             + (EXPLORE_SENTENCE[mode] if mode != "explorer" else ""), "",
             "| Rank | " + ("Loop | " if looped else "") + "QID | Score | " + " | ".join(dims) + " | Status | Deliverable | "
             + ("Rev" if looped else "Round") + " | Versions | Title |",
             "|" + "---|" * (8 + len(dims) + (1 if looped else 0))]
    for i, r in enumerate(rows, 1):
        lines.append(f"| {i} | " + (f"{loop_tag(r.get('loop'), modes)} | " if looped else "") + f"{r['best']} | {fmt_score(r['score'])} | "
                     + " | ".join(fmt_score(r["dims"].get(d)) for d in dims)
                     + f" | {r.get('status_label') or status_label(r['status'])} | {r['deliverable']} | "
                       f"{r['round']} | {len(r['versions'])} | {r['title'].replace('|', '/')} |")
    if modes:
        lines += [""] + fit_only_md(second, modes)
    lines += ["", "## Versions by Loop" if looped else "## Versions by Lineage", ""]
    for r in rows:
        if len(r["versions"]) < 2:
            continue
        lines.append(f"### Loop {loop_tag(r.get('loop'), modes)} (lineage {r['lineage']})" if looped else f"### Lineage {r['lineage']}")
        for v in r["versions"]:
            src = f", revised from {v['parent']}" if v["parent"] else ""
            note = f" — changes: {v['change_note']}" if v.get("change_note") else ""
            when = f"rev {v['round']}" if looped else f"round {v['round']}"
            solved = f", {v.get('status_label') or status_label(v['status'])}" if v.get("status") in TAGGED else ""
            ok = ", deliverable" if v.get("finished") else ""
            lines.append(f"- {v['qid']} ({when}{src}) score {fmt_score(v['score'])}{solved}{ok}: {v['title']}{note}")
        lines.append("")
    fm = findings_md(run_dir, found)
    lines += ["", "## Verified Findings (same as findings.md)", ""] + fm.split("\n", 2)[2].rstrip("\n").split("\n")
    recs = loop_records(run_dir)
    if any(rec.get("candidates") for rec in recs.values()):
        lines += ["", "All proposer candidates, screening rankings/feedback, and unchosen candidates: see `candidates.md` (CLI: `./qloop.sh show L01`)."]
    if (Path(run_dir) / "map_notes.md").is_file():
        lines += ["", "Proposer notes on the topic domain map (unverified; never applied automatically): see `map_notes.md`."]
    write_text(Path(run_dir) / "leaderboard.md", "\n".join(lines) + "\n")
    write_json(Path(run_dir) / "leaderboard.json", {"version": version, "rows": rows, "findings": found,
                                                    "summary": pass_sentence(run_dir, version, rows),
                                                    "comparison": comparison or None,
                                                    "fit_only": second if modes else None})
    write_text(Path(run_dir) / "findings.md", fm)
    write_json(Path(run_dir) / "findings.json", {"findings": found})
    if any(rec.get("candidates") for rec in recs.values()):
        write_text(Path(run_dir) / "candidates.md", candidates_md(run_dir, recs))
    return rows


CANDIDATES_INTRO = ("Candidates are initial drafts submitted by the proposer after surveying the area; they have not "
                    "undergone literature scouting or exploration, and their facts and citations are unverified. "
                    "Screening scores are advisory for the proposer and do not enter final question scoring.")


def loop_candidates(run_dir: Path, rec: Dict[str, Any]) -> List[str]:
    cands = (rec.get("candidates") or {}).get("items") or []
    screen = rec.get("screen") or {}
    dev = rec.get("developed") or {}
    lid = loop_label(rec.get("loop"))
    if rec.get("mode") == "free":
        out = [f"## Loop {lid} (free)", "", "Free loop: the proposer was not given the domain map, focus area, or angle, and chose the question type freely.", ""]
    else:
        num = f" (#{rec['direction']})" if rec.get("direction") else ""
        out = [f"## Loop {lid} ({LOOP_KIND_LABELS.get(rec.get('kind'), rec.get('kind') or '–')})", "",
               f"Focus{num}: {rec.get('focus') or '–'}", "", f"Angle: {rec.get('angle') or '(none assigned)'}", ""]
    if not cands:
        out += ["No candidates recorded for this loop (imported question, or candidate generation has not finished yet).", ""]
        return out
    note = (rec.get("candidates") or {}).get("note")
    if note:
        out += [note + ".", ""]
    ranking = (screen.get("ranking") or []) if screen.get("done") else []
    by_n = {c["n"]: c for c in cands}
    if ranking:
        order = [x["candidate"] for x in ranking if x["candidate"] in by_n]
        order += [c["n"] for c in cands if c["n"] not in order]
        out += ["Ordered by screening rank (best first).", ""]
    else:
        order = [c["n"] for c in cands]
        if rec.get("screen") is None:
            out += ["Screening has not run yet; listed in proposer submission order.", ""]
        else:
            out += [f"No screening ({screen.get('note') or 'no record'}); listed in proposer submission order.", ""]
    views = {x["candidate"]: (i, x) for i, x in enumerate(ranking, 1)}
    for n in order:
        c = by_n[n]
        mark = []
        if dev.get("candidate") == n:
            mark.append(f"developed into {dev.get('qid')}" if dev.get("qid") else "selected for development")
        if screen.get("done") and screen.get("pick") == n:
            mark.append("screen pick")
        out.append(f"### Candidate {n}: {c.get('title') or '(untitled)'}" + (f" ({', '.join(mark)})" if mark else ""))
        out.append("")
        out += [f"- Problem: {c.get('problem') or '–'}", f"- First step: {c.get('question') or '–'}",
                f"- Type: {c.get('type') or '–'}", f"- Proposer conjecture: {c.get('conjecture') or '–'}",
                f"- Estimated share of problem resolved (share): {c.get('share') or '–'}",
                f"- Real-world scale (scale): {c.get('scale') or '–'}",
                f"- Strongest self-objection (objection): {c.get('objection') or '–'}"]
        if n in views:
            i, x = views[n]
            out.append(f"- Screen: rank #{i}, S {fmt_score(x.get('S'))}, I {fmt_score(x.get('I'))}, F {fmt_score(x.get('F'))}")
            out.append(f"  - Objection: {x.get('objection') or '–'}")
            out.append(f"  - To strengthen: {x.get('to_strengthen') or '–'}")
        elif ranking:
            out.append("- Screen: not ranked")
        out.append("")
    if screen.get("done"):
        out += [f"Screen pick: candidate {screen.get('pick')}. Advice: {screen.get('advice') or '–'}", ""]
    if dev.get("qid"):
        n = dev.get("candidate")
        out += [(f"Developed candidate {n} into {dev['qid']}." if n else
                 f"Proposer wrote a new question instead of using a listed candidate: {dev['qid']}."), ""]
    elif dev:
        out += ["All sharpened proposals duplicated existing pool questions; no question was kept for this loop.", ""]
    else:
        out += ["Not sharpened into a full question yet.", ""]
    own = [d for d in rec.get("discarded") or [] if d.get("source") == "proposer"]
    if own:
        out += ["Candidates discarded by the proposer:", ""]
        out += [f"- {d.get('title')}: {d.get('reason') or '(no reason given)'}" for d in own]
        out.append("")
    return out


def candidates_md(run_dir: Path, recs: Optional[Dict[int, Dict[str, Any]]] = None) -> str:
    meta = read_json(Path(run_dir) / "run.json", {}) or {}
    recs = loop_records(run_dir) if recs is None else recs
    lines = [f"# Candidate Overview: Run {meta.get('name', Path(run_dir).name)}", "", CANDIDATES_INTRO, ""]
    for k in sorted(recs):
        lines += loop_candidates(run_dir, recs[k])
    return "\n".join(lines).rstrip("\n") + "\n"


def map_notes_lines(rec: Dict[str, Any]) -> List[str]:
    if "map_notes" not in rec or rec.get("mode") == "imported":
        return []
    notes = rec.get("map_notes") or []
    head = ("Proposer notes on the domain map (free-loop proposer did not see the map; 'missing' entries are items "
            "it suggests the map should cover; unverified):"
            if rec.get("mode") == "free" else "Proposer notes on the domain map (unverified; never applied automatically):")
    if not notes:
        return [head + (" None submitted." if (rec.get("candidates") or {}).get("items") else " Not available yet (candidate generation incomplete)."), ""]
    out = [head, ""]
    for n in notes:
        out.append(f"- [{n.get('kind')}] {n.get('about')}")
        out.append(f"  Evidence: {n.get('evidence') or 'none given'}")
    return out + [""]


def show_loop(run_dir: Path, k: int) -> str:
    rec = loop_records(run_dir).get(int(k))
    if rec is None:
        return f"No loop {loop_label(k)}"
    return "\n".join([CANDIDATES_INTRO, ""] + loop_candidates(run_dir, rec) + map_notes_lines(rec)).rstrip("\n") + "\n"


OUTCOME_LABELS = {"SETTLED": "settled", "CONJECTURE_ONLY": "conjecture only", "KNOWN": "known in literature",
                  "PARTIAL": "partial progress", "NO_PROGRESS": "no progress", "PROVED": "proved", "REFUTED": "refuted"}


def checks_lines(expl: Dict[str, Any]) -> List[str]:
    out = []
    for e in expl.get("explorers") or []:
        oc = e.get("outcome")
        who = f"{inner_fmt.what(e)} ({e.get('name')})" if inner_fmt.has_inner(e) else f"Explorer {e.get('name')}"
        line = f"- {who}: outcome " + (f"{oc} ({OUTCOME_LABELS.get(oc, oc)})" if oc else "no report")
        if oc in CLAIMS + LEGACY_CLAIMS:
            c = e.get("check")
            line += "; first check: " + (f"{c} ({CHECK_LABELS.get(c, c)})" if c else
                                         "skipped (disabled in config)" if expl.get("checks_on") is False or not e.get("check_task")
                                         else "incomplete")
            if c and e.get("check_reason"):
                line += f", reason: {_short(e['check_reason'], 300)}"
            if oc == "SETTLED" and c == "CONFIRMED":
                a = e.get("audit")
                line += "; second check: " + (f"{a} ({CHECK_LABELS.get(a, a)})" if a else
                                              AUDIT_SKIP_LABELS.get(e.get("audit_skip") or "", "not run"))
                if a and e.get("audit_reason"):
                    line += f", reason: {_short(e['audit_reason'], 300)}"
        out.append(line)
    return out


def candidate_lines(q: Dict[str, Any]) -> List[str]:
    if q.get("origin") != "proposer" or "from_candidate" not in q:
        return []
    fc = q.get("from_candidate") or 0
    if not fc:
        return ["Proposer wrote a new question instead of developing one of the listed candidates."]
    sv = q.get("screen_view")
    if not sv:
        return [f"Developed from proposer candidate #{fc} (unranked or no screen)."]
    return [f"Developed from proposer candidate #{fc}; screen ranked #{sv.get('rank')}, S {fmt_score(sv.get('S'))}, "
            f"I {fmt_score(sv.get('I'))}, F {fmt_score(sv.get('F'))}" + (" (screen pick)" if sv.get("picked") else "") + ".",
            f"Screen objection: {sv.get('objection') or '–'}", f"Screen strengthening advice: {sv.get('to_strengthen') or '–'}"]


def show_notes(run_dir: Path, qid: str) -> str:
    store = Store(run_dir)
    if store.get(qid) is None:
        return f"No question {qid}"
    text = store.notes(qid)
    if not text:
        return f"No proposer notes for {qid} (imported question, control, legacy run, or proposer did not write GAPS.md).\n"
    return f"# Proposer Survey Notes for {qid} (GAPS.md, unverified)\n\n{text}\n"


def show(run_dir: Path, qid: str, version: str) -> str:
    store = Store(run_dir)
    q = store.get(qid)
    if q is None:
        return f"No question {qid}"
    where = (f"loop {loop_tag(q['loop'], loop_modes(run_dir))}, " + (f"revision {q.get('round')}" if q.get("round") else
                                                   ("imported question" if q.get("origin") == "imported" else "initial proposal"))
             if q.get("loop") is not None else f"round {q.get('round')}")
    out = [f"# {qid} ({where}, origin {q.get('origin')}"
           + (f", revised from {q['parent']}" if q.get("parent") else "") + f", lineage {q.get('lineage')})", "",
           card_md(q), ""]
    cl = candidate_lines(q)
    if cl:
        out += cl + [""]
    if q.get("why"):
        out.append(f"Motivation (hidden from judges): {q['why']}")
    if q.get("move"):
        out.append(f"Proposal move (hidden from judges): {q['move']}")
    if q.get("change_note"):
        out.append(f"Revision note: {q['change_note']}")
    notes = store.notes(qid)
    if notes:
        nb = len(notes.encode("utf-8"))
        out.append(f"Proposer survey notes: ~{size_text(nb) if nb >= 1024 else f'{nb} B'}; view with `./qloop.sh show {qid} --notes` "
                   "(visible to scout, explorers, and reviser; hidden from judges)")
    if q.get("duplicate_of"):
        out.append(f"**Duplicate of {q['duplicate_of']} (similarity {q.get('similarity')}); skipped exploration and scoring.**")
    expl = store.exploration(qid)
    if expl:
        out += ["", f"## Preliminary Exploration (status: {status_label(expl.get('status'), expl)})", ""]
        out += checks_lines(expl)
        rcfg = read_json(Path(run_dir) / "config.json", {}) or {}
        for e in expl.get("explorers") or []:
            if e.get("salvaged"):
                why = stop_rule_text(e.get("stop_rule"), rcfg, limit_minutes=_limit(run_dir, e.get("task")))
                reason = {"timed_out": why or "reached time limit", "stuck": why or "stuck", "stopped_by_hand": why or "stopped manually",
                          "stopped": "run was stopped", "unparsable_answer": "unparsable final answer"}.get(
                    e.get("salvage_reason"), e.get("salvage_reason"))
                who = f"{inner_fmt.what(e)} reporting task" if inner_fmt.has_inner(e) else f"Explorer {e.get('name')}"
                out.append(f"{who} ({reason}); salvaged its last saved report.")
        for e in expl.get("explorers") or []:
            if inner_fmt.has_inner(e):
                out += ["", f"### {inner_fmt.what(e)}", ""] + inner_fmt.lines(e, Path(run_dir))
        out += ["", "```", record_text(expl, suggestions=True), "```"]
    for v in store.versions_scored():
        s = store.scores(qid, v)
        if not s:
            continue
        mark = " (run default)" if v == version else ""
        out += ["", f"## Score {v}{mark}: {fmt_score(s.get('score'))}", "",
                "Dimensions: " + ", ".join(f"{d} {fmt_score(x)}" for d, x in (s.get("dims") or {}).items())]
        if v == version:
            out.append("Deliverable: " + deliverable_text(s, expl))
        if s.get("gates_failed"):
            out.append("Failed gates: " + "; ".join(s["gates_failed"]))
        if vetoed(s):
            out.append("Vetoes: " + veto_text(s))
        conf_label = {"low": "low", "medium": "medium", "high": "high"}
        for jd in s.get("judgements", []):
            conf = jd.get("confidence") or {}
            out.append(f"- Judge {jd['judge']} (sample {jd['sample']}"
                       + (f", {jd['model']} {jd.get('effort') or ''}".rstrip() if jd.get("model") else "") + "): "
                       + ", ".join(f"{d} {x:g}" + (f" (conf {conf_label.get(conf[d], conf[d])})" if conf.get(d) else "")
                                   for d, x in jd["scores"].items()))
            for k, fv in (jd.get("facts") or {}).items():
                if fv:
                    out.append(f"  - Fact {k}: {fv}")
            for d, why in jd.get("reasons", {}).items():
                if why:
                    out.append(f"  - {d}: {why}")
            for name, cast in (jd.get("vetoes") or {}).items():
                out.append(f"  - Veto {name}: " + ("yes. " + (jd.get("veto_reason") or "no reason given") if cast else "no"))
            sugg = jd.get("suggestions") or jd.get("critique")
            if sugg:
                out.append(f"  - Suggestions: {sugg}")
        if s.get("missing"):
            out.append("Missing judge samples: " + ", ".join(f"{m['task']} ({m['why']})" for m in s["missing"]))
    for rv in store.revisions(qid):
        when = f"Revision {rv['round']}" if rv.get("loop") is not None else f"Round {rv['round']} revision"
        out += ["", f"## {when}: {rv['action']}", "", rv.get("diagnosis") or ""]
        if rv.get("children"):
            out.append("New versions: " + ", ".join(rv["children"])
                       + "".join(f" ({c} duplicates {d}; skipped exploration and scoring)"
                                 for c, d in (rv.get("duplicates") or {}).items()))
    return "\n".join(out) + "\n"


def _limit(run_dir: Path, task_id: Optional[str]) -> Optional[float]:
    if not task_id:
        return None
    return (read_json(Path(run_dir) / "tasks" / task_id / "result.json", {}) or {}).get("limit_minutes")


def duration_text(seconds: float) -> str:
    s = int(round(float(seconds)))
    if s < 60:
        return f"{s}s"
    m = s // 60
    return f"{m}m" if m < 60 else f"{m // 60}h {m % 60}m"


STALE_SECONDS = 120


def running_tasks(run_dir: Path) -> List[Dict[str, Any]]:
    import calendar
    import time
    root = Path(run_dir) / "tasks"
    out = []
    for p in sorted(root.rglob("running.json")) if root.is_dir() else []:
        if "home" in p.relative_to(root).parts[:-1]:
            continue
        r = read_json(p, {}) or {}
        if not r.get("task_id"):
            continue
        try:
            age = time.time() - calendar.timegm(time.strptime(r.get("updated_at", ""), "%Y-%m-%dT%H:%M:%SZ"))
        except ValueError:
            age = 0.0
        r["stale"] = age > STALE_SECONDS
        r["age_seconds"] = age
        out.append(r)
    return out


def size_text(n: float) -> str:
    mb = float(n) / (1024 * 1024)
    return f"{mb / 1024:.1f} GB" if mb >= 1024 else f"{mb:.0f} MB" if mb >= 1 else f"{float(n) / 1024:.0f} KB"


def run_busy(run_dir: Path) -> bool:
    path = Path(run_dir) / ".lock"
    if not path.exists():
        return False
    try:
        fd = os.open(path, os.O_RDONLY)
    except OSError:
        return False
    try:
        fcntl.flock(fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
    except BlockingIOError:
        return True
    except OSError:
        return False
    else:
        fcntl.flock(fd, fcntl.LOCK_UN)
        return False
    finally:
        os.close(fd)


LOOP_KIND_LABELS = {"theory": "theory", "E": "empirical hypothesis", "imported": "imported", "free": "free (proposer chooses type)"}
KIND_ORDER = {k: i for i, k in enumerate(TASK_KINDS)}


PROBE_STAGE_LABELS = {"new": "preparing handoff files", "drafting": "drafting problem setup", "review": "awaiting setup review",
                      "approved": "setup approved", "running": "researching", "cut": "wrapping up",
                      "reported": "reported", "setup_failed": "setup failed", "setup_blocked": "setup blocked"}
JOB_STATE_LABELS = {"queued": "queued", "blocked": "blocked"}
JOB_KIND_LABELS = {"setup": "setup", "selector": "selector", "construction": "construction", "repair": "repair",
                   "salvage": "salvage", "check": "check"}


def probe_status_lines(r: Dict[str, Any]) -> List[str]:
    p = r.get("probe") or {}
    what = "inner probe" if r.get("kind") == "probe" else "expansion"
    stage = PROBE_STAGE_LABELS.get(p.get("state"), p.get("state") or "–")
    if p.get("cutting") and p.get("state") == "running":
        stage = "wrapping up"
    budget = p.get("budget")
    jobs = p.get("jobs") or []
    working = "; ".join(f"{j.get('job_id')} {JOB_KIND_LABELS.get(j.get('kind'), j.get('kind'))}"
                        + (f" (node {j.get('target')})" if j.get("target") and j.get("kind") != "setup" else "")
                        + ("" if j.get("state") == "running" else ", " + JOB_STATE_LABELS.get(j.get("state"), str(j.get("state"))))
                        for j in jobs) or "none"
    usd = p.get("usd")
    return [f"  {r['task_id']} ({what}, dir {p.get('dir')}): {stage}; research tasks counted: {p.get('research_tasks', 0)}"
            + (f" (cap {budget})" if budget is not None else " (no cap)")
            + f"; active engine jobs: {working}" + (f"; spent ~${usd:.2f}" if isinstance(usd, (int, float)) else "")
            + (f"; {p['baselines']}" if p.get("baselines") else "")
            + f"; elapsed {duration_text(float(r.get('running_seconds') or 0) + r['age_seconds'])}"]


def kind_label(kind: Optional[str], seen: Dict[str, Any]) -> str:
    if kind == "proposer" and ("screen" in seen or "sharpen" in seen):
        return "proposer (candidates)"
    if kind == "sharpen":
        return "proposer (sharpen)"
    if kind == "screen":
        return "screen judge"
    return TASK_KIND_LABELS.get(kind or "", kind or "–")


def _short(text: Any, n: int = 60) -> str:
    text = re.sub(r"\s+", " ", str(text or "")).strip()
    return text if len(text) <= n else text[:n - 1] + "…"


def loop_records(run_dir: Path) -> Dict[int, Dict[str, Any]]:
    d = Path(run_dir) / "loops"
    out: Dict[int, Dict[str, Any]] = {}
    for p in sorted(d.glob("L*.json")) if d.is_dir() else []:
        rec = read_json(p, {}) or {}
        if isinstance(rec.get("loop"), int):
            out[rec["loop"]] = rec
    return out


def loops_status(run_dir: Path, version: str, cfg: Dict[str, Any], busy: bool) -> List[str]:
    from .loop import STAGE_LABELS
    store = Store(run_dir)
    recs = loop_records(run_dir)
    lp = cfg.get("loop") or {}
    n = int(lp.get("loops") or 0) or (max(recs) if recs else 0)
    by_loop: Dict[int, List[Dict[str, Any]]] = {}
    for q in store.all():
        if q.get("loop") is not None:
            by_loop.setdefault(int(q["loop"]), []).append(q)
    ended = sum(1 for k in range(1, n + 1) if (recs.get(k) or {}).get("end"))
    started = sum(1 for k in range(1, n + 1) if k in recs)
    rounds = lp.get("rounds")
    out = [f"Question loops: {n} (1 question each, " + (f"up to {rounds} revision(s)" if rounds else "no revisions")
           + f"); {ended} finished, {started - ended} active"
           + (f", {n - started} not started" if n > started else "")]
    for k in range(1, n + 1):
        rec = recs.get(k) or {}
        head = f"  {loop_label(k)}"
        if rec.get("mode") == "free":
            head += " (free: no map, proposer chooses type)"
        elif rec:
            num = f" #{rec['direction']}" if rec.get("direction") else ""
            head += f" ({LOOP_KIND_LABELS.get(rec.get('kind'), rec.get('kind') or '–')}; focus{num}: {_short(rec.get('focus'))})"
        if not rec:
            where = "not started"
        elif rec.get("end"):
            where = "finished: " + str(rec["end"].get("text") or rec["end"].get("reason"))
        elif rec.get("stage"):
            step = STAGE_LABELS.get(rec["stage"], rec["stage"])
            cur = f" ({rec['current']})" if rec.get("current") else ""
            where = (f"running {step}{cur}" if busy else f"paused at {step}{cur} (run is not active)")
        else:
            where = "starting" if busy else "not started"
        out.append(head + ": " + where)
        qs = sorted(by_loop.get(k, []), key=lambda q: q["qid"])
        if qs:
            parts = []
            rows = [(q, store.scores(q["qid"], version), store.exploration(q["qid"]))
                    for q in qs if not q.get("duplicate_of")]
            scored = [x for x in rows if (x[1] or {}).get("score") is not None]
            pool = [x for x in scored if finished(x[1], x[2])] or scored
            best = sorted(pool, key=lambda x: (-x[1]["score"], x[0]["qid"]))[0][0]["qid"] if pool else None
            for q in qs:
                if q.get("duplicate_of"):
                    parts.append(f"{q['qid']} duplicate of {q['duplicate_of']}")
                    continue
                sc = store.scores(q["qid"], version)
                expl = store.exploration(q["qid"])
                s = (sc or {}).get("score")
                st = (expl or {}).get("status")
                tags = [status_label(st, expl)] if st in TAGGED else []
                tags += [f"rev {q['round']}"] if q.get("round") else []
                tags += ["deliverable"] if finished(sc, expl) else []
                tags += ["referee veto"] if vetoed(sc) else []
                if q["qid"] == best and len(rows) > 1:
                    tags.append("leaderboard pick")
                tag = ", ".join(tags)
                parts.append(f"{q['qid']} {fmt_score(s) if s is not None else 'unscored'}" + (f" ({tag})" if tag else ""))
            out.append("     versions: " + "; ".join(parts))
    return out


def status(run_dir: Path, version: str, totals: Optional[Dict[str, Any]] = None, busy: Optional[bool] = None) -> str:
    run_dir = Path(run_dir)
    meta = read_json(run_dir / "run.json", {})
    cfg = read_json(run_dir / "config.json", {})
    st = read_json(run_dir / "state.json", {})
    store = Store(run_dir)
    qs = store.all()
    n_dup = sum(1 for q in qs if q.get("duplicate_of"))
    n_expl = sum(1 for q in qs if (store.exploration(q["qid"]) or {}).get("complete"))
    n_scored = sum(1 for q in qs if store.scores(q["qid"], version))
    models = meta.get("models") or {}
    if models:
        groups: Dict[str, List[str]] = {}
        for role in ROLES:
            if models.get(role):
                groups.setdefault(models[role], []).append(ROLE_LABELS.get(role, role))
        model_text = "; ".join(f"{m} ({', '.join(rs)})" for m, rs in groups.items())
    else:
        model_text = str(meta.get("model") or "–")
    out = [f"Run {meta.get('name')} (created {meta.get('created_at')}, qloop {meta.get('qloop_version') or '0.1.0'}, "
           f"scoring version {version})", f"Models: {model_text}"]
    tp = meta.get("topic") or {}
    if tp:
        out.append(f"Topic pack: {tp.get('name')} (version {tp.get('pack_version')}, copied from {tp.get('source')})")
    looped = (run_dir / "loops").is_dir() or st.get("stage") == "loops"
    busy = run_busy(run_dir) if busy is None else busy
    if looped:
        what = ("running" if busy else
                {"done": "completed", "loops": "stopped (re-run the same command to resume)"}.get(st.get("stage"), "not started"))
        out.append(f"Progress: {what}")
    else:
        stage = {"generate": "proposing & revising", "explore_and_score": "exploring & scoring",
                 "select": "selecting lineages", "done": "completed"}
        rounds = (cfg.get("loop") or {}).get("rounds")
        out.append(f"Progress: round {st.get('round', 0)} (0..{rounds}), "
                   f"{stage.get(st.get('stage'), st.get('stage') or 'not started')}")
    out.append(f"Questions: {len(qs)} total ({n_dup} duplicates), {n_expl} explored, {n_scored} scored")
    if looped:
        out += loops_status(run_dir, version, cfg, busy)
    expls = [store.exploration(q["qid"]) or {} for q in qs]
    n_salv = sum(1 for e in expls for x in e.get("explorers") or [] if x.get("salvaged"))
    n_noscout = sum(1 for e in expls if e.get("complete") and not (e.get("scout") or {}).get("verdict"))
    n_noexpl = sum(1 for e in expls if e.get("complete") and not e.get("skipped_exploration")
                   and not any(x.get("outcome") for x in e.get("explorers") or []))
    if n_salv or n_noscout or n_noexpl:
        out.append(f"Records: {n_salv} salvaged exploration report(s); {n_noscout} missing scout; {n_noexpl} missing exploration")
    found = findings(run_dir, version)
    if found:
        out.append("Verified findings: " + ", ".join(f"{f['qid']} {f['conclusion']}" for f in found) + " (see findings.md)")
    paused = run_dir / "PAUSED.txt"
    if paused.exists():
        out.append("Pause note: " + paused.read_text(encoding="utf-8").strip())
    if totals:
        caps = ("no caps" if totals["cap_usd"] is None and totals["cap_tasks"] is None
                else f"spend {cap_text(totals['cap_usd'])}, tasks {cap_text(totals['cap_tasks'], 'tasks')}")
        out.append(f"Spend: ~${totals['usd']:.2f} (estimated portion: ${totals['usd_estimated']:.2f}); "
                   f"tasks: {totals['tasks']}; {caps}")
        if totals.get("by_role"):
            out.append("By task kind (attempts, cost, avg): " + "; ".join(
                f"{kind_label(k, totals['by_role'])} {v['attempts']}x ${v['usd']:.2f}"
                + (f" (${v['usd'] / v['attempts']:.2f})" if v["attempts"] else "")
                for k, v in sorted(totals["by_role"].items(), key=lambda kv: KIND_ORDER.get(kv[0], 99))))
        if len(totals.get("by_model") or {}) > 1:
            out.append("By model: " + "; ".join(f"{k} {v['attempts']}x ${v['usd']:.2f}"
                                                for k, v in sorted(totals["by_model"].items())))
        if totals.get("unpriced_models"):
            out.append(f"Unpriced models (priced using role's configured model): {', '.join(totals['unpriced_models'])}")
        if totals.get("models_seen"):
            out.append(f"Session models: {', '.join(totals['models_seen'])}; Codex CLI: {', '.join(totals['cli_versions']) or '–'}")
    running = running_tasks(run_dir)
    live = [r for r in running if not r["stale"]]
    if live:
        out.append(f"Active tasks ({len(live)}; stop one without stopping the run: ./qloop.sh stop-task <task> --name {run_dir.name}):")
        for r in sorted(live, key=lambda r: -float(r.get("running_seconds") or 0)):
            idle = float(r.get("idle_seconds") or 0)
            if r.get("probe"):
                out += probe_status_lines(r)
                continue
            out.append(f"  {r['task_id']} ({kind_label(r.get('kind') or r.get('role'), {k: 1 for k in TASK_KINDS})}, "
                       f"attempt {r.get('attempt')}): "
                       f"elapsed {duration_text(float(r.get('running_seconds') or 0) + r['age_seconds'])}, "
                       + (f"idle {duration_text(idle + r['age_seconds'])}" if idle >= 60 else "active recently"))
    if len(running) > len(live):
        out.append(f"Note: {len(running) - len(live)} stale running marker(s) (no update for >{STALE_SECONDS // 60}m); "
                   "their owning process likely exited and those tasks will restart on resume.")
    vio, skipped, uploads = [], [], []
    stops: Dict[str, List[str]] = {"stuck": [], "hard_limit": [], "by_hand": []}
    for p in sorted((run_dir / "tasks").rglob("result.json")) if (run_dir / "tasks").is_dir() else []:
        if "home" in p.relative_to(run_dir / "tasks").parts[:-1]:
            continue
        for a in read_json(p.parent / "attempts.json", []) or []:
            if a.get("stop_rule") in stops:
                stops[a["stop_rule"]].append(str(p.parent.relative_to(run_dir / "tasks")))
        r = read_json(p, {})
        if r.get("violations"):
            vio.append(r.get("task_id"))
        left = [x for x in r.get("record_skipped") or [] if x.get("kind") != "input"]
        if left:
            skipped.append((r.get("task_id"), sum(int(x.get("bytes") or 0) for x in left)))
        if r.get("upload_like_commands"):
            uploads.append((r.get("task_id"), len(r["upload_like_commands"])))
    if any(stops.values()):
        stuck_m = stuck_minutes(cfg)
        parts = []
        if stops["stuck"]:
            parts.append(f"stuck ({stuck_m:g}m idle) x{len(stops['stuck'])}"
                         if stuck_m is not None else f"stuck x{len(stops['stuck'])}")
        if stops["hard_limit"]:
            parts.append(f"time limit x{len(stops['hard_limit'])}")
        if stops["by_hand"]:
            parts.append(f"stopped manually (stop-task) x{len(stops['by_hand'])}")
        tasks = sorted(set(sum(stops.values(), [])))
        out.append("Terminated attempts: " + ", ".join(parts) + f"; tasks: {', '.join(tasks[:10])}"
                   + (" ..." if len(tasks) > 10 else "")
                   + " (explorers salvage their saved reports; other roles retry stuck/timed-out attempts, "
                   "but manually stopped attempts are not retried; see each task's attempts.json)")
    if vio:
        out.append(f"Disallowed network/MCP activity (recorded; affected judge samples excluded): {', '.join(vio[:10])}")
    if uploads:
        out.append(f"Upload-like shell commands (informational audit only, not violations): {sum(n for _, n in uploads)} command(s) "
                   f"across {', '.join(t for t, _ in uploads[:10])}" + (" ..." if len(uploads) > 10 else "")
                   + " (see upload_like_commands in each task's result.json)")
    if skipped:
        out.append(f"Large/cached files omitted from task archives: {len(skipped)} task(s), ~{size_text(sum(b for _, b in skipped))} "
                   f"(see record_skipped in each task's result.json): {', '.join(t for t, _ in skipped[:10])}"
                   + (" ..." if len(skipped) > 10 else ""))
    rows = leaderboard(run_dir, version)
    if rows:
        out.append("Top 5 loops (best version per loop):" if looped else "Top 5 lineages:")
        modes = loop_modes(run_dir)
        labels = padded([loop_tag(r.get("loop"), modes) for r in rows[:5]]) if looped else [""] * len(rows[:5])
        for r, label in zip(rows[:5], labels):
            mark = deliverable_mark(r, "      ")
            out.append(f"  {label}{r['best']}  {fmt_score(r['score'])}  {mark}  {r['title'][:70]}")
    return "\n".join(out)
