"""Preliminary exploration of a question: the literature scout, the explorers and the checks of their claims."""
from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any, Dict, List, Optional

from . import config, gpu, inner, probe
from .codex import TaskSpec, answer_text, parallel
from .questions import card
from .templates import network_rule
from .util import bullet_list, last_json, last_tag, now_iso, write_json

SCOUT_VERDICTS = ("ANSWERED", "POSED_OPEN", "PARTIAL", "NEW", "ILL_POSED")
OUTCOMES = ("SETTLED", "CONJECTURE_ONLY", "KNOWN", "PARTIAL", "NO_PROGRESS")
CLAIMS = ("SETTLED", "CONJECTURE_ONLY", "KNOWN")
LEGACY_CLAIMS = ("PROVED", "REFUTED")
PREMISE_STATUSES = ("confirmed", "contradicted", "not found", "already in the literature")
NEEDS = ("confirmed", "weak", "not found")
UNMET = ("yes", "partly", "no")
CONJECTURE_FATES = ("confirmed", "refuted", "undecided", "none given")
EXPERIMENT_RESULTS = ("supported", "not_supported", "mixed", "not_run", "n/a")
REPORT_FILE = "REPORT.json"
REPORT_MAX_BYTES = 2_000_000
SAVED = "what follows is the last report it saved"
NO_DATA_NOTE = "No dataset is provided on this machine; use synthetic data."
NO_DATA = "No dataset is provided on this machine."
DOWNLOAD_NOTE = ('Your shell commands can reach the network, so when the experiment needs real data you may download '
                 'a public dataset or model (installing a framework is fine too). Keep all downloads under about {gb} '
                 'GB in total, {gpu}, and record in REPORT.json exactly what you used: name, version or commit, URL, '
                 'and how you extracted or preprocessed it. If the download fails, use synthetic data instead and say '
                 'so.')
CHECKS = ("CONFIRMED", "CONJECTURE_ONLY", "REJECTED")
AUDITS = ("CONFIRMED", "GAP")
DIFFICULTIES = ("easy", "moderate", "hard", "very_hard")
SAFETY_CHARS = 200_000


def uncut(text: str, what: str = "text") -> str:
    text = text or ""
    if len(text) <= SAFETY_CHARS:
        return text
    return (text[:SAFETY_CHARS] + f"\n[The {what} is cut here: it is {len(text)} characters long and only the "
            f"first {SAFETY_CHARS} are shown.]")


def download_note(cfg: Dict[str, Any]) -> str:
    return DOWNLOAD_NOTE.format(gb=f"{config.explorer_max_download_gb(cfg):g}", gpu=gpu.explorer_gpu_clause(cfg))


def _strs(x: Any) -> List[str]:
    if isinstance(x, list):
        return [str(v).strip() for v in x if str(v).strip()]
    return [str(x).strip()] if x and str(x).strip() else []


def _text(x: Any) -> str:
    if isinstance(x, list):
        return "\n".join(str(v).strip() for v in x if str(v).strip())
    if isinstance(x, dict):
        return "; ".join(f"{k}: {v}" for k, v in x.items())
    return str(x if x is not None else "").strip()


def _word(x: Any) -> str:
    return re.sub(r"\s+", " ", _text(x).lower().replace("_", " ").replace("-", " ")).strip()


def conjecture_fate(x: Any) -> str:
    w = _word(x)
    if w in CONJECTURE_FATES:
        return w
    if w in ("none", "no conjecture", "not given"):
        return "none given"
    return _text(x)


def experiment_result(x: Any) -> str:
    w = _word(x)
    if w in ("n/a", "na", "n a", "not applicable"):
        return "n/a"
    u = w.replace(" ", "_")
    return u if u in EXPERIMENT_RESULTS else _text(x)


def parse_scout(text: str) -> Optional[Dict[str, Any]]:
    obj = last_json(text)
    if isinstance(obj, dict):
        v = str(obj.get("verdict") or "").strip().upper().replace(" ", "_").replace("-", "_")
        if v in SCOUT_VERDICTS:
            sources = []
            for s in obj.get("sources") if isinstance(obj.get("sources"), list) else []:
                if isinstance(s, dict):
                    sources.append({k: str(s.get(k) or "").strip() for k in ("citation", "url", "relevance")})
                elif str(s).strip():
                    sources.append({"citation": str(s).strip(), "url": "", "relevance": ""})
            closest = obj.get("closest") if isinstance(obj.get("closest"), dict) else {}
            premises = []
            for c in obj.get("premise_check") if isinstance(obj.get("premise_check"), list) else []:
                if isinstance(c, dict) and str(c.get("claim") or "").strip():
                    st = str(c.get("status") or "").strip().lower().replace("_", " ")
                    premises.append({"claim": str(c["claim"]).strip(), "status": st,
                                     "note": str(c.get("note") or "").strip()})
            pc = obj.get("problem_check") if isinstance(obj.get("problem_check"), dict) else {}
            problem_check = {"need": _word(pc.get("need")), "unmet": _word(pc.get("unmet")), "note": _text(pc.get("note"))}
            return {"verdict": v, "summary": str(obj.get("summary") or "").strip(), "sources": sources,
                    "issues": str(obj.get("issues") or "").strip(),
                    "closest": {k: str(closest.get(k) or "").strip() for k in ("citation", "difference")},
                    "problem_check": problem_check if any(problem_check.values()) else None,
                    "premise_check": premises}
    v = last_tag(text, "SCOUT", SCOUT_VERDICTS)
    if v:
        return {"verdict": v, "summary": (text or "").strip()[-2000:], "sources": [], "issues": "",
                "closest": {"citation": "", "difference": ""}, "problem_check": None, "premise_check": []}
    return None


def parse_explorer(text: str) -> Optional[Dict[str, Any]]:
    obj = last_json(text)
    if not isinstance(obj, dict):
        return None
    out = str(obj.get("outcome") or "").strip().upper().replace(" ", "_").replace("-", "_")
    if out not in OUTCOMES:
        return None
    diff = str(obj.get("difficulty") or "").strip().lower().replace(" ", "_").replace("-", "_")
    checks = []
    for c in obj.get("progress_check") if isinstance(obj.get("progress_check"), list) else []:
        if isinstance(c, dict) and _text(c.get("claim")):
            checks.append({"claim": _text(c.get("claim")), "status": _word(c.get("status")), "note": _text(c.get("note"))})
        elif isinstance(c, str) and c.strip():
            checks.append({"claim": c.strip(), "status": "", "note": ""})
    return {"outcome": out, "summary": _text(obj.get("summary")), "answer": _text(obj.get("answer")),
            "conjecture": conjecture_fate(obj.get("conjecture")) if obj.get("conjecture") is not None else "",
            "experiment": experiment_result(obj.get("experiment")) if obj.get("experiment") is not None else "",
            "evidence": _text(obj.get("evidence")), "for_the_problem": _text(obj.get("for_the_problem")),
            "progress_check": checks,
            "partial_results": _strs(obj.get("partial_results")), "experiments": _strs(obj.get("experiments")),
            "obstacles": _strs(obj.get("obstacles")), "ways_in": _strs(obj.get("ways_in")),
            "difficulty": diff if diff in DIFFICULTIES else "", "suggestions": _strs(obj.get("suggestions"))}


def salvage_report(home: Path) -> Optional[str]:
    p = Path(home) / REPORT_FILE
    try:
        if not p.is_file() or p.stat().st_size > REPORT_MAX_BYTES:
            return None
        text = p.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None
    if parse_explorer(text) is None:
        return None
    obj = last_json(text)
    return json.dumps(obj, ensure_ascii=False)


def _verdict(text: str, tag: str, choices) -> Optional[str]:
    v = last_tag(text, tag, choices)
    if v is None:
        obj = last_json(text)
        w = str(obj.get(tag.lower()) or "").strip().upper().replace(" ", "_") if isinstance(obj, dict) else ""
        if w in choices:
            v = w
    return v


def parse_check(text: str) -> Optional[Dict[str, str]]:
    v = _verdict(text, "CHECK", CHECKS)
    if v is None:
        return None
    return {"check": v, "reason": uncut((text or "").strip(), "checker's answer")}


def parse_audit(text: str) -> Optional[Dict[str, str]]:
    v = _verdict(text, "AUDIT", AUDITS)
    if v is None:
        return None
    return {"audit": v, "reason": uncut((text or "").strip(), "second check's answer")}


def check_passed(e: Dict[str, Any], check_claims: bool = True) -> bool:
    c = e.get("check")
    if c == "CONFIRMED" or (c == "CONJECTURE_ONLY" and e.get("outcome") == "CONJECTURE_ONLY"):
        return True
    return not check_claims and c is None


def status(expl: Dict[str, Any], check_claims: bool = True) -> str:
    scout = expl.get("scout") or {}
    if scout.get("verdict") == "ANSWERED":
        return "answered"
    rows = expl.get("explorers") or []
    if any(e.get("outcome") == "KNOWN" and check_passed(e, check_claims) for e in rows):
        return "answered"
    settled = [e for e in rows if e.get("outcome") == "SETTLED" and check_passed(e, check_claims)]
    if settled:
        audits = [e.get("audit") for e in settled]
        return "disputed" if "GAP" in audits and "CONFIRMED" not in audits else "settled"
    if any((e.get("outcome") == "CONJECTURE_ONLY" and check_passed(e, check_claims))
           or (e.get("outcome") in ("SETTLED", "KNOWN") and e.get("check") == "CONJECTURE_ONLY") for e in rows):
        return "guess_settled"
    if scout.get("verdict") == "ILL_POSED":
        return "ill_posed"
    if scout.get("verdict") == "POSED_OPEN":
        return "posed_open"
    return "open"


STATUS_LABELS = {
    "answered": "Answered in literature",
    "settled": "Settled (same-model check, unverified by human)",
    "disputed": "Disputed (checks disagree)",
    "guess_settled": "Open (only conjecture settled)",
    "ill_posed": "Ill-posed",
    "posed_open": "Posed in literature, open",
    "open": "Open",
    "proved": "Proved (same-model check, unverified by human)",
    "refuted": "Refuted (same-model check, unverified by human)",
}
SETTLED_LABELS = {
    2: "Settled (checked twice by same model, unverified by human)",
    1: "Settled (checked once by same model, unverified by human)",
    0: "Settled (unchecked)",
}
SOLVED = ("settled",)
LEGACY_SOLVED = {"proved": "PROVED", "refuted": "REFUTED"}


def checks_passed(expl: Optional[Dict[str, Any]]) -> int:
    rows = (expl or {}).get("explorers") or []
    st = (expl or {}).get("status")
    if st in LEGACY_SOLVED:
        return int(any(e.get("outcome") == LEGACY_SOLVED[st] and e.get("check") == "CONFIRMED" for e in rows))
    settled = [e for e in rows if e.get("outcome") == "SETTLED"]
    if any(e.get("check") == "CONFIRMED" and e.get("audit") == "CONFIRMED" for e in settled):
        return 2
    return int(any(e.get("check") == "CONFIRMED" for e in settled))


def status_label(st: Optional[str], expl: Optional[Dict[str, Any]] = None) -> str:
    if not st:
        return "–"
    if st == "settled" and expl is not None:
        return SETTLED_LABELS[checks_passed(expl)]
    return STATUS_LABELS.get(st, st)


STATE_HEAD = "STATE OF THE QUESTION AFTER THE CHECKS: "
STATE_SETTLED = {
    2: STATE_HEAD + ("settled. The explorer claims to have answered the question, the first check confirmed this, "
                     "and so did the second, independent check. All three are models of the same kind, and no person "
                     "has verified the result."),
    1: STATE_HEAD + ("settled. The explorer claims to have answered the question, and one independent check confirmed "
                     "this. Both are models of the same kind, and no person has verified the result."),
    0: STATE_HEAD + "settled according to the explorer. The claim was not checked."}
STATE_TEXT = {
    "disputed": STATE_HEAD + ("disputed. The explorer claims to have answered the question and the first check "
                              "confirmed this, but the second, independent check found a gap (see above). Treat the "
                              "answer as unproven unless you can settle the disagreement yourself."),
    "guess_settled": STATE_HEAD + ("only the conjecture is settled. What was established concerns the proposer's "
                                   "guess at the answer; the question itself is still open."),
    "answered": STATE_HEAD + "already answered in the literature (see above).",
    "ill_posed": STATE_HEAD + "the literature scout judged the question ill-posed (see above).",
    "posed_open": STATE_HEAD + "open.", "open": STATE_HEAD + "open."}
REJECTED_NOTE = " A claim of the explorer was rejected by the check (see above)."


def state_paragraph(expl: Optional[Dict[str, Any]]) -> str:
    st = (expl or {}).get("status")
    if st == "settled":
        return STATE_SETTLED[checks_passed(expl)]
    if st not in STATE_TEXT:
        return ""
    text = STATE_TEXT[st]
    if st in ("open", "posed_open") and any(e.get("check") == "REJECTED" for e in (expl or {}).get("explorers") or []):
        text += REJECTED_NOTE
    return text


AUDIT_NOT_MADE = {"empirical": "Second, independent check: not made (the question is an empirical one).",
                  "off": "Second, independent check: not made (it is switched off).",
                  "failed": "Second, independent check: not made (the task did not complete)."}


def record_text(expl: Optional[Dict[str, Any]], parts=("scout", "exploration"), suggestions: bool = False) -> str:
    if not expl:
        return "No exploration record."
    out: List[str] = []
    qtype = expl.get("type")
    if "scout" in parts:
        s = expl.get("scout") or {}
        if s.get("verdict"):
            block = [f"LITERATURE SCOUT (verdict: {s['verdict']})", s.get("summary") or "(no summary)"]
            if s.get("sources"):
                block.append("Sources the scout cited:\n" + bullet_list(
                    " — ".join(x for x in (src.get("citation"), src.get("url"), src.get("relevance")) if x)
                    for src in s["sources"]))
            c = s.get("closest") or {}
            if c.get("citation"):
                block.append(f"Closest prior work named by the scout: {c['citation']}"
                             + (f"\nHow the question differs from it: {c['difference']}" if c.get("difference") else ""))
            pc = s.get("problem_check") or {}
            if any(pc.values()):
                block.append(f"The scout's check of the problem: need {pc.get('need') or 'not stated'}; "
                             f"still unmet: {pc.get('unmet') or 'not stated'}." + (f" {pc['note']}" if pc.get("note") else ""))
            if s.get("premise_check"):
                block.append("The scout's check of the facts stated with the question:\n" + bullet_list(
                    f"{x['claim']} — {x.get('status') or 'no status'}" + (f" ({x['note']})" if x.get("note") else "")
                    for x in s["premise_check"]))
            if s.get("issues"):
                block.append(f"Problems with the statement noted by the scout: {s['issues']}")
            out.append("\n".join(block))
        else:
            out.append("LITERATURE SCOUT: no report (the task failed on every attempt).")
    if "exploration" in parts:
        if expl.get("skipped_exploration"):
            out.append("PRELIMINARY ATTEMPT: not made, because the literature scout found the question "
                       f"{(expl.get('scout') or {}).get('verdict', '')}.")
        for e in expl.get("explorers", []):
            if not e.get("outcome"):
                out.append(inner_missing_line(e) if e.get("inner") else
                           f"PRELIMINARY ATTEMPT ({e['name']}): no report (the task failed or was stopped).")
                continue
            block = [f"PRELIMINARY ATTEMPT ({e['name']}; claimed outcome: {e['outcome']}"
                     + (f"; difficulty estimate: {e['difficulty']}" if e.get("difficulty") else "") + ")"]
            line = inner_lines(e) if e.get("inner") else attempt_line(e)
            if line:
                block.append(line)
            if e.get("answer"):
                block.append(f"Answer claimed: {uncut(e['answer'], 'answer')}")
            if e.get("conjecture"):
                block.append(f"Fate of the proposer's conjecture: {e['conjecture']}")
            if e.get("experiment") and (qtype == "E" or (qtype is None and e["experiment"] != "n/a")):
                block.append(f"Result of the experiment: {e['experiment']}")
            block.append(e.get("summary") or "(no summary)")
            if e.get("evidence"):
                block.append("Evidence for the claimed outcome:\n" + uncut(e["evidence"], "evidence"))
            if e.get("for_the_problem"):
                block.append("What this means for the problem, according to the explorer: "
                             + uncut(e["for_the_problem"], "text"))
            if e.get("progress_check"):
                block.append("The explorer's check of the proposer's own results:\n" + bullet_list(
                    f"{x['claim']} — {x.get('status') or 'no status'}" + (f" ({x['note']})" if x.get("note") else "")
                    for x in e["progress_check"]))
            if e.get("partial_results"):
                block.append("Partial results:\n" + bullet_list(e["partial_results"]))
            if e.get("experiments"):
                block.append("Computations and experiments run:\n" + bullet_list(e["experiments"]))
            if e.get("obstacles"):
                block.append("Obstacles:\n" + bullet_list(e["obstacles"]))
            if e.get("ways_in"):
                block.append("Ways in named by the explorer:\n" + bullet_list(e["ways_in"]))
            if e.get("outcome") in LEGACY_CLAIMS:
                c = e.get("check")
                block.append(f"Independent check of the claimed outcome: {c}. "
                             + uncut(e.get("check_reason") or "", "checker's answer") if c else
                             "Independent check of the claimed outcome: not available.")
            elif e.get("outcome") in CLAIMS:
                c = e.get("check")
                if e.get("inner"):
                    block += probe.check_lines(e["inner"])
                if c:
                    block.append(f"First check of the claimed outcome: {c}. "
                                 + uncut(e.get("check_reason") or "", "checker's answer"))
                elif expl.get("checks_on") is False:
                    block.append("First check of the claimed outcome: not made (checks are switched off).")
                else:
                    block.append("First check of the claimed outcome: not available (the task did not complete).")
                if e.get("outcome") == "SETTLED" and c == "CONFIRMED":
                    a = e.get("audit")
                    if a:
                        block.append(f"Second, independent check: {a}. "
                                     + uncut(e.get("audit_reason") or "", "second check's answer"))
                    elif e.get("audit_skip") in AUDIT_NOT_MADE:
                        block.append(AUDIT_NOT_MADE[e["audit_skip"]])
            if suggestions and e.get("suggestions"):
                block.append("The explorer's suggestions for sharpening the question:\n"
                             + bullet_list(e["suggestions"]))
            out.append("\n".join(block))
        state = state_paragraph(expl)
        if state:
            out.append(state)
    return "\n\n".join(out) if out else "No exploration record."


def duration_en(seconds: float) -> str:
    s = int(round(float(seconds)))
    if s < 60:
        return f"{s} s"
    m = s // 60
    return f"{m} min" if m < 60 else (f"{m // 60} h {m % 60} min" if m % 60 else f"{m // 60} h")


def attempt_line(e: Dict[str, Any]) -> str:
    if e.get("seconds") is None:
        return "Note: the exploration was cut short; this is its last saved report." if e.get("salvaged") else ""
    took = f"The attempt worked for {duration_en(e['seconds'])}"
    rule, why = e.get("stop_rule"), e.get("salvage_reason")
    if rule == "stuck":
        m = e.get("stuck_minutes")
        return (f"{took} and was then ended because it had shown no activity of any kind for "
                + (f"{m:g} minutes" if m is not None else "a long time") + f" (taken to be stuck); {SAVED}.")
    if rule == "by_hand":
        return f"{took} and was then ended by hand before it finished; {SAVED}."
    if rule == "hard_limit":
        lim = e.get("limit_minutes")
        return (f"{took} and was then ended at its time limit" + (f" of {lim:g} minutes" if lim is not None else "")
                + f"; {SAVED}.")
    if why == "stopped":
        return f"{took} and was then stopped together with the whole run; {SAVED}."
    if why == "unparsable_answer":
        return f"{took}; its final answer could not be read, so {SAVED}."
    return took + "."


def inner_lines(e: Dict[str, Any]) -> str:
    d = e.get("inner") or {}
    v = (d.get("engine") or {}).get("version") or "unknown"
    out = [("This attempt was made by a multi-agent proof-search campaign (the Ramulus engine, version "
            f"{v}). The report below was written by a separate agent that read the campaign's files and did no "
            "research of its own. " + (d.get("summary_line") or "")).rstrip(),
           f"How the campaign read the question (according to the reporting agent): {d.get('pack_fidelity') or 'not stated'}. "
           f"{d.get('pack_note') or ''}".rstrip()]
    if d.get("downgraded_from"):
        out.append(f"The reporting agent claimed {d['downgraded_from']}; the program recorded PARTIAL because "
                   f"{d.get('downgrade_reason')}.")
    elif d.get("not_downgraded_reason"):
        out.append(f"The reporting agent claimed {e.get('outcome')} although {d['not_downgraded_reason']}; this run's "
                   "configuration asks the program to keep such a claim, so it was not downgraded.")
    if d.get("reporter_missing"):
        out.append("No report could be obtained from the reporting agent; the entries below were assembled by the program.")
    return "\n".join(out)


def inner_missing_line(e: Dict[str, Any]) -> str:
    d = e.get("inner") or {}
    v = (d.get("engine") or {}).get("version") or "unknown"
    head = (f"PRELIMINARY ATTEMPT ({e['name']}): no report. The attempt was to be made by a multi-agent proof-search "
            f"campaign (the Ramulus engine, version {v}), but ")
    if e.get("problem") == "setup_blocked":
        return head + "its setup agent could not be run because the model had no capacity, so no research was done."
    n = d.get("drafts")
    why = d.get("end_reason")
    out = head + ("the campaign was stopped by hand while its problem statement was being set up, so no research was "
                  "done." if why == "stopped_by_user" else
                  "the campaign could not turn the question into a problem statement that passed its validation"
                  + (f" (drafted {n} times)" if n else "") + ", so no research was done.")
    if d.get("fallback"):
        many = len(d["fallback"]) > 1
        out += (" As this run's configuration asks (inner.setup_fallback), the question was then given to the "
                f"explorer{'s' if many else ''} used with the inner layer off ({', '.join(d['fallback'])}) instead; "
                + ("their reports are above." if many else "its report is above."))
    return out


def scout_brief(expl_scout: Optional[Dict[str, Any]]) -> str:
    if not expl_scout or not expl_scout.get("verdict"):
        return "The literature scout gave no report."
    return record_text({"scout": expl_scout}, parts=("scout",))


def data_note(cfg: Dict[str, Any]) -> str:
    d = config.explorer_data_dir(cfg)
    net = config.shell_network(cfg, "explorer")
    gpu_line = "" if net else gpu.explorer_gpu_sentence(cfg)
    if d is None:
        return NO_DATA + " " + download_note(cfg) if net else NO_DATA_NOTE + (" " + gpu_line if gpu_line else "")
    try:
        text = (d / "README.md").read_text(encoding="utf-8", errors="replace").strip()
    except OSError:
        text = ""
    if len(text) > 4000:
        text = text[:4000] + " [...]"
    head = (f"A dataset is provided on this machine in the folder {d}. It is read-only: "
            "read from it, and write everything you produce in your working directory.")
    note = head + ("\nIts README.md says:\n" + text if text
                   else "\nThe folder has no README.md; list it to see what it holds.")
    return note + ("\n" + download_note(cfg) if net else ("\n" + gpu_line if gpu_line else ""))


class Explorer:
    def __init__(self, ctx, explorer_timeout_factor: float = 1.0):
        self.ctx = ctx
        self.explorer_timeout_factor = float(explorer_timeout_factor)

    def _spec(self, task_id: str, role: str, template: str, values: Dict[str, Any], check, expect=None,
              meta=None, salvage=None, kind: Optional[str] = None) -> TaskSpec:
        cfg = self.ctx.cfg
        minutes = config.timeout(cfg, role)
        if minutes is not None and role == "explorer":
            minutes *= self.explorer_timeout_factor
        values = dict(values, network_rule=network_rule(config.web_search(cfg, role), config.shell_network(cfg, role)),
                      **config.time_values(cfg, minutes))
        prompt = self.ctx.prompts.render(template, values)
        return TaskSpec(task_id=task_id, prompt=prompt, role=role, timeout_minutes=minutes, check=check,
                        expect=expect, meta=meta or {}, salvage=salvage, kind=kind,
                        estimate_usd=config.task_estimate(cfg, kind) if kind else None)

    def mode(self, q: Dict[str, Any]) -> str:
        mode = getattr(self.ctx, "explore_with", None) or "explorer"
        if mode == "explorer":
            return mode
        if (q.get("type") or "") in (inner.settings(self.ctx.cfg).get("skip_types") or []):
            return "explorer"
        return mode

    def ctx_dir(self) -> Path:
        return Path(getattr(self.ctx, "dir", None) or getattr(self.ctx, "run_dir", "."))

    def previous_attempts(self, q: Dict[str, Any], depth: int = 2) -> str:
        store, out, cur = self.ctx.store, [], q
        for _ in range(depth):
            if not cur.get("parent"):
                break
            parent = store.get(cur["parent"])
            if not parent:
                break
            rec = record_text(store.exploration(parent["qid"]), suggestions=True)
            out.append(f"EARLIER VERSION {parent['qid']}\n{card(parent)}\n\nITS RECORD\n{rec}")
            cur = parent
        return "\n\n".join(out) if out else "None: this is the first version of the question."

    def run(self, q: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        store, cfg, runner, scope = self.ctx.store, self.ctx.cfg, self.ctx.runner, self.ctx.scope
        path = store.path(q["qid"]) / "exploration.json"
        old = store.exploration(q["qid"])
        if old and old.get("complete"):
            return old
        lp = cfg["loop"]
        base = f"{scope}/{q['qid']}"
        qcard = card(q)
        notes = store.notes_prompt(q["qid"])
        note = getattr(self.ctx, "note_stage", None) or (lambda *_: None)
        note(q, "scout")
        res = runner.run(self._spec(f"{base}/scout", "scout", "scout.md", {"question": qcard, "proposer_notes": notes},
                                    check=lambda t: parse_scout(t) is not None, meta={"qid": q["qid"]}))
        if res is None:
            return None
        scout = parse_scout(answer_text(res)) if res.get("usable") else None
        check_claims = bool(lp.get("check_claims", True))
        expl: Dict[str, Any] = {"qid": q["qid"], "type": q.get("type") or "",
                                "scout": dict(scout or {}, task=res["task_id"], problem=res.get("problem")),
                                "explorers": [], "skipped_exploration": False, "scout_missing": scout is None,
                                "checks_on": check_claims}
        skip = bool(scout) and scout["verdict"] in lp.get("skip_exploration_if", ["ANSWERED"])
        if skip:
            expl["skipped_exploration"] = True
        else:
            prev = self.previous_attempts(q) if lp.get("explorer_sees_previous_attempts", True) else \
                "Not shown."
            mode = self.mode(q)
            note(q, "probe" if mode == "ramulus" else "explore")
            data = data_note(cfg)

            def explorer_specs(names: List[str]) -> List[TaskSpec]:
                return [self._spec(f"{base}/explore-{name}", "explorer", f"{name}.md",
                                   {"question": qcard, "scout_report": scout_brief(scout), "previous_attempts": prev,
                                    "data_note": data, "proposer_notes": notes},
                                   check=lambda t: parse_explorer(t) is not None, meta={"qid": q["qid"], "explorer": name},
                                   salvage=salvage_report)
                        for name in names]
            specs = explorer_specs(lp["explorers"] if mode != "ramulus" else [])
            prow = None
            if mode == "explorer":
                results = runner.run_many(specs)
            elif mode == "ramulus":
                results = {}
                prow = probe.run_probe(self, q, scout, prev, notes)
                if prow is None:
                    return None
                if prow.get("problem") in probe.SETUP_ENDS and inner.settings(cfg).get("setup_fallback"):
                    note(q, "explore")
                    specs = explorer_specs(lp["explorers"])
                    results = runner.run_many(specs)
                    prow = dict(prow, inner=dict(prow.get("inner") or {}, fallback=list(lp["explorers"])))
            else:
                both = parallel(runner, lambda f: f(), [lambda: runner.run_many(specs),
                                                        lambda: probe.run_probe(self, q, scout, prev, notes)], workers=2)
                results, prow = both.get(0), both.get(1)
                if results is None or prow is None:
                    return None
            if any(results.get(s.task_id) is None for s in specs):
                return None
            for s in specs:
                r = results[s.task_id]
                e = parse_explorer(answer_text(r)) if r.get("usable") else None
                row = dict(e or {}, name=s.meta["explorer"], task=r["task_id"], problem=r.get("problem"),
                           violations=r.get("violations", []), seconds=r.get("seconds"),
                           stop_rule=r.get("stop_rule"), limit_minutes=r.get("limit_minutes"),
                           stuck_minutes=r.get("stuck_minutes"))
                if e and r.get("salvaged"):
                    row.update(salvaged=True, salvage_reason=r.get("salvage_reason"))
                expl["explorers"].append(row)
            if prow is not None:
                expl["explorers"].append(prow)
            if check_claims:
                if any(e.get("outcome") in CLAIMS for e in expl["explorers"]):
                    note(q, "check")
                checks = []
                for e in expl["explorers"]:
                    if e.get("outcome") in CLAIMS:
                        checks.append((e, probe.with_evidence(self._spec(
                            f"{base}/check-{e['name']}", "checker", "checker.md",
                            {"question": qcard, "claim_outcome": e["outcome"],
                             "claim_answer": e.get("answer") or "(none stated)", "claim_summary": e.get("summary", ""),
                             "claim_evidence": e.get("evidence") or "(none given)"},
                            check=lambda t: parse_check(t) is not None, meta={"qid": q["qid"], "explorer": e["name"]}),
                            self.ctx_dir(), e)))
                results = runner.run_many([s for _, s in checks])
                if any(results.get(s.task_id) is None for _, s in checks):
                    return None
                for e, s in checks:
                    r = results[s.task_id]
                    c = parse_check(answer_text(r)) if r.get("usable") else None
                    e["check"] = c["check"] if c else None
                    e["check_reason"] = c["reason"] if c else ""
                    e["check_task"] = r["task_id"]
                if not self.audit(q, expl, qcard, base, note):
                    return None
        expl["status"] = status(expl, check_claims)
        expl["complete"] = True
        expl["explored_at"] = now_iso()
        write_json(path, expl)
        return expl

    def audit(self, q: Dict[str, Any], expl: Dict[str, Any], qcard: str, base: str, note) -> bool:
        cfg, runner = self.ctx.cfg, self.ctx.runner
        due = [e for e in expl["explorers"] if e.get("outcome") == "SETTLED" and e.get("check") == "CONFIRMED"]
        if not due:
            return True
        if q.get("type") == "E" or not config.loop_switch(cfg, "second_check"):
            for e in due:
                e.update(audit=None, audit_reason="", audit_skip="empirical" if q.get("type") == "E" else "off")
            return True
        note(q, "audit")
        specs = [(e, probe.with_evidence(self._spec(
                     f"{base}/audit-{e['name']}", "checker", "auditor.md",
                     {"question": qcard, "claim_answer": e.get("answer") or "(none stated)",
                      "claim_summary": e.get("summary", ""), "claim_evidence": e.get("evidence") or "(none given)"},
                     check=lambda t: parse_audit(t) is not None, meta={"qid": q["qid"], "explorer": e["name"]},
                     kind="auditor"), self.ctx_dir(), e))
                 for e in due]
        results = runner.run_many([s for _, s in specs])
        if any(results.get(s.task_id) is None for _, s in specs):
            return False
        for e, s in specs:
            r = results[s.task_id]
            a = parse_audit(answer_text(r)) if r.get("usable") else None
            e.update(audit=a["audit"] if a else None, audit_reason=a["reason"] if a else "",
                     audit_skip=None if a else "failed", audit_task=r["task_id"])
        return True


def record_gaps(expl: Optional[Dict[str, Any]]) -> List[str]:
    if not expl:
        return ["scout", "exploration"]
    gaps = []
    if not (expl.get("scout") or {}).get("verdict"):
        gaps.append("scout")
    if not expl.get("skipped_exploration") and not any(e.get("outcome") for e in expl.get("explorers", [])):
        gaps.append("exploration")
    return gaps
