"""Human-readable descriptions of exploration rows produced by the inner loop."""
from __future__ import annotations

import re
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from .util import read_json

END_LABELS = {
    "closed": "campaign closed",
    "budget": "task budget reached",
    "stopped_by_user": "stopped by operator",
    "stuck": "stuck",
    "root_failed": "root exited repeatedly",
    "setup_failed": "setup failed",
    "setup_blocked": "setup blocked by capacity",
}
FIDELITY_LABELS = {
    "same": "same as original question",
    "narrower": "narrower than original question",
    "broader": "broader than original question",
    "different": "different from original question",
}
OUTCOME_LABELS = {
    "SETTLED": "settled",
    "CONJECTURE_ONLY": "conjecture only",
    "KNOWN": "already known in literature",
    "PARTIAL": "partial progress",
    "NO_PROGRESS": "no progress",
}
KIND_COUNT_LABELS = (
    ("selector", "route selection"),
    ("construction", "construction"),
    ("repair", "repair"),
    ("salvage", "salvage"),
    ("check", "check"),
)
KIND_LABELS = dict(KIND_COUNT_LABELS, setup="setup")
STATEMENT_FILE = "problem-statement.md"
SETUP_ENDS = ("setup_failed", "setup_blocked")
BLIND_DIR = "Campaign directory is recorded in key_DO_NOT_SHARE.json and omitted here to keep the review blind."


def duration_text(seconds: Any) -> str:
    s = int(round(float(seconds or 0)))
    if s < 60:
        return f"{s}s"
    m = s // 60
    return f"{m}m" if m < 60 else f"{m // 60}h {m % 60}m"


def has_inner(e: Dict[str, Any]) -> bool:
    return isinstance(e.get("inner"), dict)


def what(e: Dict[str, Any]) -> str:
    return "expansion" if (e.get("inner") or {}).get("kind") == "expand" else "inner probe"


def campaign_dir(d: Dict[str, Any]) -> Optional[str]:
    if d.get("campaign_dir"):
        return str(d["campaign_dir"])
    return f"{d['probe_dir']}/campaign" if d.get("probe_dir") else None


def downgrade_text(reason: Optional[str]) -> str:
    reason = (reason or "").strip()
    if reason == "no supporting node was named":
        return "the report did not name any supporting node"
    m = re.fullmatch(r"node (\S+) does not carry a result that the campaign accepted", reason)
    if m:
        return (f"supporting node {m.group(1)} does not carry an accepted campaign result "
                "(an accepted result is a proof or refutation judged CREDIBLE by an independent check "
                "and recorded by the engine)")
    return reason or "reason not recorded"


def _nodes(run_dir: Optional[Path], d: Dict[str, Any]) -> Dict[str, Dict[str, Any]]:
    if run_dir is None or not d.get("probe_dir"):
        return {}
    st = read_json(Path(run_dir) / d["probe_dir"] / "probe.json", {}) or {}
    return {x["node_id"]: x for x in st.get("nodes") or [] if isinstance(x, dict) and x.get("node_id")}


def node_files(run_dir: Optional[Path], d: Dict[str, Any]) -> List[Tuple[str, str]]:
    nodes = _nodes(run_dir, d)
    out = []
    camp = campaign_dir(d)
    for n in d.get("supporting_nodes") or []:
        c = (nodes.get(n) or {}).get("accepted_construction") or {}
        name = Path(c["path"]).name if c.get("path") else None
        if d.get("evidence_dir"):
            where = f"{d['evidence_dir']}/{n}/" + (name or "")
        elif c.get("path") and camp:
            where = f"{camp}/{c['path']}"
        else:
            where = f"{camp}/artifacts/{n}/" if camp else "not found"
        out.append((n, where))
    return out


def _cost(d: Dict[str, Any]) -> Tuple[float, float]:
    return float(d.get("usage_usd") or 0.0), float(d.get("report_usd") or 0.0)


def lines(e: Dict[str, Any], run_dir: Optional[Path] = None, *, blind: bool = False) -> List[str]:
    d = e.get("inner") or {}
    w = what(e)
    eng = d.get("engine") or {}
    head = (f"This entry is an {w}: the program handed this question to the Ramulus engine "
            f"(version {eng.get('version') or 'not recorded'}"
            + (", non-bundled engine" if eng.get("vendored") is False else "")
            + ") to run a multi-agent campaign, and a separate reporting agent wrote the report "
            "from the campaign files without doing independent research.")
    out = [head]
    usd_engine, usd_report = _cost(d)
    c = d.get("counts") or {}
    end = END_LABELS.get(d.get("end_reason") or "", d.get("end_reason") or "not recorded")
    if e.get("problem") in SETUP_ENDS:
        out.append(f"Problem setup did not succeed ({end}): drafted {int(d.get('drafts') or c.get('setup_jobs') or 0)} "
                   f"pack(s), no research run; duration {duration_text(e.get('seconds'))} (active runner time only), "
                   f"cost ~${usd_engine:.2f}.")
        if d.get("fallback"):
            out.append("inner.setup_fallback is enabled: the question was then handed to single explorer(s) ("
                       + ", ".join(d["fallback"]) + "), whose report appears as another entry in this question's record.")
        if not blind and campaign_dir(d):
            out.append(f"Campaign directory: {campaign_dir(d)}; {w} record: {d.get('probe_dir')}/probe.json.")
        elif blind:
            out.append(BLIND_DIR)
        return out
    by = c.get("by_kind") or {}
    kinds = ", ".join(f"{label} {int(by[k])}" for k, label in KIND_COUNT_LABELS if by.get(k))
    out.append(f"Research tasks: {int(c.get('research_exits') or 0)}" + (f" ({kinds})" if kinds else "")
               + f"; duration {duration_text(e.get('seconds'))} (active runner time only); "
               f"cost ~${usd_engine + usd_report:.2f} (engine ${usd_engine:.2f}, report task ${usd_report:.2f}); "
               f"end reason: {end}"
               + ("" if d.get("end_reason") == "closed" else
                  f", campaign {'closed' if d.get('closed') else 'not closed'}")
               + f"; accepted campaign results: {len(d.get('accepted_nodes') or [])}.")
    if d.get("reporter_missing"):
        oc = e.get("outcome")
        out.append("The reporting task did not produce a usable report: this entry was assembled from the "
                   f"campaign records, with outcome set from accepted campaign results to {oc} "
                   f"({OUTCOME_LABELS.get(oc, oc)}).")
    else:
        fid = d.get("pack_fidelity") or ""
        note = str(d.get("pack_note") or "").strip()
        out.append(f"Problem-pack fidelity to original question (reporter's assessment): "
                   f"{FIDELITY_LABELS.get(fid, fid or 'not stated')}."
                   + (f" Reporter note: {note}" if note else ""))
    if d.get("statement_baseline"):
        real = [b for b in d.get("baselines") or [] if b != STATEMENT_FILE]
        out.append("Baselines: problem statement only (no literature; the only baseline document given to the "
                   "engine was the problem statement itself, which contains no results)." if not real else
                   "Baseline documents given to the engine (treated as established material): "
                   + ", ".join(real) + ", plus the problem statement itself (which contains no results).")
    elif d.get("baselines"):
        out.append("Baseline documents given to the engine (treated as established material): "
                   + ", ".join(d["baselines"]) + ".")
    for warn in d.get("warnings") or []:
        if isinstance(warn, dict) and warn.get("kind") == "bounds_from_statement":
            out.append("Note: problem setup cited the problem statement as the source for starting bound(s) "
                       + ", ".join(str(x) for x in warn.get("bounds") or [])
                       + "; the statement proves nothing, so these bounds are not established results "
                       "(recorded without triggering a redraft).")
    sb = d.get("stuck_by")
    if isinstance(sb, dict) and sb.get("rule") == "fruitless_job_exits":
        out.append(f"Stuck reason: the {KIND_LABELS.get(sb.get('kind'), sb.get('kind'))} task for node "
                   f"{sb.get('target')} exited {sb.get('exits')} times in a row without submitting a result "
                   "(inner.fruitless_job_exits)"
                   + (f"; last log: {sb['last_log']}" if sb.get("last_log") and not blind else "") + ".")
    files = node_files(run_dir, d)
    if files:
        if blind:
            out.append("Supporting nodes: " + ", ".join(n for n, _ in files) + ".")
        else:
            out.append("Supporting nodes and files: " + "; ".join(f"{n} ({where})" for n, where in files) + ".")
    elif not d.get("reporter_missing"):
        out.append("No supporting nodes were named by the reporter.")
    if d.get("downgraded_from"):
        orig = d["downgraded_from"]
        out.append(f"Downgraded reporter's {orig} ({OUTCOME_LABELS.get(orig, orig)}) to PARTIAL (partial progress); "
                   f"reason: {downgrade_text(d.get('downgrade_reason'))}.")
    elif d.get("not_downgraded_reason"):
        oc = e.get("outcome")
        out.append(f"Reporter claimed {oc} ({OUTCOME_LABELS.get(oc, oc)}), but "
                   f"{downgrade_text(d['not_downgraded_reason'])}; inner.require_accepted is false, "
                   "so the reporter's outcome was kept without downgrade.")
    elif not d.get("reporter_missing"):
        out.append("The reporter's outcome was not downgraded.")
    if blind:
        out.append(BLIND_DIR)
    elif campaign_dir(d):
        out.append(f"Campaign directory: {campaign_dir(d)}; {w} records: {d.get('probe_dir')}/probe.json and "
                   f"{d.get('probe_dir')}/digest.md"
                   + (f"; verification evidence: {d['evidence_dir']}" if d.get("evidence_dir") else "") + ".")
    return out


def short(e: Dict[str, Any]) -> str:
    d = e.get("inner") or {}
    c = d.get("counts") or {}
    usd_engine, usd_report = _cost(d)
    end = END_LABELS.get(d.get("end_reason") or "", d.get("end_reason") or "not recorded")
    fid = d.get("pack_fidelity") or ""
    sup = ", ".join(d.get("supporting_nodes") or []) or "none"
    return (f"{what(e)}, {int(c.get('research_exits') or 0)} research tasks, duration {duration_text(e.get('seconds'))}, "
            f"cost ~${usd_engine + usd_report:.2f}, end reason: {end}; pack fidelity (reporter's assessment): "
            f"{FIDELITY_LABELS.get(fid, fid or 'not stated')}; supporting nodes: {sup}; "
            + (f"downgraded {d['downgraded_from']} to PARTIAL" if d.get("downgraded_from") else
               "kept without downgrade per config (supporting node not accepted by campaign)"
               if d.get("not_downgraded_reason") else "not downgraded")
            + (f"; campaign dir: {campaign_dir(d)}" if campaign_dir(d) else ""))
