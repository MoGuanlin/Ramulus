"""Read the state of an engine campaign from its files."""
from __future__ import annotations

import json
import re
import shutil
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from . import inner
from .inner import CONSTRUCTION_KINDS

KIND_GROUP = {"selector": "selector", "construction": "construction", "repair": "repair", "salvage": "salvage",
              "check": "check"}
EVIDENCE_MAX_CHARS = 300_000
EVIDENCE_HEAD = ("[This evidence was assembled by a program from the files of a multi-agent proof-search campaign. "
                 "The files are also in your working directory, under evidence/.]")
RESULT_VERDICTS = ("PROVED", "REFUTED")
REVIEW_RESULTS = ("ADVANCED", "STALLED")
TRIAL_RESULTS = ("MET", "NOT_MET", "UNRESOLVED")


def _scalar(value: str) -> Any:
    if value in ("null", "[]", "true", "false") or value.startswith('"'):
        try:
            return json.loads(value)
        except ValueError:
            return value
    if value.startswith("'") and value.endswith("'") and len(value) >= 2:
        return value[1:-1].replace("''", "'")
    return value


def front_matter(text: str) -> Tuple[Dict[str, Any], str]:
    m = re.match(r"\A---\n(.*?)\n---\n(.*)\Z", text, re.S)
    if not m:
        return {}, text
    meta: Dict[str, Any] = {}
    current, item = None, None
    for line in m.group(1).splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        km = re.fullmatch(r"([a-z_]+):(?: (.*))?", line)
        if km:
            key, value = km.groups()
            meta[key] = [] if value is None else _scalar(value)
            current, item = meta[key], None
            continue
        if line.startswith("  - ") and isinstance(current, list):
            sub = re.fullmatch(r"([a-z_]+): (.*)", line[4:])
            item = {sub[1]: _scalar(sub[2])} if sub else _scalar(line[4:])
            current.append(item)
            continue
        sub = re.fullmatch(r"    ([a-z_]+): (.*)", line)
        if sub and isinstance(item, dict):
            item[sub[1]] = _scalar(sub[2])
    return meta, m.group(2)


def section(body: str, heading: str) -> str:
    m = re.search(r"^## " + re.escape(heading) + r"[ \t]*\n(.*?)(?=^## |\Z)", body, re.S | re.M)
    return m.group(1).strip() if m else ""


def node_cards(camp: Path) -> Dict[str, Dict[str, Any]]:
    out = {}
    for p in sorted((Path(camp) / "exploration_tree" / "nodes").glob("N*.md")):
        try:
            text = p.read_text(encoding="utf-8")
        except OSError:
            continue
        meta, body = front_matter(text)
        out[p.stem] = {"meta": meta, "claim": section(body, "Precise bounded claim"),
                       "path": f"exploration_tree/nodes/{p.name}"}
    return out


def report_json(camp: Path, rel: Optional[str]) -> Dict[str, Any]:
    if not rel:
        return {}
    try:
        txt = (Path(camp) / rel).read_text(encoding="utf-8")
    except OSError:
        return {}
    m = re.search(r"```json\s*(\{.*?\})\s*```", txt, re.S)
    if not m:
        return {}
    try:
        return json.loads(m.group(1))
    except ValueError:
        return {}


def applied_selector_job(jobs: Dict[str, Dict[str, Any]], target: Optional[str], e: Dict[str, Any],
                         used: set) -> Optional[str]:
    cands = [j for j in jobs.values() if j.get("kind") == "selector" and j.get("target") == target
             and j["job_id"] not in used and (j.get("result") or {}).get("applied")
             and (j.get("submission") or {}).get("decision") == e.get("decision")
             and (j.get("processed_at") or "") <= e.get("at", "")]
    cands.sort(key=lambda j: (j.get("processed_at") or "", j["job_id"]))
    if cands:
        used.add(cands[0]["job_id"])
        return cands[0]["job_id"]
    j = jobs.get(e.get("job_id"), {})
    if j.get("kind") == "selector" and j.get("target") == target and e.get("job_id") not in used:
        used.add(e["job_id"])
        return e["job_id"]
    return None


def _strs(x: Any) -> List[str]:
    if isinstance(x, list):
        return [str(v) for v in x if str(v).strip()]
    return [str(x)] if x not in (None, "") else []


def replay(camp: Path) -> Dict[str, Any]:
    camp = Path(camp)
    J = inner.journal(camp)
    jobs = inner.job_map(camp)
    cards = node_cards(camp)
    pack = (inner.pack_for_review(camp) or {}).get("pack") or {}
    comparison = {b.get("name"): b.get("comparison", "fraction") for b in pack.get("bounds") or [] if isinstance(b, dict)}
    created = {"N0000"} | set(cards)
    selects: Dict[str, List[Dict[str, Any]]] = {}
    moves: List[Dict[str, Any]] = []
    closure = None
    used: set = set()
    for e in J:
        ev = e.get("event")
        if ev == "selector_report_applied":
            for n in e.get("nodes_created") or []:
                created.add(n)
            tgt = (e.get("result") or {}).get("target") or e.get("target")
            sj = applied_selector_job(jobs, tgt, e, used)
            selects.setdefault(str(tgt), []).append({"job_id": sj, "at": e.get("at")})
        elif ev == "check_recorded":
            for b in (e.get("result") or {}).get("bounds") or []:
                if isinstance(b, dict):
                    moves.append({"node_id": e.get("node_id"), "name": b.get("name"), "value": b.get("value"),
                                  "recorded": bool(b.get("recorded")), "reason": b.get("reason"), "at": e.get("at"),
                                  "comparison": comparison.get(b.get("name"), "fraction")})
        elif ev == "bound_recorded":
            moves.append({"node_id": e.get("node_id"), "name": e.get("name"), "value": e.get("value"), "recorded": True,
                          "reason": None, "at": e.get("at"), "comparison": comparison.get(e.get("name"), "fraction")})
        elif ev == "campaign_closed":
            closure = e
    nodes: List[Dict[str, Any]] = []
    named_gaps, partials, salvages = [], [], []
    for n in sorted(created):
        card = cards.get(n, {"meta": {}, "claim": "", "path": f"exploration_tree/nodes/{n}.md"})
        fm = card["meta"]
        cons = []
        for j in sorted(jobs.values(), key=lambda j: j["job_id"]):
            if j.get("kind") in CONSTRUCTION_KINDS and j.get("target") == n and j.get("submission"):
                sub = j["submission"]
                cons.append({"job_id": j["job_id"], "kind": sub.get("revision_kind") or j.get("kind"),
                             "revision": j.get("revision"), "proposed_verdict": sub.get("proposed_verdict"),
                             "summary": sub.get("summary") or "", "path": sub.get("revision_path") or j.get("deliverable"),
                             "evidence_paths": _strs(sub.get("evidence_paths")),
                             "recorded": j.get("state") == "processed", "state": j.get("state")})
        checks = []
        for j in sorted(jobs.values(), key=lambda j: j["job_id"]):
            if j.get("kind") == "check" and j.get("target") == n and j.get("submission"):
                sub = j["submission"]
                checks.append({"job_id": j["job_id"], "revision": j.get("revision"),
                               "recommendation": sub.get("recommendation"),
                               "accepted_conclusions": _strs(sub.get("accepted_conclusions")),
                               "remaining_obligations": _strs(sub.get("remaining_obligations")),
                               "objections": _strs(sub.get("objections")),
                               "path": sub.get("report_path") or j.get("deliverable"),
                               "recorded": j.get("state") == "processed", "state": j.get("state")})
        sel = []
        for s in selects.get(n, []):
            sj = jobs.get(s["job_id"], {}) if s["job_id"] else {}
            rp = (sj.get("submission") or {}).get("report_path") or sj.get("deliverable")
            rj = report_json(camp, rp)
            for cr in rj.get("control_recommendations", []) or []:
                if isinstance(cr, dict) and cr.get("node_id") == n:
                    sel.append({"selector_id": sj.get("selector_id"), "job_id": s["job_id"], "decision": cr.get("decision"),
                                "termination_kind": cr.get("termination_kind"), "missing_link": cr.get("missing_link"),
                                "rationale": cr.get("rationale") or "", "report": rp,
                                "selection_mode": sj.get("selection_mode"), "route_position": sj.get("route_position"),
                                "review_result": cr.get("review_result"), "trial_condition": cr.get("trial_condition"),
                                "trial_result": cr.get("trial_result")})
        accepted_rev = None
        for c in checks:
            if c["recommendation"] == "CREDIBLE" and c["recorded"]:
                if accepted_rev is None or (c["revision"] or 0) >= accepted_rev:
                    accepted_rev = c["revision"] or 0
        accepted_construction = None
        if accepted_rev is not None:
            same = [c for c in cons if (c["revision"] or 0) == accepted_rev]
            accepted_construction = same[-1] if same else None
        accepted_check = None
        if accepted_rev is not None:
            same = [c for c in checks if (c["revision"] or 0) == accepted_rev and c["recommendation"] == "CREDIBLE"
                    and c["recorded"]]
            accepted_check = same[-1] if same else None
        verdict, cred = fm.get("mathematical_verdict"), fm.get("credibility")
        node = {"node_id": n, "parent_id": fm.get("parent_id"), "claim": card["claim"], "card": card["path"],
                "claim_key": fm.get("claim_key"), "route_key": fm.get("route_key"),
                "research_direction": fm.get("research_direction"), "status": fm.get("status"),
                "decision": fm.get("decision"), "termination_kind": fm.get("termination_kind"),
                "mathematical_verdict": verdict, "credibility": cred,
                "accepted": (n != "N0000" and not fm.get("root_contract_exception") and cred == "CREDIBLE"
                             and verdict in RESULT_VERDICTS),
                "constructions": cons, "checks": checks, "selectors": sel,
                "accepted_construction": accepted_construction, "accepted_check": accepted_check}
        nodes.append(node)
        gap = [s for s in sel if s["decision"] == "TERMINATE" and s["termination_kind"] == "EXHAUSTED" and s["missing_link"]]
        if gap:
            named_gaps.append(n)
        last_check = checks[-1] if checks else None
        if n != "N0000" and last_check and last_check["recommendation"] == "CREDIBLE" and last_check["accepted_conclusions"]:
            partials.append(n)
        if cons and cons[-1]["kind"] == "salvage" and last_check and last_check["recommendation"] == "CREDIBLE":
            salvages.append(n)
    if closure and str(closure.get("closure_statement", "")).lower().startswith("refut"):
        status = "REFUTED"
    elif closure:
        status = "SOLVED"
    elif named_gaps:
        status = "GAP"
    elif partials:
        status = "PARTIAL"
    else:
        status = "NONE"
    cj = inner.campaign_json(camp)
    current = {}
    try:
        current = json.loads((camp / ".ramulus" / "bounds.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        current = {}
    bounds = []
    for b in pack.get("bounds") or []:
        if not isinstance(b, dict):
            continue
        name = b.get("name")
        cur = current.get(name) if isinstance(current, dict) else None
        bounds.append({"name": name, "better": b.get("better"), "comparison": b.get("comparison", "fraction"),
                       "initial": b.get("initial"), "initial_statement": b.get("initial_statement"),
                       "current": (cur or {}).get("value", b.get("initial")),
                       "current_node": (cur or {}).get("node_id"),
                       "moves": [m for m in moves if m["name"] == name]})
    frontier = [x["node_id"] for x in nodes if x["node_id"] != "N0000" and x["status"] == "OPEN"]
    unchecked = []
    for x in nodes:
        for c in x["constructions"]:
            if not any(k["revision"] == c["revision"] for k in x["checks"]):
                unchecked.append({"node_id": x["node_id"], "job_id": c["job_id"], "revision": c["revision"],
                                  "proposed_verdict": c["proposed_verdict"], "path": c["path"]})
    return {"nodes": nodes, "accepted_nodes": [x["node_id"] for x in nodes if x["accepted"]],
            "named_gap_nodes": named_gaps, "partial_nodes": partials, "credible_salvages": salvages,
            "campaign_status": status, "closed": bool(cj.get("closed")),
            "closure": ({"node_id": cj.get("closure_node") or (closure or {}).get("node_id"),
                         "statement": cj.get("closure_statement") or (closure or {}).get("closure_statement"),
                         "at": (closure or {}).get("at")} if cj.get("closed") or closure else None),
            "bounds": bounds, "bound_moves": moves, "frontier": frontier, "unchecked": unchecked,
            "journal_lines": len(J), "pack": pack}


def node_by_id(rec: Dict[str, Any], n: str) -> Optional[Dict[str, Any]]:
    for x in rec["nodes"]:
        if x["node_id"] == n:
            return x
    return None


def _c(path: Optional[str]) -> str:
    return f"campaign/{path}" if path else "(no file recorded)"


def _list(items: List[str], indent: str = "  ") -> List[str]:
    return [f"{indent}- {x}" for x in items] if items else [f"{indent}- none"]


def pack_lines(pack: Dict[str, Any], notes: str) -> List[str]:
    out = [f"Title: {pack.get('title') or '(none)'}",
           f"Objective: {pack.get('objective') or '(stated in the pack slots: campaign/.ramulus/pack/slots/)'}",
           "Closure statements:"]
    for s in pack.get("closure_statements") or []:
        if isinstance(s, dict):
            out.append(f"- {s.get('id')}: {s.get('summary')}")
    bounds = [b for b in pack.get("bounds") or [] if isinstance(b, dict)]
    out.append("Named bounds and their starting values:" if bounds else "Named bounds: none.")
    for b in bounds:
        out.append(f"- {b.get('name')} (better: {b.get('better')}; comparison: {b.get('comparison', 'fraction')}): "
                   f"starts at {b.get('initial')}" + (f" ({b.get('initial_statement')})" if b.get("initial_statement") else ""))
    dirs = [d for d in pack.get("research_directions") or [] if isinstance(d, dict)]
    if dirs:
        out.append("Research directions:")
        for d in dirs:
            rest = " ".join(str(d.get(k)) for k in ("description", "summary") if d.get(k))
            out.append(f"- {d.get('label')}" + (f": {rest}" if rest else ""))
    defs = pack.get("definitions")
    if defs:
        out.append("Definitions:")
        if isinstance(defs, list):
            out += [f"- {json.dumps(x, ensure_ascii=False) if not isinstance(x, str) else x}" for x in defs]
        else:
            out.append(str(defs))
    if pack.get("known_implications"):
        out.append("Known implications:")
        out += [f"- {x}" for x in pack["known_implications"]]
    out += ["", "The setup agent's notes (NOTES.md, verbatim):", "", (notes or "").strip() or "(empty)"]
    return out


def _in_a_row(counts: Dict[str, Any]) -> int:
    return int(counts.get("restarts_in_a_row") or counts.get("root_restarts") or 0)


def review_counts(nodes: List[Dict[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {"reviews": 0, "trials": 0, **{k: 0 for k in REVIEW_RESULTS + TRIAL_RESULTS}}
    for x in nodes or []:
        for s in x.get("selectors") or []:
            if s.get("selection_mode") == "REVIEW":
                out["reviews"] += 1
                if s.get("review_result") in REVIEW_RESULTS:
                    out[s["review_result"]] += 1
            elif s.get("selection_mode") == "FOLLOW_UP":
                out["trials"] += 1
                if s.get("trial_result") in TRIAL_RESULTS:
                    out[s["trial_result"]] += 1
    return out


def review_line(nodes: List[Dict[str, Any]]) -> Optional[str]:
    c = review_counts(nodes)
    if not c["reviews"] and not c["trials"]:
        return None
    return (f"Route reviews: {c['reviews']} (ADVANCED {c['ADVANCED']}, STALLED {c['STALLED']}); trial conditions checked: "
            f"{c['trials']} (MET {c['MET']}, NOT_MET {c['NOT_MET']}, UNRESOLVED {c['UNRESOLVED']}).")


def review_part(s: Dict[str, Any]) -> str:
    mode = s.get("selection_mode")
    if mode == "REVIEW":
        out = f"; route review at position {s.get('route_position')}: {s.get('review_result') or 'not recorded'}"
        if s.get("trial_condition") is not None:
            out += f"; trial condition set: {s['trial_condition']}"
        return out
    if mode == "FOLLOW_UP":
        return f"; check of the trial condition: {s.get('trial_result') or 'not recorded'}"
    return ""


def end_text_en(reason: Optional[str], budget: Optional[int], stuck_m: Optional[float], restarts: int,
                stuck_by: Optional[Dict[str, Any]] = None) -> str:
    if reason == "stuck" and isinstance(stuck_by, dict) and stuck_by.get("rule") == "fruitless_job_exits":
        return (f"was stopped because one of its tasks (the {stuck_by.get('kind')} task of node {stuck_by.get('target')}) "
                f"ended {stuck_by.get('exits')} times in a row without submitting a result")
    if reason == "closed":
        return "ended because its closure criterion was met: the campaign closed itself"
    if reason == "budget":
        return f"ended because its budget of {budget} research tasks was used up"
    if reason == "stopped_by_user":
        return "was stopped by its operator"
    if reason == "stuck":
        return f"was stopped because it showed no activity for {stuck_m:g} minutes" if stuck_m is not None else \
            "was stopped because it showed no activity for a long time"
    if reason == "root_failed":
        return f"ended because its coordinator stopped {restarts} times in a row without any task finishing"
    return f"ended ({reason or 'reason not recorded'})"


def digest(rec: Dict[str, Any], *, notes: str, counts: Dict[str, Any], end_reason: Optional[str],
           budget: Optional[int], stuck_m: Optional[float], stuck_by: Optional[Dict[str, Any]] = None) -> str:
    by = counts.get("by_kind") or {}
    out = ["# Digest of the campaign", "",
           "Written by a program from the campaign's records. Paths are given as campaign/<path>: the campaign folder "
           "is campaign/ next to this file, and campaign/ in the reporting agent's working directory.", "",
           "## The problem statement the campaign worked on", ""]
    out += pack_lines(rec.get("pack") or {}, notes)
    closed = rec.get("closure")
    out += ["", "## This run", "",
            f"Research tasks: {counts.get('research_exits', 0)} (route selections {by.get('selector', 0)}, "
            f"constructions {by.get('construction', 0)}, repairs {by.get('repair', 0)}, salvages {by.get('salvage', 0)}, "
            f"independent checks {by.get('check', 0)})."]
    review = review_line(rec["nodes"])
    if review:
        out.append(review)
    out += ["The campaign " + end_text_en(end_reason, budget, stuck_m, _in_a_row(counts), stuck_by) + ".",
            ("Closed: yes, by node " + str(closed.get("node_id")) + " with the closure statement "
             + str(closed.get("statement")).rstrip(". ") + ".") if rec.get("closed") and closed else
            "Closed: no; none of its closure statements was met.", "",
            "## Nodes", ""]
    for x in rec["nodes"]:
        head = f"### {x['node_id']}" + (" (the root question)" if x["node_id"] == "N0000" else f" (parent {x['parent_id']})")
        out += [head, ""]
        if x["node_id"] != "N0000":
            out += [f"Claim ({_c(x['card'])}):", "", x["claim"] or "(no claim text found)", ""]
        state = (f"Status: {x['status']}; decision: {x['decision'] or 'none'}"
                 + (f" ({x['termination_kind']})" if x.get("termination_kind") else "")
                 + f"; verdict: {x['mathematical_verdict'] or 'none'}; credibility: {x['credibility'] or 'none'}"
                 + (f"; route {x['route_key']}" if x.get("route_key") else "")
                 + (f"; direction {x['research_direction']}" if x.get("research_direction") else "") + ".")
        if x["accepted"]:
            state += " ACCEPTED BY THE CAMPAIGN."
        out.append(state)
        if x["constructions"]:
            out.append("Constructions:")
            for c in x["constructions"]:
                out.append(f"- revision {c['revision']} ({c['kind']}, job {c['job_id']}): proposed verdict "
                           f"{c['proposed_verdict']}; {'recorded by the engine' if c['recorded'] else 'not yet recorded'}; "
                           f"file {_c(c['path'])}.")
                if c["summary"]:
                    out.append(f"  Summary: {c['summary']}")
        if x["checks"]:
            out.append("Independent checks:")
            for c in x["checks"]:
                out.append(f"- of revision {c['revision']} (job {c['job_id']}): {c['recommendation']}; "
                           f"{'recorded by the engine' if c['recorded'] else 'not yet recorded'}; file {_c(c['path'])}.")
                out.append("  Accepted conclusions:")
                out += _list(c["accepted_conclusions"], "    ")
                out.append("  Remaining obligations:")
                out += _list(c["remaining_obligations"], "    ")
                if c["objections"]:
                    out.append("  Objections:")
                    out += _list(c["objections"], "    ")
        if x["selectors"]:
            out.append("Route selection:")
            for s in x["selectors"]:
                out.append(f"- {s['selector_id'] or s['job_id']}: {s['decision']}"
                           + (f" ({s['termination_kind']})" if s.get("termination_kind") else "")
                           + (f"; missing link named: {s['missing_link']}" if s.get("missing_link") else "")
                           + review_part(s)
                           + (f"; reasons: {s['rationale']}" if s.get("rationale") else "")
                           + f"; report {_c(s['report'])}.")
        out.append("")
    out += ["## Changes of the named bounds", ""]
    if rec.get("bound_moves"):
        for m in rec["bound_moves"]:
            out.append(f"- {m['name']} = {m['value']} (node {m['node_id']})"
                       + ("" if m["recorded"] else f"; not recorded: {m.get('reason') or 'no reason given'}")
                       + ("" if m.get("comparison") == "fraction" else "; this bound has no declared order"))
    else:
        out.append("- none")
    out += ["", "## Open nodes", ""]
    if rec.get("frontier"):
        for n in rec["frontier"]:
            x = node_by_id(rec, n) or {}
            out.append(f"- {n}: {x.get('claim') or '(no claim text found)'}")
    else:
        out.append("- none")
    out += ["", "## Constructions submitted but not checked", ""]
    if rec.get("unchecked"):
        for u in rec["unchecked"]:
            out.append(f"- {u['node_id']} revision {u['revision']} (job {u['job_id']}): proposed verdict "
                       f"{u['proposed_verdict']}; file {_c(u['path'])}")
    else:
        out.append("- none")
    return "\n".join(out).rstrip() + "\n"


def summary_line(*, counts: Dict[str, Any], seconds: Optional[float], end_reason: Optional[str], closed: bool,
                 budget: Optional[int], stuck_m: Optional[float], nodes_opened: int, accepted: int, unchecked: int,
                 redrafts: int, approved_by_person: bool, models: Dict[str, str], efforts: Dict[str, str],
                 baselines: Optional[List[str]] = None, statement: bool = False,
                 statement_bounds: Optional[List[str]] = None, stuck_by: Optional[Dict[str, Any]] = None) -> str:
    from .explore import duration_en
    by = counts.get("by_kind") or {}
    n = int(counts.get("research_exits") or 0)
    a = int(by.get("selector", 0))
    b = int(by.get("construction", 0)) + int(by.get("repair", 0)) + int(by.get("salvage", 0))
    c = int(by.get("check", 0))
    out = [f"The campaign ran {n} research tasks ({a} route selections, {b} constructions or revisions, {c} independent "
           f"checks) in {duration_en(seconds or 0)} and "
           f"{end_text_en(end_reason, budget, stuck_m, _in_a_row(counts), stuck_by)}."]
    if not closed:
        out.append("The campaign did not close: none of its closure statements was met.")
    out.append(f"{nodes_opened} nodes were opened; {accepted} of them carry a result that the campaign's own check "
               "accepted (verdict PROVED or REFUTED, credibility CREDIBLE).")
    if unchecked:
        out.append(f"{unchecked} constructions were submitted but had not been checked when the campaign ended.")
    stops = int(counts.get("stuck_stops") or 0)
    if stops:
        out.append(f"{stops} tasks were stopped because they showed no activity.")
    if redrafts:
        out.append(f"The problem statement was drafted {redrafts + 1} times before it passed validation.")
    out.append("A person read and approved the problem statement." if approved_by_person else
               "The problem statement was approved automatically; no person read it.")
    if baselines:
        k = len(baselines)
        out.append(f"The campaign was given {k} baseline document{'s' if k > 1 else ''} (material it may take as "
                   f"established): {', '.join(baselines)}" + (", besides the statement of the question." if statement
                                                              else "."))
    elif statement:
        out.append("The campaign was given no literature as a baseline: its only baseline document is the statement of "
                   "the question itself, which contains no result.")
    pairs = {(models.get(r), efforts.get(r)) for r in models}
    if len(pairs) == 1:
        m, e = next(iter(pairs))
        out.append(f"Every role of the campaign ran on {m} at effort {e}.")
    else:
        out.append("The roles of the campaign ran on: " + "; ".join(f"{r} {models.get(r)} at effort {efforts.get(r)}"
                                                                   for r in sorted(models)) + ".")
    if statement_bounds:
        out.append(f"Note: the campaign took the starting bound(s) {', '.join(statement_bounds)} from the statement of the "
                   "question, which proves nothing; they are not established results.")
    return " ".join(out)


def make_evidence(camp: Path, dst: Path, rec: Dict[str, Any], supporting: List[str]) -> Path:
    camp, dst = Path(camp), Path(dst)
    if dst.exists():
        shutil.rmtree(dst)
    dst.mkdir(parents=True)
    lines = ["# The claims of the supporting nodes (verbatim from the campaign's node cards)", ""]
    for n in supporting:
        src = camp / "artifacts" / n
        if src.is_dir():
            shutil.copytree(src, dst / n, symlinks=True, ignore=lambda d, names: ["check"] if Path(d) == src else [])
        else:
            (dst / n).mkdir()
        x = node_by_id(rec, n) or {}
        lines += [f"## {n}", "", x.get("claim") or "(no claim text found)", ""]
    if not supporting:
        lines.append("No supporting node was named.")
    (dst / "CLAIMS.md").write_text("\n".join(lines).rstrip() + "\n", encoding="utf-8")
    return dst


def evidence_text(camp: Path, rec: Dict[str, Any], supporting: List[str], argument: str, fidelity: str,
                  note: str, unaccepted: Optional[List[str]] = None) -> str:
    unacc = set(unaccepted or [])
    pack = rec.get("pack") or {}
    head = [EVIDENCE_HEAD, "",
            "HOW THE CLAIMED RESULT FOLLOWS FROM THE CAMPAIGN'S RESULTS (written by the agent that reported on the campaign)",
            argument.strip() or "(none given)", "",
            f"HOW THE CAMPAIGN READ THE QUESTION (according to the same agent): {fidelity or 'not stated'}. {note}".rstrip(),
            "", "THE CAMPAIGN'S PROBLEM STATEMENT", f"Objective: {pack.get('objective') or '(stated in the pack slots)'}",
            "Closure statements: " + "; ".join(f"{s.get('id')}: {s.get('summary')}" for s in pack.get("closure_statements") or []
                                               if isinstance(s, dict))]
    blocks: List[Tuple[str, str, Optional[str], Optional[str]]] = []
    for n in sorted(supporting):
        x = node_by_id(rec, n) or {}
        c = x.get("accepted_construction") or {}
        path = c.get("path")
        name = Path(path).name if path else None
        text = None
        if path:
            try:
                text = (Path(camp) / path).read_text(encoding="utf-8", errors="replace")
            except OSError:
                text = None
        blocks.append((n, x.get("claim") or "(no claim text found)", name, text))
    if not supporting:
        head += ["", "NO SUPPORTING NODE WAS NAMED: the claimed result rests on the argument above alone. The program "
                     "kept the report's outcome only because this run's configuration asks it to (inner.require_accepted "
                     "is false)."]
    out = "\n".join(head)
    overflow = False
    for n, claim, name, text in blocks:
        if n in unacc:
            out += (f"\n\nNODE {n}: THE CAMPAIGN DID NOT ACCEPT THIS NODE'S RESULT\nThe program kept the report's "
                    "outcome only because this run's configuration asks it to (inner.require_accepted is false).")
        part = f"\n\nNODE {n}: THE CLAIM (verbatim from the campaign's node card)\n{claim}"
        ev = f"evidence/{n}/{name}" if name else None
        if text is None:
            cons = (f"\n\nNODE {n}: THE CONSTRUCTION\nNo accepted construction file was found for this node"
                    + (f" (expected {ev})." if ev else "."))
        else:
            cons = f"\n\nNODE {n}: THE CONSTRUCTION (verbatim: {ev})\n{text.rstrip()}"
            if overflow or len(out) + len(part) + len(cons) > EVIDENCE_MAX_CHARS:
                overflow = True
                cons = f"\n\nNODE {n}: THE CONSTRUCTION\nThe construction is in {ev}; read it there."
        out += part + cons
    return out + "\n"
