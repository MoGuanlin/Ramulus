"""Control questions with known outcomes, used to check the scoring (``./qloop.sh controls``)."""
from __future__ import annotations

import re
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

from .codex import Runner
from .explore import SCOUT_VERDICTS, STATUS_LABELS, Explorer
from .judge import Scorer, vetoed
from .questions import Store, clean
from .templates import PromptSet, split_front_matter, strip_comments
from .util import fmt_score, now_iso, read_json, write_json, write_text

STATUSES = ("open", "posed_open", "answered", "settled", "disputed", "guess_settled", "ill_posed")
VETO_VALUES = ("yes", "no")
EXPLORER_TIME_FACTOR = 0.5
_FIELD = re.compile(r"^([A-Z][A-Z ]{1,30}):\s*(.*)$")
FIELDS = {"TITLE": "title", "PROBLEM": "problem", "QUESTION": "statement", "STATEMENT": "statement",
          "TYPE": "type", "CONJECTURE": "conjecture", "ADVANCE": "advance", "KNOWN": "known",
          "BEST KNOWN RESULTS": "known", "CONTEXT": "context", "PROGRESS": "progress"}
LIST_FIELDS = ("known", "context", "progress")
_COND = re.compile(r"^(?:(scout|status|veto)\s+in\s+([A-Za-z_|\s]+)|([A-Z][A-Z0-9_]*)\s*(<=|>=|<|>)\s*(\d+(?:\.\d+)?))$")


def parse_body(text: str) -> Dict[str, Any]:
    fields: Dict[str, List[str]] = {}
    cur: Optional[str] = None
    for line in strip_comments(text).splitlines():
        m = _FIELD.match(line.strip())
        if m:
            cur = FIELDS.get(m.group(1).strip())
            if cur is not None:
                fields.setdefault(cur, [])
                if m.group(2).strip():
                    fields[cur].append(m.group(2).strip())
        elif cur is not None and line.strip():
            fields[cur].append(line.strip())
    out: Dict[str, Any] = {}
    for key, lines in fields.items():
        if key in LIST_FIELDS:
            items: List[str] = []
            for ln in lines:
                if ln.startswith(("- ", "* ")) or not items:
                    items.append(re.sub(r"^[-*]\s+", "", ln))
                else:
                    items[-1] += " " + ln
            out[key] = [x for x in items if x]
        else:
            out[key] = " ".join(lines).strip()
    return out


def parse_expect(text: str) -> Tuple[List[Dict[str, Any]], List[str]]:
    conds, problems = [], []
    for part in [p.strip() for p in (text or "").split(",") if p.strip()]:
        m = _COND.match(part)
        if not m:
            problems.append(f'Unrecognized condition "{part}"')
            continue
        if m.group(1):
            values = [v.strip() for v in m.group(2).split("|") if v.strip()]
            values = [v.upper() for v in values] if m.group(1) == "scout" else [v.lower() for v in values]
            allowed = {"scout": SCOUT_VERDICTS, "status": STATUSES, "veto": VETO_VALUES}[m.group(1)]
            bad = [v for v in values if v not in allowed]
            if bad or not values:
                problems.append(f'Unrecognized value(s) {bad or "empty"} in condition "{part}" '
                                f'(allowed: {", ".join(allowed)})')
                continue
            conds.append({"kind": m.group(1), "values": values, "text": part})
        else:
            conds.append({"kind": "dim", "dim": m.group(3), "op": m.group(4), "value": float(m.group(5)), "text": part})
    if not conds and not problems:
        problems.append("Missing expect field")
    return conds, problems


def read_controls(folder: Path) -> List[Dict[str, Any]]:
    out = []
    folder = Path(folder)
    if not folder.is_dir():
        return out
    for p in sorted(folder.glob("*.md")):
        if p.name.lower() == "readme.md" or p.name.startswith(("_", ".")):
            continue
        meta, body = split_front_matter(p.read_text(encoding="utf-8"))
        fields = parse_body(body)
        q = clean(dict(fields, type=fields.get("type", "")))
        conds, problems = parse_expect(meta.get("expect", ""))
        if q is None:
            problems.append("Body is missing QUESTION: (or legacy STATEMENT:)")
        out.append({"cid": p.stem, "file": p.name, "number": control_number(p.name), "expect": meta.get("expect", ""),
                    "why": meta.get("why", ""), "conditions": conds, "problems": problems, "question": q})
    return out


def control_number(name: str) -> Optional[int]:
    m = re.match(r"^(\d+)", name)
    return int(m.group(1)) if m else None


def parse_only(text: Optional[str], controls: List[Dict[str, Any]]) -> Optional[List[str]]:
    if text is None:
        return None
    wanted, bad = [], []
    for part in [x.strip() for x in str(text).split(",") if x.strip()]:
        if not part.isdigit():
            bad.append(part)
            continue
        hits = [c["cid"] for c in controls if c.get("number") == int(part)]
        if not hits:
            bad.append(part)
        wanted += [h for h in hits if h not in wanted]
    if bad or not wanted:
        have = ", ".join(f"{c['number']:02d}" for c in controls if c.get("number") is not None) or "(no numbered controls)"
        raise ValueError(f"--only value(s) {', '.join(bad) or 'empty'} did not match any control number prefix "
                         f"(available: {have})")
    return wanted


def evaluate(cond: Dict[str, Any], verdict: Optional[str], status: Optional[str],
             dims: Dict[str, Optional[float]], veto: Optional[bool] = None) -> Optional[bool]:
    if cond["kind"] == "scout":
        return None if not verdict else verdict in cond["values"]
    if cond["kind"] == "status":
        return None if not status else status in cond["values"]
    if cond["kind"] == "veto":
        return None if veto is None else ("yes" if veto else "no") in cond["values"]
    v = dims.get(cond["dim"])
    if v is None:
        return None
    x = cond["value"]
    return {"<=": v <= x, ">=": v >= x, "<": v < x, ">": v > x}[cond["op"]]


def outcome(control: Dict[str, Any], expl: Optional[Dict[str, Any]], scores: Optional[Dict[str, Any]],
            selected: bool = True) -> Dict[str, Any]:
    verdict = ((expl or {}).get("scout") or {}).get("verdict")
    status = (expl or {}).get("status")
    dims = (scores or {}).get("dims") or {}
    veto = bool(vetoed(scores)) if scores and not scores.get("incomplete") else None
    checks = [{"condition": c["text"], "holds": evaluate(c, verdict, status, dims, veto)} for c in control["conditions"]]
    done = bool(expl and expl.get("complete") and scores and not scores.get("incomplete"))
    passed = done and bool(checks) and all(c["holds"] is True for c in checks) and not control["problems"]
    return {"cid": control["cid"], "title": (control["question"] or {}).get("title", ""), "expect": control["expect"],
            "why": control["why"], "scout": verdict, "status": status, "dims": dims, "veto": veto,
            "vetoes": vetoed(scores), "score": (scores or {}).get("score"), "checks": checks, "complete": done,
            "passed": passed, "problems": control["problems"], "selected": selected}


class Controls:
    def __init__(self, run_dir: Path, cfg: Dict[str, Any], runner: Runner, prompts: PromptSet, version: str,
                 judge_scope: str, log: Callable[[str], None] = print, only: Optional[List[str]] = None):
        self.dir, self.cfg, self.runner, self.log = Path(run_dir), cfg, runner, log
        self.only = only
        self.prompts = prompts
        self.store = Store(self.dir / "controls")
        self.scope = "controls"
        self.version = version
        self.controls = read_controls(self.dir / "topic" / "controls")
        self.explorer = Explorer(self, explorer_timeout_factor=EXPLORER_TIME_FACTOR)
        self.scorer: Optional[Scorer] = None
        self.judge_scope = judge_scope
        self.explore_with: Optional[str] = None

    def use_scoring(self, scoring_prompts: PromptSet) -> None:
        self.scorer = Scorer(_ScoreCtx(self), scoring_prompts, self.version, self.judge_scope)

    def selected(self, c: Dict[str, Any]) -> bool:
        return self.only is None or c["cid"] in self.only

    def usable(self) -> List[Dict[str, Any]]:
        return [c for c in self.controls if c["question"] is not None and not c["problems"] and self.selected(c)]

    def save_questions(self) -> None:
        for c in self.usable():
            q = dict(c["question"], qid=c["cid"], round=0, origin="control", parent=None, lineage=c["cid"],
                     source_task=None, control_file=c["file"])
            self.store.save(q)

    def to_explore(self) -> List[Dict[str, Any]]:
        out = []
        for c in self.usable():
            e = self.store.exploration(c["cid"])
            if not (e and e.get("complete")):
                out.append(c["question"] or {})
        return out

    def todo(self) -> Tuple[int, int, int]:
        n_ex = n_theory = n_sc = 0
        for c in self.usable():
            e = self.store.exploration(c["cid"])
            if not (e and e.get("complete")):
                n_ex += 1
                n_theory += (c["question"] or {}).get("type") != "E"
            s = self.store.scores(c["cid"], self.version)
            if not (s and not s.get("incomplete")):
                n_sc += 1
        return n_ex, n_theory, n_sc

    def one(self, c: Dict[str, Any]) -> None:
        q = self.store.get(c["cid"])
        expl = self.explorer.run(q)
        if expl is None or self.scorer is None:
            return
        self.scorer.run(q, expl)

    def results(self) -> Dict[str, Any]:
        rows = [outcome(c, self.store.exploration(c["cid"]), self.store.scores(c["cid"], self.version), self.selected(c))
                for c in self.controls]
        return {"version": self.version, "at": now_iso(), "controls": rows, "only": self.only,
                "passed": sum(1 for r in rows if r["passed"]), "complete": sum(1 for r in rows if r["complete"]),
                "total": len(rows)}

    def write_results(self) -> Dict[str, Any]:
        data = self.results()
        write_json(self.dir / "controls" / f"{self.version}.json", data)
        write_text(self.dir / "controls" / f"{self.version}.md", table(data))
        return data


class _ScoreCtx:
    def __init__(self, stage: Controls):
        self.cfg, self.store, self.runner, self.scope = stage.cfg, stage.store, stage.runner, stage.judge_scope


def passed_cell(r: Dict[str, Any]) -> str:
    if r.get("selected", True):
        return "Yes" if r["passed"] else ("No" if r["complete"] else "Incomplete")
    if r["complete"]:
        return ("Yes" if r["passed"] else "No") + " (previous run)"
    return "Not run this time"


def table(data: Dict[str, Any]) -> str:
    rows = data["controls"]
    dims: List[str] = []
    for r in rows:
        for d in r["dims"]:
            if d not in dims:
                dims.append(d)
    mark = {True: "pass", False: "fail", None: "missing"}
    lines = [f"# Controls (scoring version {data['version']})", "",
             f"Passed {data['passed']} / {data['total']} ({data['complete']} completed). "
             '"Passed" requires every expect condition to hold.']
    if data.get("only") is not None:
        lines.append(f"Only {', '.join(data['only'])} ran this time (--only). "
                     'Other controls show earlier results under the same scoring version ("previous run"), '
                     'or "Not run this time" if never run.')
    lines += ["", "| " + " | ".join(["Control", "Scout", "Final status", *dims, "Veto", "Conditions", "Passed"]) + " |",
              "|" + "---|" * (6 + len(dims))]
    for r in rows:
        cond = "; ".join(f"{c['condition'].replace('|', '/')}: {mark[c['holds']]}" for c in r["checks"]) or "–"
        if r["problems"]:
            cond = "File errors: " + "; ".join(r["problems"])
        veto = r.get("veto")
        cells = [r["cid"], r["scout"] or "–", STATUS_LABELS.get(r["status"], r["status"] or "–"),
                 *(fmt_score(r["dims"].get(d)) for d in dims),
                 "–" if veto is None else ("Yes (fatal flaw)" if veto else "No"), cond, passed_cell(r)]
        lines.append("| " + " | ".join(cells) + " |")
    lines += ["", "What each control tests (front matter `why`):", ""]
    lines += [f"- {r['cid']}: {r['why']}" for r in rows if r.get("why")]
    return "\n".join(lines) + "\n"


def latest_results(run_dir: Path, version: Optional[str] = None) -> Optional[Dict[str, Any]]:
    d = Path(run_dir) / "controls"
    if version:
        return read_json(d / f"{version}.json")
    files = sorted(d.glob("s*.json"), key=lambda p: p.stat().st_mtime) if d.is_dir() else []
    return read_json(files[-1]) if files else None
