"""Questions: card format, parsing proposer and reviser outputs, deduplication, and storage."""
from __future__ import annotations

import difflib
import threading
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from .util import bullet_list, last_json, norm_text, now_iso, read_json, write_json

TYPES = {"F": "a finite statement that a computation could refute", "C": "an optimal constant or bound",
         "A": "an asymptotic statement, or the existence of an algorithm, a construction or a definition with stated properties",
         "X": "a complexity classification",
         "K": "a conditional statement", "E": "an empirical hypothesis with its decisive experiment"}
NOT_STATED = "(not stated)"
NO_NOTES = "(the proposer left no notes)"
NOTES_FILE = "proposer_notes.md"
NOTES_MAX_BYTES = 200 * 1024


def _strs(x: Any) -> List[str]:
    if isinstance(x, list):
        return [str(v).strip() for v in x if str(v).strip()]
    return [str(x).strip()] if x and str(x).strip() else []


def _text(x: Any) -> str:
    if isinstance(x, list):
        return "; ".join(str(v).strip() for v in x if str(v).strip())
    if isinstance(x, dict):
        return "; ".join(f"{k}: {v}" for k, v in x.items())
    return str(x if x is not None else "").strip()


def _int(x: Any) -> int:
    try:
        v = int(float(str(x).strip()))
    except (TypeError, ValueError):
        return 0
    return v if v > 0 else 0


def clean(obj: Any) -> Optional[Dict[str, Any]]:
    if not isinstance(obj, dict):
        return None
    statement = _text(obj.get("statement"))
    if not statement:
        return None
    qtype = str(obj.get("type") or "").strip().upper()[:1]
    return {"title": _text(obj.get("title")) or statement[:80], "problem": _text(obj.get("problem")),
            "statement": statement, "conjecture": _text(obj.get("conjecture")), "advance": _text(obj.get("advance")),
            "type": qtype if qtype in TYPES else "", "known": _strs(obj.get("known")),
            "context": _strs(obj.get("context")), "progress": _strs(obj.get("progress")),
            "why": _text(obj.get("why")), "move": _text(obj.get("move")),
            "change_note": _text(obj.get("change_note")), "from_candidate": _int(obj.get("from_candidate"))}


CANDIDATE_FIELDS = ("title", "problem", "question", "type", "conjecture", "share", "scale", "objection", "move")


def parse_candidates(text: str) -> List[Dict[str, Any]]:
    obj = last_json(text)
    items = obj.get("candidates") if isinstance(obj, dict) else None
    out = []
    for x in items if isinstance(items, list) else []:
        if not isinstance(x, dict):
            continue
        c = {k: _text(x.get(k)) for k in CANDIDATE_FIELDS}
        if not c["problem"] or not c["question"]:
            continue
        c["title"] = c["title"] or c["question"][:80]
        c["n"] = len(out) + 1
        out.append(c)
    return out


def candidates_text(cands: List[Dict[str, Any]]) -> str:
    def v(c: Dict[str, Any], k: str) -> str:
        return c.get(k) or "(not given)"
    blocks = []
    for c in cands:
        blocks.append("\n".join([
            f"CANDIDATE {c['n']}: {v(c, 'title')}", f"PROBLEM: {v(c, 'problem')}", f"QUESTION: {v(c, 'question')}",
            f"TYPE: {v(c, 'type')}", f"CONJECTURE: {v(c, 'conjecture')}",
            f"SHARE OF THE PROBLEM (the proposer's estimate): {v(c, 'share')}",
            f"AT REAL SCALE (the proposer's account): {v(c, 'scale')}",
            f"STRONGEST OBJECTION THE PROPOSER FOUND, AND ITS REPLY: {v(c, 'objection')}"]))
    return "\n\n".join(blocks) if blocks else "(no candidates)"


MAP_NOTE_KINDS = ("wrong", "doubtful", "missing", "confirmed")
MAP_NOTE_ORDER = MAP_NOTE_KINDS + ("note",)
MAP_NOTES_MAX = 5


def parse_map_notes(text: str) -> List[Dict[str, str]]:
    obj = last_json(text)
    raw = obj.get("map_notes") if isinstance(obj, dict) else None
    out: List[Dict[str, str]] = []
    for x in raw if isinstance(raw, list) else []:
        if not isinstance(x, dict):
            continue
        about = _text(x.get("about"))
        if not about:
            continue
        kind = _text(x.get("kind")).lower()
        out.append({"kind": kind if kind in MAP_NOTE_KINDS else "note", "about": about,
                    "evidence": _text(x.get("evidence"))})
        if len(out) == MAP_NOTES_MAX:
            break
    return out


NO_SCREEN = "(No review of the candidates is available. Choose by your own estimate.)"
SCREEN_DIMS = ("S", "I", "F")


def _score(x: Any) -> Optional[float]:
    try:
        v = float(x)
    except (TypeError, ValueError):
        return None
    return v if 1 <= v <= 10 else None


def parse_screen(text: str, n: int) -> Optional[Dict[str, Any]]:
    obj = last_json(text)
    items = obj.get("ranking") if isinstance(obj, dict) else None
    ranking, seen = [], set()
    for x in items if isinstance(items, list) else []:
        if not isinstance(x, dict):
            continue
        c = _int(x.get("candidate"))
        if not 1 <= c <= n or c in seen:
            continue
        seen.add(c)
        ranking.append(dict({d: _score(x.get(d)) for d in SCREEN_DIMS}, candidate=c,
                            objection=_text(x.get("objection")), to_strengthen=_text(x.get("to_strengthen"))))
    if not ranking:
        return None
    pick = _int(obj.get("pick"))
    if pick not in seen:
        pick = ranking[0]["candidate"]
    return {"ranking": ranking, "pick": pick, "advice": _text(obj.get("advice"))}


def screen_view(screen: Optional[Dict[str, Any]], n: int) -> Optional[Dict[str, Any]]:
    for i, x in enumerate((screen or {}).get("ranking") or [], 1):
        if x["candidate"] == n:
            return dict(x, rank=i, picked=(screen or {}).get("pick") == n)
    return None


def screen_text(screen: Optional[Dict[str, Any]]) -> str:
    if not screen:
        return NO_SCREEN
    def sc(v: Optional[float]) -> str:
        return "–" if v is None else f"{v:g}"
    lines = ["RANKING (best first)"]
    for i, x in enumerate(screen["ranking"], 1):
        lines.append(f"{i}. Candidate {x['candidate']}: " + ", ".join(f"{d} {sc(x.get(d))}" for d in SCREEN_DIMS))
        lines.append(f"   Objection: {x.get('objection') or '(not given)'}")
        lines.append(f"   To strengthen: {x.get('to_strengthen') or '(not given)'}")
    lines.append(f"THE REVIEWER'S PICK: candidate {screen['pick']}")
    lines.append(f"ADVICE: {screen.get('advice') or '(none given)'}")
    return "\n".join(lines)


def parse_proposals(text: str) -> List[Dict[str, Any]]:
    obj = last_json(text)
    qs = obj.get("questions") if isinstance(obj, dict) else None
    if not isinstance(qs, list):
        return []
    return [q for q in (clean(x) for x in qs) if q]


def parse_discarded(text: str) -> List[Dict[str, str]]:
    obj = last_json(text)
    items = obj.get("discarded") if isinstance(obj, dict) else None
    out = []
    for x in items if isinstance(items, list) else []:
        if isinstance(x, dict) and str(x.get("title") or "").strip():
            out.append({"title": str(x["title"]).strip(), "reason": str(x.get("reason") or "").strip()})
        elif isinstance(x, str) and x.strip():
            out.append({"title": x.strip(), "reason": ""})
    return out


def card(q: Dict[str, Any], with_why: bool = False) -> str:
    lines = [f"TITLE: {q['title']}",
             f"PROBLEM (what practice or a field needs solved; as stated by the proposer, not checked): "
             f"{q.get('problem') or NOT_STATED}",
             f"QUESTION (the first step: this is what is to be answered): {q['statement']}"]
    if q.get("type") in TYPES:
        lines.append(f"TYPE: {q['type']} ({TYPES[q['type']]})")
    lines.append(f"CONJECTURE (the proposer's guess at the answer; it is not part of the question): "
                 f"{q.get('conjecture') or 'none'}")
    lines.append(f"ADVANCE (the proposer's account of what an answer would do for the problem; a claim to test): "
                 f"{q.get('advance') or NOT_STATED}")
    lines.append("BEST KNOWN RESULTS (as given by the proposer; not checked):")
    lines.append(bullet_list(q.get("known") or [], "- None given."))
    lines.append("CONTEXT (facts that show the need is real and that support the links the topic requires, as given "
                 "by the proposer; not checked):")
    lines.append(bullet_list(q.get("context") or [], "- None given."))
    if q.get("progress"):
        lines.append("PROPOSER'S OWN RESULTS (obtained while preparing the proposal; not checked unless the record "
                     "says so):")
        lines.append(bullet_list(q["progress"]))
    if with_why and q.get("why"):
        lines.append(f"MOTIVATION (from the proposer): {q['why']}")
    return "\n".join(lines)


def card_md(q: Dict[str, Any], heading: str = "") -> str:
    out = [heading] if heading else []
    out.append(f"**{q['title']}**")
    if "problem" not in q:
        out.append(q["statement"])
        if q.get("type") in TYPES:
            out.append(f"Type: {q['type']} ({TYPES[q['type']]})")
        out.append("Best known results (as given by the proposer; unverified):\n"
                   + bullet_list(q.get("known") or [], "- None given."))
        if "context" in q:
            out.append("Topic link and stakes (as given by the proposer; unverified):\n"
                       + bullet_list(q.get("context") or [], "- None given."))
        return "\n\n".join(out)
    out.append("**Problem**\n" + (q.get("problem") or "(not stated)"))
    out.append("**First step (question to answer)**\n" + q["statement"])
    if q.get("type") in TYPES:
        out.append(f"Type: {q['type']} ({TYPES[q['type']]})")
    out.append("Proposer's conjecture (not part of the question): " + (q.get("conjecture") or "none given"))
    out.append("Expected advance (proposer's claim; unverified): " + (q.get("advance") or "not stated"))
    out.append("Best known results (as given by the proposer; unverified):\n"
               + bullet_list(q.get("known") or [], "- None given."))
    out.append("Context (facts supporting the need and topic links; unverified):\n"
               + bullet_list(q.get("context") or [], "- None given."))
    if q.get("progress"):
        out.append("Proposer's own results (unverified unless noted in the record):\n" + bullet_list(q["progress"]))
    return "\n\n".join(out)


def notes_text(text: Optional[str]) -> Optional[str]:
    text = (text or "").strip()
    if not text:
        return None
    raw = text.encode("utf-8")
    if len(raw) <= NOTES_MAX_BYTES:
        return text
    cut = raw[:NOTES_MAX_BYTES].decode("utf-8", errors="ignore")
    return cut + (f"\n\n[The notes are cut here: they are {len(raw)} bytes long and only the first "
                  f"{NOTES_MAX_BYTES} are kept.]")


def read_notes_file(path: Path) -> Optional[str]:
    try:
        if not Path(path).is_file():
            return None
        with open(path, "rb") as fh:
            raw = fh.read(NOTES_MAX_BYTES * 4 + 16)
    except OSError:
        return None
    return notes_text(raw.decode("utf-8", errors="replace"))


def similarity(a: str, b: str, threshold: float = 0.0) -> float:
    sm = difflib.SequenceMatcher(None, norm_text(a), norm_text(b))
    if sm.real_quick_ratio() < threshold or sm.quick_ratio() < threshold:
        return 0.0
    return sm.ratio()


class Store:
    def __init__(self, run_dir: Path):
        self.dir = Path(run_dir) / "questions"
        self.index_path = self.dir / "index.json"
        self.lock = threading.RLock()

    def path(self, qid: str) -> Path:
        return self.dir / qid

    def index(self) -> Dict[str, Any]:
        return read_json(self.index_path, {"next": 1, "sources": {}})

    def allocate(self, source: str, n: int) -> List[str]:
        with self.lock:
            idx = self.index()
            if source in idx["sources"]:
                return list(idx["sources"][source])
            qids = [f"Q{idx['next'] + k:03d}" for k in range(n)]
            idx["next"] += n
            idx["sources"][source] = qids
            write_json(self.index_path, idx)
            return qids

    def add(self, source: str, items: List[Dict[str, Any]], threshold: float, **fields: Any) -> List[str]:
        with self.lock:
            qids = self.allocate(source, len(items))
            for qid, item in zip(qids, items):
                self.save(dict(item, qid=qid, **dict(fields, lineage=fields.get("lineage") or qid)))
                q = self.get(qid)
                if q is not None and "duplicate_of" not in q:
                    dup = self.find_duplicate(q, threshold)
                    self.update(qid, duplicate_of=dup[0] if dup else None, similarity=dup[1] if dup else None)
            return qids

    def get(self, qid: str) -> Optional[Dict[str, Any]]:
        return read_json(self.path(qid) / "question.json")

    def save(self, q: Dict[str, Any], overwrite: bool = False) -> None:
        p = self.path(q["qid"]) / "question.json"
        if p.exists() and not overwrite:
            return
        q.setdefault("created_at", now_iso())
        write_json(p, q)

    def update(self, qid: str, **fields: Any) -> Dict[str, Any]:
        with self.lock:
            q = self.get(qid) or {}
            q.update(fields)
            write_json(self.path(qid) / "question.json", q)
            return q

    def ids(self) -> List[str]:
        if not self.dir.is_dir():
            return []
        return sorted(p.name for p in self.dir.iterdir() if (p / "question.json").is_file())

    def all(self) -> List[Dict[str, Any]]:
        return [q for q in (self.get(i) for i in self.ids()) if q]

    def exploration(self, qid: str) -> Optional[Dict[str, Any]]:
        return read_json(self.path(qid) / "exploration.json")

    def notes(self, qid: str) -> Optional[str]:
        try:
            text = (self.path(qid) / NOTES_FILE).read_text(encoding="utf-8")
        except OSError:
            return None
        return text.strip() or None

    def notes_prompt(self, qid: str) -> str:
        return self.notes(qid) or NO_NOTES

    def save_notes(self, qid: str, text: Optional[str], overwrite: bool = False) -> None:
        text = notes_text(text)
        p = self.path(qid) / NOTES_FILE
        if text is None or (p.exists() and not overwrite):
            return
        p.parent.mkdir(parents=True, exist_ok=True)
        tmp = p.with_name(p.name + ".tmp")
        tmp.write_text(text + "\n", encoding="utf-8")
        tmp.replace(p)

    def scores(self, qid: str, version: str) -> Optional[Dict[str, Any]]:
        return read_json(self.path(qid) / "scores" / f"{version}.json")

    def revisions(self, qid: str) -> List[Dict[str, Any]]:
        d = self.path(qid) / "revisions"
        if not d.is_dir():
            return []
        return [r for r in (read_json(p) for p in sorted(d.glob("r*.json"))) if r]

    def versions_scored(self) -> List[str]:
        found = set()
        for qid in self.ids():
            d = self.path(qid) / "scores"
            if d.is_dir():
                found |= {p.stem for p in d.glob("*.json")}
        return sorted(found)

    def find_duplicate(self, q: Dict[str, Any], threshold: float) -> Optional[Tuple[str, float]]:
        for other in self.all():
            if other["qid"] >= q["qid"]:
                break
            if other.get("duplicate_of"):
                continue
            same_line = other.get("lineage") == q.get("lineage")
            thr = 0.98 if same_line else threshold
            r = similarity(q["statement"], other["statement"], thr)
            if r >= thr:
                return other["qid"], round(r, 3)
        return None
