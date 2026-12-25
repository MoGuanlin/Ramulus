"""Outer question loop: parallel question loops running side by side, one question each."""
from __future__ import annotations

import re
import shutil
import threading
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional

from . import __version__, config, gpu, inner
from . import topic as topics
from .codex import Runner, TaskSpec, answer_text, parallel
from .explore import SOLVED, Explorer, record_text, uncut
from .judge import Scorer, judgements_text
from .lessons import lessons as lessons_text
from .questions import (MAP_NOTE_ORDER, NOT_STATED, Store, candidates_text, card, clean, parse_candidates,
                        parse_discarded, parse_map_notes, parse_proposals, parse_screen, read_notes_file, screen_text,
                        screen_view)
from .templates import INNER_DIR, InnerPrompts, PromptSet, TemplateError, network_rule
from .util import last_json, now_iso, read_json, write_json, write_text

NO_ANGLE = "(no particular angle)"
NO_SEED = "None: propose freely within the area."
FREE_DOMAIN = ("No map is given to this loop, on purpose. Some loops of every run work without the map of the area, "
               "so that what the map misses or gets wrong can be found. Survey the topic yourself, starting from the "
               "statement of the topic and the paragraphs above, and choose your own direction.")
FREE_FOCUS = ("None: this is a free loop. Choose the part of the topic where your survey finds the most important "
              "unsolved problem.")
FREE_MAP_NOTES = "None: this loop is given no map."
FREE_KIND = "Your question may be of any of the kinds described below; choose the kind that serves your problem best."
MAP_NOTES_NONE = "None yet."
MAP_NOTES_MAX = 20
MAP_NOTES_MAX_CHARS = 6000
NO_EVIDENCE = "(none given)"


def version_tuple(text: Any) -> tuple:
    return tuple(int(x) for x in re.findall(r"\d+", str(text or "0"))[:3])


RESUMABLE_FROM = (0, 5)
TWO_LEVEL_FROM = (0, 4)
CURRENT_FROM = (0, 7)


def older_package(run_dir: Path) -> Optional[str]:
    meta = read_json(Path(run_dir) / "run.json", {}) or {}
    ver = str(meta.get("qloop_version") or "0.0")
    return ver if version_tuple(ver) < CURRENT_FROM else None


def check_current(run_dir: Path, what: str = "continue") -> None:
    ver = older_package(run_dir)
    if ver is None:
        return
    name = Path(run_dir).name
    raise config.ConfigError(
        f"Run '{name}' was created with an older qloop version ({ver}) using an earlier inner engine. "
        f"To {what} it, run `./qloop.sh run --name {name}` in the package version that created it. "
        f"Read-only commands (status, leaderboard, show, inner summary, export-review, etc.) still work here, "
        f"or use `./qloop.sh expand --name {name} --qid <QID> --fresh` to launch a fresh campaign with the current engine."
    )


def check_resumable(run_dir: Path, what: str = "continue") -> None:
    meta = read_json(Path(run_dir) / "run.json", {}) or {}
    ver = meta.get("qloop_version") or "0.0"
    if version_tuple(ver) < RESUMABLE_FROM:
        mine = ".".join(str(x) for x in version_tuple(__version__)[:2])
        why = (f"it has no topic pack (it uses a legacy seeds directory) and its rubric format differs from {mine}"
               if version_tuple(ver) >= TWO_LEVEL_FROM
               else f"its question and scoring formats differ from {mine}")
        raise config.ConfigError(
            f"Run '{Path(run_dir).name}' was created by qloop {ver}; {why}, so qloop {__version__} cannot {what} it. "
            f"To continue or rescore it, use qloop {ver}; to use {mine}, start a new run. "
            "(status, leaderboard, show, export-review, export-questions, calibrate, and recheck still work; "
            "to carry over its questions, run export-questions and create a new run with `run --start-from`.)"
        )


KIND_THEORY = "Your question must be a theory question (type F, C, A, X or K); do not propose type E."
KIND_EMPIRICAL = "Your question must be an empirical hypothesis (type E)."


def kind_rule(empirical: bool) -> str:
    return KIND_EMPIRICAL if empirical else KIND_THEORY


def loop_kind_rule(kind: str, kinds: str = "") -> str:
    if kind == "free":
        return FREE_KIND + (" " + kinds.strip() if kinds and kinds.strip() else "")
    return kind_rule(kind == "E")


def loop_id(k: int) -> str:
    return f"L{k:02d}"


def discarded_all(run_dir: Path) -> List[Dict[str, Any]]:
    out = []
    rounds = Path(run_dir) / "rounds"
    for p in sorted(rounds.glob("r*/generated.json"), key=lambda x: version_tuple(x.parent.name)) if rounds.is_dir() else []:
        gen = read_json(p, {}) or {}
        out += [dict(d, round=gen.get("round")) for d in gen.get("discarded") or []]
    loops = Path(run_dir) / "loops"
    for p in sorted(loops.glob("L*.json")) if loops.is_dir() else []:
        rec = read_json(p, {}) or {}
        out += [dict(d) for d in rec.get("discarded") or []]
        for prop in rec.get("proposals") or []:
            out += [dict(d) for d in prop.get("discarded") or []]
    return out


def write_discarded(run_dir: Path) -> Path:
    import json
    path = Path(run_dir) / "discarded.jsonl"
    write_text(path, "".join(json.dumps(d, ensure_ascii=False) + "\n" for d in discarded_all(run_dir)))
    return path


MAP_KIND_LABELS = {
    "wrong": "incorrect",
    "doubtful": "doubtful",
    "missing": "missing",
    "confirmed": "verified accurate",
    "note": "other note",
}
_NOTES_LOCK = threading.Lock()


def map_notes_all(run_dir: Path) -> List[Dict[str, Any]]:
    out = []
    loops = Path(run_dir) / "loops"
    for p in sorted(loops.glob("L*.json")) if loops.is_dir() else []:
        rec = read_json(p, {}) or {}
        for n in rec.get("map_notes") or []:
            if isinstance(n, dict) and n.get("about"):
                out.append({"loop": rec.get("loop"), "lid": rec.get("lid") or p.stem, "mode": rec.get("mode"),
                            "direction": rec.get("direction"), "task": rec.get("map_notes_task"),
                            "at": rec.get("map_notes_at") or "", "kind": n.get("kind") or "note",
                            "about": n.get("about"), "evidence": n.get("evidence") or ""})
    return out


def map_notes_md(notes: List[Dict[str, Any]], run_name: str) -> str:
    out = [
        f"# Proposer Notes on the Domain Map (Run {run_name})",
        "",
        "These notes reflect individual proposers' independent surveys and have not been verified. "
        "The system does not automatically modify the domain map; any edits to `domain.md` are up to you.",
        "",
        "Proposers in guided loops may submit up to five notes after reading the map and surveying the area: "
        "`wrong` (incorrect in the map), `doubtful` (uncertain), `missing` (omitted from the map), "
        "`confirmed` (verified accurate), or `note` (other observations). Proposers in free loops do not see "
        "the map; their `missing` notes indicate what a domain map should cover. Notes are shown verbatim "
        "with their source loop. Subsequent guided loops see these notes (loops launched together do not see "
        "one another's notes).",
        "",
    ]
    if not notes:
        out.append("No proposer notes have been submitted yet.")
        return "\n".join(out) + "\n"
    for kind in MAP_NOTE_ORDER:
        group = [n for n in notes if n["kind"] == kind]
        if not group:
            continue
        out += [f"## {kind} ({MAP_KIND_LABELS[kind]}), {len(group)}", ""]
        for n in group:
            lab = f"L{int(n['loop'])}" if n.get("loop") is not None else n["lid"]
            where = (f"Loop {lab} (free loop, no map)" if n.get("mode") == "free" else
                     f"Loop {lab}" + (f" (focus area {n['direction']})" if n.get("direction") else ""))
            out.append(f"- {where}: {n['about']}")
            out.append(f"  Evidence: {n['evidence'] or 'none provided'}")
        out.append("")
    return "\n".join(out).rstrip() + "\n"


def write_map_notes(run_dir: Path) -> Path:
    import json
    run_dir = Path(run_dir)
    with _NOTES_LOCK:
        notes = map_notes_all(run_dir)
        write_text(run_dir / "map_notes.jsonl", "".join(
            json.dumps({k: n[k] for k in ("loop", "lid", "mode", "direction", "task", "kind", "about", "evidence")},
                       ensure_ascii=False) + "\n" for n in notes))
        path = run_dir / "map_notes.md"
        write_text(path, map_notes_md(notes, run_dir.name))
    return path


def map_notes_line(n: Dict[str, Any], run: Optional[str]) -> str:
    where = f"loop {n['lid']} of " + (f"run {run}" if run else "this run")
    if n.get("mode") == "free":
        where += ", a loop without a map"
    return f"- [{n['kind']}] {n['about']} Evidence: {n['evidence'] or NO_EVIDENCE} ({where})"


def map_notes_text(entries: List[Dict[str, Any]]) -> str:
    if not entries:
        return MAP_NOTES_NONE
    rank = {k: i for i, k in enumerate(MAP_NOTE_ORDER)}
    ordered = sorted(entries, key=lambda n: (rank.get(n["kind"], len(rank)), -_epoch(n.get("at")),
                                             n.get("run") is not None, n.get("run") or "", -int(n.get("loop") or 0)))
    lines: List[str] = []
    size = 0
    for n in ordered:
        line = map_notes_line(n, n.get("run"))
        if len(lines) >= MAP_NOTES_MAX or size + len(line) + (1 if lines else 0) > MAP_NOTES_MAX_CHARS:
            break
        lines.append(line)
        size += len(line) + (1 if len(lines) > 1 else 0)
    rest = len(ordered) - len(lines)
    if rest:
        lines.append(f"(and {rest} more notes not shown)")
    return "\n".join(lines)


def _epoch(text: Any) -> float:
    from datetime import datetime
    try:
        return datetime.fromisoformat(str(text).replace("Z", "+00:00")).timestamp()
    except (TypeError, ValueError):
        return 0.0


def task_finished_at(task_dir: Path) -> Optional[str]:
    tries = read_json(Path(task_dir) / "attempts.json", []) or []
    return (tries[-1] or {}).get("at") if tries else None


def parse_revision(text: str, n: int) -> Optional[Dict[str, Any]]:
    obj = last_json(text)
    if not isinstance(obj, dict):
        return None
    action = str(obj.get("action") or "").strip().upper()
    if action not in ("REVISE", "DROP"):
        return None
    items = obj.get("questions") if isinstance(obj.get("questions"), list) else []
    qs = [q for q in (clean(x) for x in items) if q][:n] if action == "REVISE" else []
    if action == "REVISE" and not qs:
        return None
    return {"action": action, "diagnosis": str(obj.get("diagnosis") or "").strip(), "questions": qs}


def resolve_dir(text: str) -> Path:
    p = Path(text).expanduser()
    if p.is_absolute() or p.exists():
        return p.resolve()
    return config.PKG_ROOT / p


def create_run(cfg: Dict[str, Any], name: str, *, start_from: Optional[Path] = None,
               topic: Optional[Path] = None, lessons_from: Optional[List[str]] = None,
               log: Callable[[str], None] = print, warn: bool = True, explore_with: Optional[str] = None) -> Path:
    mode = explore_with or config.explore_with(cfg)
    if mode not in config.EXPLORE_WITH:
        raise config.ConfigError(f"Exploration mode must be one of {', '.join(config.EXPLORE_WITH)}, got '{mode}'")
    if not re.match(r"^[A-Za-z0-9][A-Za-z0-9_.-]{0,63}$", name):
        raise config.ConfigError("Run name must use only letters, digits, dots, underscores, and hyphens (e.g., my-run-01)")
    run_dir = config.runs_dir(cfg) / name
    if (run_dir / "run.json").exists():
        raise config.ConfigError(f"Run '{name}' already exists")
    if mode != "explorer":
        bad = inner.baseline_problems(cfg)
        if bad:
            raise config.ConfigError("Configuration errors:\n  - " + "\n  - ".join(bad))
    prompts = PromptSet.load(config.prompts_dir(cfg), cfg["loop"]["explorers"])
    problems = prompts.problems(cfg)
    if mode != "explorer":
        problems += InnerPrompts.load(config.prompts_dir(cfg)).problems()
        if inner.tree_hash(inner.engine_dir(cfg)) is None:
            problems.append(f"Engine not found: no ramulus/ directory under {inner.engine_dir(cfg)} (setting inner.engine_dir)")
    if problems:
        raise TemplateError("Prompt file errors:\n  - " + "\n  - ".join(problems))
    src = Path(topic) if topic is not None else topics.default_dir(cfg)
    pack, warnings = topics.load(src, config.prompts_dir(cfg))
    for other in lessons_from or []:
        if not (config.runs_dir(cfg) / other / "run.json").is_file():
            raise config.ConfigError(f"Run '{other}' specified in --lessons-from does not exist (searched in {config.runs_dir(cfg)})")
    imported = None
    if start_from is not None:
        data = read_json(start_from)
        items = data.get("questions") if isinstance(data, dict) else data
        imported = [q for q in (clean(x) for x in (items if isinstance(items, list) else [])) if q]
        if not imported:
            raise config.ConfigError(f"No usable questions found in {start_from} (expected a 'questions' list where each entry has at least a 'statement')")
    for w in warnings if warn else []:
        log(f"Warning (topic pack '{pack.name}'): {w}")
    if warn and not pack.has_map:
        log(f"Note: topic pack '{pack.name}' has no domain map (domain.md); all loops in this run will be free loops")
    run_dir.mkdir(parents=True, exist_ok=True)
    prompts.snapshot(run_dir / "prompts")
    if mode != "explorer":
        shutil.copytree(config.prompts_dir(cfg) / INNER_DIR, run_dir / "prompts" / INNER_DIR)
    topics.copy_into(pack, run_dir / "topic")
    run_cfg = {k: v for k, v in cfg.items() if not k.startswith("_")}
    if mode != "explorer":
        run_cfg["inner"] = dict(run_cfg.get("inner") or {}, explore_with=mode)
    write_json(run_dir / "config.json", run_cfg)
    if imported:
        write_json(run_dir / "start_questions.json", {"source": str(start_from), "questions": imported})
    copy = topics.read_pack(run_dir / "topic", pack.name)
    version = PromptSet.load(run_dir / "prompts", cfg["loop"]["explorers"], topic=copy).scoring_version(cfg)
    meta = {
        "name": name, "created_at": now_iso(), "qloop_version": __version__,
        "models": {r: config.role_model(cfg, r) for r in config.ROLES},
        "efforts": {r: config.role_effort(cfg, r) for r in config.ROLES},
        "scoring_version": version, "prompts_version": "p" + prompts.version(),
        "topic": {"name": pack.name, "source": str(pack.root), "pack_version": copy.version},
        "lessons_from": list(lessons_from or []),
        "start_from": str(start_from) if start_from else None, "changes": []}
    if mode != "explorer":
        meta["inner"] = {"explore_with": mode, "settings": inner.settings(run_cfg),
                         "overrides": inner.overrides(run_cfg, "probe", run_dir), "engine": inner.engine_info(run_cfg),
                         "prompts_version": "p" + InnerPrompts.load(run_dir / "prompts").version()}
    write_json(run_dir / "run.json", meta)
    log(f"Created run '{name}': topic pack '{pack.name}' (version {copy.version}), scoring version {version}; "
        f"prompts and topic pack copied to {run_dir}"
        + (f"; exploration mode: {EXPLORE_LABELS[mode]}" if mode != "explorer" else ""))
    return run_dir


EXPLORE_LABELS = {
    "explorer": "single explorer",
    "ramulus": "inner probe (Ramulus engine)",
    "both": "single explorer and inner probe in parallel",
}


def explore_mode(run_dir: Path) -> str:
    meta = read_json(Path(run_dir) / "run.json", {}) or {}
    return str((meta.get("inner") or {}).get("explore_with") or "explorer")


def load_run_config(run_dir: Path) -> Dict[str, Any]:
    cfg = read_json(run_dir / "config.json")
    if not cfg:
        raise config.ConfigError(f"{run_dir} is not a valid run directory (missing config.json)")
    cfg["_path"] = str(run_dir / "config.json")
    config.check(cfg)
    return cfg


STAGE_LABELS = {
    "candidates": "proposing (listing candidates)",
    "screen": "proposing (screening candidates)",
    "propose": "proposing (sharpening question)",
    "scout": "literature scout",
    "explore": "preliminary exploration",
    "probe": "inner probe",
    "check": "verification (first check)",
    "audit": "second check",
    "judge": "scoring",
    "revise": "revision",
}
END_LABELS = {
    "rounds_done": "completed {rounds} revision rounds",
    "dropped": "reviser recommended dropping the question",
    "settled_no_followup": "question was answered and verified during exploration; reviser found no follow-up worth asking",
    "good_enough": "best score reached {stop:g}; no further revision needed",
    "below_min_score": "best score is below {min:g}; no further revision",
    "no_score": "best version has no score (missing judge results)",
    "proposer_failed": "proposer task (candidates or sharpening) produced no usable answer (failed, unreadable, or stopped via stop-task)",
    "reviser_failed": "reviser task produced no usable answer (failed, unreadable, or stopped via stop-task)",
    "duplicate": "proposed question duplicated an existing one after {n} re-proposal attempts",
    "imported_duplicate": "imported question duplicated an existing question in the pool",
}


def end_text(reason: str, cfg: Dict[str, Any], **extra: Any) -> str:
    lp = cfg.get("loop") or {}
    values = {"rounds": lp.get("rounds"), "stop": float(lp.get("stop_improving_at") or 0),
              "min": config.min_score_to_improve(cfg) or 0.0, "n": config.loop_setting(cfg, "max_reproposals")}
    values.update(extra)
    if reason == "duplicate" and not values["n"]:
        return "proposed question duplicated an existing one (loop.max_reproposals is 0; no re-proposal)"
    if reason == "rounds_done" and not values["rounds"]:
        return "scored (no revision: loop.rounds is 0)"
    return END_LABELS.get(reason, reason).format(**values)


AVOID = ('Your previous proposal duplicated a question that is already in the pool ("{title}"). Do not develop '
         'candidate {n} in the same form again: choose another candidate, or ask a different question about the same '
         'problem.')
AVOID_NO_CANDIDATE = ('Your previous proposal duplicated a question that is already in the pool ("{title}"). Choose '
                      'another candidate, or ask a different question about the same problem.')


def avoid_text(title: str, from_candidate: int) -> str:
    return (AVOID.format(title=title, n=from_candidate) if from_candidate
            else AVOID_NO_CANDIDATE.format(title=title))


class LoopRecord:
    def __init__(self, run_dir: Path, k: int, info: Dict[str, Any]):
        self.path = Path(run_dir) / "loops" / f"{loop_id(k)}.json"
        self.lock = threading.Lock()
        self.info = info
        old = read_json(self.path, {}) or {}
        self.data: Dict[str, Any] = dict({x: v for x, v in info.items() if x != "seed_text"}, loop=k, lid=loop_id(k),
                                         candidates=None, screen=None, developed=None, discarded=[],
                                         map_notes=old.get("map_notes") or [], map_notes_task=old.get("map_notes_task"),
                                         map_notes_at=old.get("map_notes_at"),
                                         proposals=[], revisions=[], versions=[], stage=old.get("stage"),
                                         current=old.get("current"), end=None)

    def save(self) -> None:
        with self.lock:
            self.data["updated_at"] = now_iso()
            write_json(self.path, self.data)

    def stage(self, stage: str, qid: Optional[str]) -> None:
        with self.lock:
            self.data.update(stage=stage, current=qid)
        self.save()

    def version(self, qid: str) -> None:
        with self.lock:
            if qid not in self.data["versions"]:
                self.data["versions"].append(qid)
        self.save()

    def candidates(self, task: str, cands: List[Dict[str, Any]], wanted: int, discarded: List[Dict[str, Any]]) -> None:
        with self.lock:
            self.data["candidates"] = {"task": task, "wanted": wanted, "got": len(cands), "items": cands,
                                       "note": None if len(cands) >= wanted else
                                       f"Proposer returned only {len(cands)} candidates (requested {wanted}); proceeding anyway"}
            self.data["discarded"] = list(discarded)
        self.save()

    def map_notes(self, task: Optional[str], notes: List[Dict[str, str]], at: Optional[str]) -> None:
        with self.lock:
            self.data.update(map_notes=list(notes), map_notes_task=task if notes else None,
                             map_notes_at=at if notes else None)
        self.save()

    def screen(self, task: Optional[str], screen: Optional[Dict[str, Any]], why: Optional[str] = None) -> None:
        notes = {"off": "loop.screen is set to false",
                 "failed": "screening task produced no usable answer; step skipped"}
        with self.lock:
            self.data["screen"] = dict(screen or {}, task=task, done=screen is not None,
                                       note=None if screen else notes.get(why or "", why))
        self.save()

    def developed(self, n: Optional[int], qid: Optional[str], undeveloped: List[Dict[str, Any]]) -> None:
        with self.lock:
            self.data["developed"] = {"candidate": n or None, "qid": qid}
            self.data["discarded"] = [d for d in self.data.get("discarded") or []
                                      if d.get("source") != "not developed"] + list(undeveloped)
        self.save()

    def proposal(self, task: str, qid: str, duplicate_of: Optional[str], discarded: List[Dict[str, Any]],
                 from_candidate: Optional[int] = None) -> None:
        with self.lock:
            self.data["proposals"] = [p for p in self.data["proposals"] if p["task"] != task] + [
                {"task": task, "qid": qid, "duplicate_of": duplicate_of, "discarded": discarded,
                 "from_candidate": from_candidate}]
        if not duplicate_of:
            self.version(qid)
        else:
            self.save()

    def revision(self, n: int, task: str, parent: str, action: str, children: List[str], duplicates: Dict[str, str]) -> None:
        with self.lock:
            self.data["revisions"] = [r for r in self.data["revisions"] if r["n"] != n] + [
                {"n": n, "task": task, "parent": parent, "action": action, "children": children,
                 "duplicates": duplicates}]
            for c in children:
                if c not in duplicates and c not in self.data["versions"]:
                    self.data["versions"].append(c)
        self.save()

    def end(self, reason: str, text: str) -> None:
        with self.lock:
            self.data.update(end={"reason": reason, "text": text, "at": now_iso()}, stage="done", current=None)
        self.save()


class Loop:
    def __init__(self, run_dir: Path, cfg: Dict[str, Any], runner: Runner, log: Callable[[str], None] = print):
        self.dir, self.cfg, self.runner, self.log = Path(run_dir), cfg, runner, log
        check_resumable(self.dir)
        self.meta = read_json(self.dir / "run.json", {})
        self.pack = topics.run_pack(self.dir)
        if self.pack is None:
            raise config.ConfigError(f"{self.dir} is missing its topic pack snapshot topic/")
        self.prompts = PromptSet.load(self.dir / "prompts", cfg["loop"]["explorers"], topic=self.pack)
        problems = self.prompts.problems(cfg)
        if problems:
            raise TemplateError("Errors in this run's prompt snapshot:\n  - " + "\n  - ".join(problems))
        self.version = self.prompts.scoring_version(cfg)
        self.store = Store(self.dir)
        self.scope = "loop"
        self.explore_with = explore_mode(self.dir)
        self.map = self.pack.map
        self.plan: List[Dict[str, Any]] = []
        self.explorer = Explorer(self)
        self.scorer = Scorer(self, self.prompts, self.version, self.scope)
        self.lp = cfg["loop"]
        self.records: Dict[int, LoopRecord] = {}
        self.imported: List[str] = []
        self._board = threading.Lock()

    def state(self, **fields: Any) -> None:
        st = read_json(self.dir / "state.json", {})
        st.update(fields, updated_at=now_iso())
        write_json(self.dir / "state.json", st)

    def _check_stop(self) -> None:
        if self.runner.stop_exc is not None:
            raise self.runner.stop_exc

    def note_stage(self, q: Dict[str, Any], stage: str) -> None:
        rec = self.records.get(q.get("loop"))
        if rec is not None:
            rec.stage(stage, q["qid"])

    def info(self, k: int) -> Dict[str, Any]:
        if k > len(self.plan):
            self.plan = topics.loop_plan(self.cfg, self.map, max(k, config.loops(self.cfg)), len(self.imported))
        p = self.plan[k - 1]
        return {"kind": p["kind"], "mode": p["mode"], "direction": p["direction"], "focus": p["focus"],
                "angle": p["angle"], "seed": p["seed"], "seed_text": p["seed_text"] or NO_SEED}

    def lessons(self) -> str:
        others = [config.runs_dir(self.cfg) / name for name in self.meta.get("lessons_from") or []]
        return lessons_text(self.dir, None, [o for o in others if o.is_dir()], self.version, self.prompts.judges(),
                            self.prompts.rubric())

    def existing_listing(self) -> str:
        existing = [q for q in self.store.all() if not q.get("duplicate_of")]
        listing = "\n".join(f"- {q['title']}" for q in existing) or "None yet."
        dropped = discarded_all(self.dir)
        if dropped:
            listing += "\nDiscarded candidates:\n" + "\n".join(f"- {d['title']}" for d in dropped)
        return listing

    def _base(self, role: str) -> Dict[str, Any]:
        cfg = self.cfg
        minutes = config.timeout(cfg, role)
        return {**config.time_values(cfg, minutes),
                "network_rule": network_rule(config.web_search(cfg, role), config.shell_network(cfg, role))}

    def _common(self, info: Dict[str, Any], role: str) -> Dict[str, Any]:
        if info.get("mode") == "free":
            return dict(self._base(role), domain=FREE_DOMAIN, focus=FREE_FOCUS)
        return dict(self._base(role), domain=self.map.get("domain") or "(no description given)", focus=info["focus"])

    def kind_rule(self, info: Dict[str, Any]) -> str:
        return loop_kind_rule(info["kind"], self.prompts.topic_values.get("kinds", ""))

    def map_notes_entries(self, k: int) -> List[Dict[str, Any]]:
        out = [dict(n, run=None) for n in map_notes_all(self.dir) if n.get("loop") != k]
        for name in self.meta.get("lessons_from") or []:
            other = config.runs_dir(self.cfg) / name
            meta = read_json(other / "run.json", {}) or {}
            if ((meta.get("topic") or {}).get("name")) == self.pack.name:
                out += [dict(n, run=name) for n in map_notes_all(other)]
        return out

    def candidates_spec(self, k: int, info: Dict[str, Any]) -> TaskSpec:
        cfg = self.cfg
        free = info.get("mode") == "free"
        empirical = info["kind"] == "E"
        n_c = config.loop_setting(cfg, "candidates")
        prompt = self.prompts.render("proposer.md", dict(
            self._common(info, "proposer"), angle=info["angle"] or NO_ANGLE, seed_problem=info["seed_text"],
            existing_questions=self.existing_listing(), lessons=self.lessons(), task_number=k,
            task_count=config.loops(cfg), kind_rule=self.kind_rule(info), compute_note=gpu.compute_note(cfg),
            n_candidates=n_c, map_notes=FREE_MAP_NOTES if free else map_notes_text(self.map_notes_entries(k))))
        return TaskSpec(task_id=f"{self.scope}/{loop_id(k)}/candidates-1", prompt=prompt, role="proposer",
                        timeout_minutes=config.timeout(cfg, "proposer"), check=lambda t: len(parse_candidates(t)) > 0,
                        expect={"n_candidates": n_c, "empirical": 1 if empirical else 0, "free": 1 if free else 0},
                        meta={"loop": k, "mode": info.get("mode"), "direction": info.get("direction"),
                              "focus": info["focus"], "angle": info["angle"], "kind": info["kind"]})

    def screen_spec(self, k: int, info: Dict[str, Any], cands: List[Dict[str, Any]]) -> TaskSpec:
        cfg = self.cfg
        n = len(cands)
        prompt = self.prompts.render("screen.md", dict(
            self._base("judge"), candidates=candidates_text(cands), n_candidates=n,
            rubric=self.prompts.rubric().render(["S", "I", "F"])))
        return TaskSpec(task_id=f"{self.scope}/{loop_id(k)}/screen-1", prompt=prompt, role="judge", kind="screen",
                        timeout_minutes=config.timeout(cfg, "judge"), check=lambda t: parse_screen(t, n) is not None,
                        expect={"n": n}, estimate_usd=config.task_estimate(cfg, "screen"),
                        meta={"loop": k, "mode": info.get("mode")})

    def sharpen_spec(self, k: int, attempt: int, info: Dict[str, Any], cands: List[Dict[str, Any]],
                     screen: Optional[Dict[str, Any]], notes: Optional[str], avoid: str, start: Path) -> TaskSpec:
        cfg = self.cfg
        free = info.get("mode") == "free"
        empirical = info["kind"] == "E"
        prompt = self.prompts.render("sharpen.md", dict(
            self._common(info, "proposer"), candidates=candidates_text(cands), screen=screen_text(screen),
            proposer_notes=notes or "(the proposer left no notes)", existing_questions=self.existing_listing(),
            lessons=self.lessons(), avoid=avoid, n_candidates=len(cands), kind_rule=self.kind_rule(info),
            compute_note=gpu.compute_note(cfg)))
        return TaskSpec(task_id=f"{self.scope}/{loop_id(k)}/propose-{attempt}", prompt=prompt, role="proposer",
                        kind="sharpen", timeout_minutes=config.timeout(cfg, "proposer"),
                        check=lambda t: len(parse_proposals(t)) > 0, start_files=start,
                        expect={"n": 1, "empirical": 1 if empirical else 0, "free": 1 if free else 0,
                                "n_candidates": len(cands)},
                        estimate_usd=config.task_estimate(cfg, "sharpen"),
                        meta={"loop": k, "attempt_no": attempt, "mode": info.get("mode"),
                              "direction": info.get("direction"), "focus": info["focus"], "angle": info["angle"],
                              "kind": info["kind"]})

    def lineage_text(self, q: Dict[str, Any]) -> str:
        chain, cur = [], q
        while cur.get("parent"):
            parent = self.store.get(cur["parent"])
            if not parent:
                break
            chain.append((parent, cur))
            cur = parent
        out = []
        for parent, child in reversed(chain):
            s = self.store.scores(parent["qid"], self.version) or {}
            sc = f"{s['score']:.1f}" if s.get("score") is not None else "not scored"
            out.append(f"VERSION {parent['qid']} (revision {parent.get('round')}), combined score {sc}, "
                       f"status {s.get('status') or 'unknown'}:\n"
                       f"PROBLEM: {uncut(parent.get('problem') or NOT_STATED, 'problem')}\n"
                       f"{parent['title']}: {uncut(parent['statement'], 'statement')}\n"
                       f"Change made to get {child['qid']}: {child.get('change_note') or '(not stated)'}")
        tries = [c for c in self.store.all() if c.get("parent") == q["qid"]]
        for c in tries:
            s = self.store.scores(c["qid"], self.version) or {}
            sc = f"{s['score']:.1f}" if s.get("score") is not None else "not scored"
            out.append(f"AN EARLIER REVISION OF THE CURRENT VERSION, {c['qid']} (revision {c.get('round')}), "
                       f"scored {sc} (the current version is still the best of its line):\n"
                       f"PROBLEM: {uncut(c.get('problem') or NOT_STATED, 'problem')}\n"
                       f"{c['title']}: {uncut(c['statement'], 'statement')}\n"
                       f"Change it made: {c.get('change_note') or '(not stated)'}")
        return "\n\n".join(out) if out else "None: this is the first version of the question."

    def reviser_spec(self, k: int, n: int, q: Dict[str, Any]) -> TaskSpec:
        expl = self.store.exploration(q["qid"])
        scores = self.store.scores(q["qid"], self.version)
        nv = self.lp["variants_per_revision"]
        cfg = self.cfg
        minutes = config.timeout(cfg, "reviser")
        prompt = self.prompts.render("reviser.md", {
            "question": card(q, with_why=True), "record": record_text(expl, suggestions=True),
            "judgements": judgements_text(scores), "lineage": self.lineage_text(q),
            "rubric": self.prompts.rubric().render(), "n_variants": nv, "compute_note": gpu.compute_note(cfg),
            "proposer_notes": self.store.notes_prompt(q["qid"]),
            **config.time_values(cfg, minutes),
            "network_rule": network_rule(config.web_search(cfg, "reviser"), config.shell_network(cfg, "reviser"))})
        return TaskSpec(task_id=f"{self.scope}/{loop_id(k)}/revise-{n}", prompt=prompt, role="reviser",
                        timeout_minutes=minutes, check=lambda t: parse_revision(t, nv) is not None,
                        expect={"n": nv}, meta={"loop": k, "revision": n, "parent": q["qid"]})

    def versions(self, k: int) -> List[Dict[str, Any]]:
        return [q for q in self.store.all() if q.get("loop") == k and not q.get("duplicate_of")]

    def best(self, k: int) -> Optional[Dict[str, Any]]:
        scored = []
        for q in self.versions(k):
            s = self.store.scores(q["qid"], self.version)
            if s and s.get("score") is not None:
                scored.append((-float(s["score"]), q["qid"], q))
        return sorted(scored, key=lambda x: (x[0], x[1]))[0][2] if scored else None

    def end_reason(self, best: Optional[Dict[str, Any]], revised: int) -> Optional[str]:
        if best is None:
            return "no_score"
        score = float((self.store.scores(best["qid"], self.version) or {}).get("score") or 0.0)
        if score >= float(self.lp["stop_improving_at"]):
            return "good_enough"
        floor = config.min_score_to_improve(self.cfg)
        if floor is not None and score < floor:
            return "below_min_score"
        if revised >= int(self.lp["rounds"]):
            return "rounds_done"
        return None

    def process_one(self, qid: str) -> bool:
        q = self.store.get(qid)
        expl = self.explorer.run(q)
        if expl is None:
            return False
        return self.scorer.run(q, expl) is not None

    def process(self, qids: List[str]) -> bool:
        if len(qids) == 1:
            return self.process_one(qids[0])
        res = parallel(self.runner, self.process_one, qids)
        return all(res.get(i) for i in range(len(qids)))

    def import_start(self) -> List[str]:
        start = read_json(self.dir / "start_questions.json")
        if not start:
            return []
        items = [dict(x, loop=i) for i, x in enumerate(start["questions"], 1)]
        return self.store.add("start_questions", items, float(self.lp["dedupe_threshold"]), round=0,
                              origin="imported", parent=None, source_task=None)

    def _end(self, k: int, rec: LoopRecord, reason: str, **extra: Any) -> None:
        text = end_text(reason, self.cfg, **extra)
        rec.end(reason, text)
        self.log(f"Loop {k} finished: {text}")
        with self._board:
            try:
                from .report import write_leaderboard
                write_leaderboard(self.dir, self.version)
            except OSError:
                pass

    def propose(self, k: int, rec: LoopRecord) -> Optional[str]:
        info = rec.info
        rec.stage("candidates", None)
        cspec = self.candidates_spec(k, info)
        res = self.runner.run(cspec)
        if res is None:
            self._check_stop()
            return None
        if not res.get("usable"):
            rec.map_notes(None, [], None)
            self._end(k, rec, "proposer_failed")
            return None
        text = answer_text(res)
        cands = parse_candidates(text)
        wanted = config.loop_setting(self.cfg, "candidates")
        rec.candidates(cspec.task_id, cands, wanted,
                       [dict(d, task=cspec.task_id, loop=k, source="proposer") for d in parse_discarded(text)])
        rec.map_notes(cspec.task_id, parse_map_notes(text), task_finished_at(self.dir / "tasks" / cspec.task_id))
        write_map_notes(self.dir)
        if len(cands) < wanted:
            self.log(f"Loop {k}: proposer returned only {len(cands)} candidates (requested {wanted}); proceeding anyway")
        home = self.dir / "tasks" / cspec.task_id / "home"
        notes = read_notes_file(home / "GAPS.md")
        screen = None
        if config.loop_switch(self.cfg, "screen"):
            rec.stage("screen", None)
            sspec = self.screen_spec(k, info, cands)
            sharpened = (self.dir / "tasks" / self.scope / loop_id(k) / "propose-1" / "result.json").is_file()
            sres = (self.runner.result(sspec) or {}) if sharpened else self.runner.run(sspec)
            if sres is None:
                self._check_stop()
                return None
            screen = parse_screen(answer_text(sres), len(cands)) if sres.get("usable") else None
            rec.screen(sspec.task_id, screen, None if screen else "failed")
            if screen is None:
                self.log(f"Loop {k}: screening produced no usable answer; skipping screen so proposer selects a candidate directly")
        else:
            rec.screen(None, None, "off")
        tries = 1 + config.loop_setting(self.cfg, "max_reproposals")
        threshold = float(self.lp["dedupe_threshold"])
        avoid = ""
        for t in range(1, tries + 1):
            rec.stage("propose", None)
            spec = self.sharpen_spec(k, t, info, cands, screen, notes, avoid, home)
            res = self.runner.run(spec)
            if res is None:
                self._check_stop()
                return None
            if not res.get("usable"):
                self._end(k, rec, "proposer_failed")
                return None
            qs = parse_proposals(answer_text(res))[:1]
            fc = int(qs[0].get("from_candidate") or 0)
            if fc not in {c["n"] for c in cands}:
                fc = 0
            qs[0]["from_candidate"] = fc
            qid = self.store.add(spec.task_id, qs, threshold, round=0, loop=k, origin="proposer", parent=None,
                                 source_task=spec.task_id, focus=info["focus"],
                                 screen_view=screen_view(screen, fc) if fc else None)[0]
            self.store.save_notes(qid, read_notes_file(self.dir / "tasks" / spec.task_id / "home" / "GAPS.md") or notes)
            dup = (self.store.get(qid) or {}).get("duplicate_of")
            rec.proposal(spec.task_id, qid, dup, [], from_candidate=fc or None)
            if not dup:
                rec.developed(fc, qid, self.undeveloped(k, cspec.task_id, cands, screen, fc))
                return qid
            if t < tries:
                title = (self.store.get(dup) or {}).get("title") or dup
                avoid = avoid_text(title, fc)
                self.log(f"Loop {k}: {qid} duplicates {dup}; re-sharpening (attempt {t + 1})")
        rec.developed(None, None, self.undeveloped(k, cspec.task_id, cands, screen, 0))
        self._end(k, rec, "duplicate", n=tries - 1)
        return None

    @staticmethod
    def undeveloped(k: int, task: str, cands: List[Dict[str, Any]], screen: Optional[Dict[str, Any]],
                    developed: int) -> List[Dict[str, Any]]:
        out = []
        for c in cands:
            if c["n"] == developed:
                continue
            view = screen_view(screen, c["n"]) or {}
            out.append({"title": c["title"], "reason": view.get("objection") or c.get("objection") or "",
                        "task": task, "loop": k, "candidate": c["n"], "source": "not developed"})
        return out

    def revise(self, k: int, rec: LoopRecord, n: int, best: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        task_id = f"{self.scope}/{loop_id(k)}/revise-{n}"
        recorded = ((read_json(self.dir / "tasks" / task_id / "task.json", {}) or {}).get("meta") or {}).get("parent")
        parent = self.store.get(recorded) if recorded else None
        parent = parent or best
        rec.stage("revise", parent["qid"])
        spec = self.reviser_spec(k, n, parent)
        res = self.runner.run(spec)
        if res is None:
            self._check_stop()
            return None
        if not res.get("usable"):
            return {"action": "FAILED", "children": [], "parent": parent["qid"]}
        rev = parse_revision(answer_text(res), self.lp["variants_per_revision"])
        children: List[str] = []
        if rev["action"] == "REVISE":
            children = self.store.add(spec.task_id, rev["questions"], float(self.lp["dedupe_threshold"]), round=n,
                                      loop=k, origin="reviser", parent=parent["qid"],
                                      lineage=parent.get("lineage") or parent["qid"], source_task=spec.task_id,
                                      diagnosis=rev["diagnosis"])
            for c in children:
                self.store.save_notes(c, self.store.notes(parent["qid"]))
        dups = {c: (self.store.get(c) or {}).get("duplicate_of") for c in children}
        dups = {c: d for c, d in dups.items() if d}
        write_json(self.store.path(parent["qid"]) / "revisions" / f"r{n}.json",
                   {"round": n, "loop": k, "action": rev["action"], "diagnosis": rev["diagnosis"], "children": children,
                    "duplicates": dups, "task": spec.task_id})
        rec.revision(n, spec.task_id, parent["qid"], rev["action"], children, dups)
        return {"action": rev["action"], "children": [c for c in children if c not in dups], "parent": parent["qid"]}

    def run_loop(self, k: int) -> None:
        rec = LoopRecord(self.dir, k, self.info(k))
        self.records[k] = rec
        rec.save()
        if k <= len(self.imported):
            qid = self.imported[k - 1]
            dup = (self.store.get(qid) or {}).get("duplicate_of")
            rec.proposal("start_questions", qid, dup, [])
            if dup:
                self._end(k, rec, "imported_duplicate")
                return
        else:
            qid = self.propose(k, rec)
            if qid is None:
                return
        if not self.process([qid]):
            self._check_stop()
            return
        revised = 0
        while True:
            best = self.best(k)
            reason = self.end_reason(best, revised)
            if reason:
                self._end(k, rec, reason)
                return
            revised += 1
            out = self.revise(k, rec, revised, best)
            if out is None:
                return
            if out["action"] == "FAILED":
                self._end(k, rec, "reviser_failed")
                return
            if out["action"] == "DROP":
                solved = (self.store.exploration(out["parent"]) or {}).get("status") in SOLVED
                self._end(k, rec, "settled_no_followup" if solved else "dropped")
                return
            if out["children"] and not self.process(out["children"]):
                self._check_stop()
                return

    def run(self) -> List[Dict[str, Any]]:
        from .report import write_leaderboard
        n = config.loops(self.cfg)
        self.imported = self.import_start()
        self.plan = topics.loop_plan(self.cfg, self.map, n, len(self.imported))
        self.state(stage="loops", loops=n)
        rounds = int(self.lp["rounds"])
        self.log(f"Starting {n} question loops in parallel (one question per loop, "
                 + (f"up to {rounds} revision rounds" if rounds else "no revisions")
                 + f"; up to {self.cfg['parallel']} concurrent Codex tasks)")
        free = [p["k"] for p in self.plan if p["mode"] == "free"]
        if free and not self.pack.has_map:
            self.log("Topic pack has no domain map (domain.md); all loops are free loops")
        elif free:
            if len(free) == 1:
                self.log(f"Loop {topics.ranges_text(free)} is a free loop (proposer does not see the map)")
            else:
                self.log(f"Loops {topics.ranges_text(free)} are free loops (proposer does not see the map)")
        try:
            parallel(self.runner, self.run_loop, list(range(1, n + 1)), workers=n)
            self._check_stop()
        finally:
            write_discarded(self.dir)
            write_map_notes(self.dir)
        self.state(stage="done", loops=n)
        return write_leaderboard(self.dir, self.version)
