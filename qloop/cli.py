"""Command line: ``./qloop.sh <command>``. Run ``./qloop.sh -h`` for the command list."""
from __future__ import annotations

import argparse
import fcntl
import math
import os
import re
import signal
import sys
import threading
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from . import __version__, config
from .config import ConfigError
from .templates import PromptSet, TemplateError
from .util import fmt_score, now_iso, read_json, write_json, write_text


_LOG_LOCK = threading.Lock()


def log(msg: str) -> None:
    try:
        with _LOG_LOCK:
            sys.stdout.write(f"{msg}\n")
            sys.stdout.flush()
    except OSError:
        try:
            devnull = os.open(os.devnull, os.O_WRONLY)
            os.dup2(devnull, sys.stdout.fileno())
        except (OSError, ValueError):
            pass


def find_run(cfg: Dict[str, Any], name: Optional[str]) -> Path:
    base = config.runs_dir(cfg)
    if name:
        d = base / name
        if not (d / "run.json").exists():
            raise ConfigError(f"No run named {name!r} under {base}")
        return d
    runs = [p for p in base.iterdir() if (p / "run.json").exists()] if base.is_dir() else []
    if not runs:
        raise ConfigError(f"No runs found under {base}: start one with ./qloop.sh run --name <name>")
    return max(runs, key=lambda p: max((p / f).stat().st_mtime for f in ("run.json", "state.json") if (p / f).exists()))


class RunLock:
    def __init__(self, run_dir: Path):
        self.path = Path(run_dir) / ".lock"
        self.fd: Optional[int] = None

    def __enter__(self):
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.fd = os.open(self.path, os.O_RDWR | os.O_CREAT, 0o644)
        try:
            fcntl.flock(self.fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            os.close(self.fd)
            self.fd = None
            raise Busy(f"Another command is currently operating on {self.path.parent.name}; wait for it to finish")
        return self

    def __exit__(self, *exc):
        if self.fd is not None:
            fcntl.flock(self.fd, fcntl.LOCK_UN)
            os.close(self.fd)
        return False


class Busy(Exception):
    pass


def confirm(question: str, yes: bool) -> bool:
    if yes:
        return True
    if not sys.stdin.isatty():
        log("This command incurs API costs: verify the plan and re-run with --yes.")
        return False
    try:
        return input(question + " [y/N] ").strip().lower() in ("y", "yes")
    except EOFError:
        return False


def _sigterm(signum, frame):
    raise KeyboardInterrupt


UNLIMITED_WORDS = {"none", "null", "no", "inf", "unlimited"}


def cap_arg(kind):
    def cap(text: str):
        t = str(text).strip().lower()
        if t in UNLIMITED_WORDS:
            return math.inf
        try:
            v = kind(t)
        except ValueError:
            v = 0
        if v <= 0:
            raise argparse.ArgumentTypeError(f"must be a positive number or 'none' (unlimited), got {text!r}")
        return v
    return cap


def cap_value(v):
    return None if v is None or (isinstance(v, float) and math.isinf(v)) else v


def cap_shown(v, unit: str = "USD") -> str:
    return "unlimited" if v is None else f"{v:g} {unit}"


def _width(text: str) -> int:
    import unicodedata
    return sum(2 if unicodedata.east_asian_width(c) in ("W", "F") else 1 for c in str(text))


def table_lines(rows: List[List[str]]) -> List[str]:
    widths = [max(_width(r[i]) for r in rows) for i in range(len(rows[0]))]
    return ["  ".join(c + " " * (widths[i] - _width(c)) for i, c in enumerate(r)).rstrip() for r in rows]


PLAN_KINDS = ("proposer", "screen", "sharpen", "scout", "explorer", "inner_setup", "inner_job", "inner_report",
              "checker", "auditor", "judge", "reviser")
PLAN_LABELS = {"proposer": "Proposer: candidates", "screen": "Screen (impact judge)", "sharpen": "Proposer: sharpen",
               "scout": "Literature scout", "explorer": "Preliminary explorer", "checker": "Checker (first check)",
               "auditor": "Auditor (second check)", "reviser": "Reviser", "inner_setup": "Inner probe: setup",
               "inner_job": "Inner probe: research job", "inner_report": "Inner probe: report"}
INNER_PLAN_ROLE = {"inner_setup": "problem_setup", "inner_job": "constructor"}


def estimate(cfg: Dict[str, Any], prompts: PromptSet, n_start: Optional[int] = None,
             pmap: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    from . import topic as topics
    lp = cfg["loop"]
    rounds, variants = int(lp["rounds"]), int(lp["variants_per_revision"])
    n_loops = config.loops(cfg)
    imported = min(n_start, n_loops) if n_start is not None else 0
    per_loop = 1 + rounds * variants
    nq = n_loops * per_loop
    own = n_loops - imported
    plan = topics.loop_plan(cfg, pmap, n_loops, imported)
    theory = sum(1 for p in plan if p["kind"] != "E")
    ex = len(lp["explorers"])
    checks = bool(lp.get("check_claims", True))
    judges = prompts.judges()
    samples = sum(j.samples for j in judges)
    mode = config.explore_with(cfg)
    ist = config.inner_settings(cfg)
    budget = ist["probe_tasks"]
    ex_rows = in_rows = aud_rows = 0
    for p in plan:
        empirical = p["kind"] == "E"
        to_inner = mode != "explorer" and not (empirical and "E" in (ist["skip_types"] or []))
        rows_e = ex * per_loop if (mode != "ramulus" or not to_inner) else 0
        rows_i = per_loop if to_inner else 0
        ex_rows += rows_e
        in_rows += rows_i
        if not empirical:
            aud_rows += rows_e + rows_i
    tasks = {"proposer": own, "screen": own if config.loop_switch(cfg, "screen") else 0, "sharpen": own,
             "scout": nq, "explorer": ex_rows, "checker": ex_rows + in_rows if checks else 0,
             "auditor": aud_rows if checks and config.loop_switch(cfg, "second_check") else 0,
             "judge": nq * samples, "reviser": n_loops * rounds}
    if mode != "explorer":
        tasks.update(inner_setup=in_rows, inner_job=in_rows * (15 if budget is None else int(budget)),
                     inner_report=in_rows)
    usd = {k: n * inner_each(cfg, k) for k, n in tasks.items() if k != "judge"}
    by_judge = {j.name: {"tasks": nq * j.samples, "settings": j.settings(cfg),
                         "each": config.task_estimate(cfg, "judge", j.settings(cfg)["model"])} for j in judges}
    for v in by_judge.values():
        v["usd"] = v["tasks"] * v["each"]
    usd["judge"] = sum(v["usd"] for v in by_judge.values())
    return {"loops": n_loops, "imported": imported, "questions": nq, "tasks": tasks, "usd": usd, "by_judge": by_judge,
            "theory_loops": theory, "total_tasks": sum(tasks.values()), "total_usd": round(sum(usd.values()), 2),
            "plan": plan, "explore_with": mode, "inner_questions": in_rows}


def inner_each(cfg: Dict[str, Any], kind: str) -> float:
    role = INNER_PLAN_ROLE.get(kind)
    if role:
        try:
            return config.task_estimate(cfg, kind, config.inner_model(cfg, role))
        except ConfigError:
            pass
    return config.task_estimate(cfg, kind)


def inner_switch_lines(cfg: Dict[str, Any]) -> List[str]:
    from . import inner
    ist = config.inner_settings(cfg)
    out = []
    files, ctx = inner.probe_baselines(cfg)
    stmt = inner.statement_baseline(cfg)
    if stmt and not (files or ctx):
        out.append('Baselines: question statement only, no literature (inner.probe_baselines is ["statement"]: '
                   "the question statement is written to problem-statement.md as the sole baseline document; "
                   "the engine requires at least one baseline document).")
    elif files or ctx:
        out.append("Probe baseline documents handed to the engine (inner.probe_baselines; treated as established material): "
                   + ", ".join((["question statement (statement)"] if stmt else []) + [f.name for f in files]
                               + (["question background document (context)"] if ctx else [])) + ".")
    else:
        out.append("Warning: " + config.EMPTY_BASELINES + ".")
    if not ist["probe_auto_approve"]:
        out.append("Probe setup requires human approval (inner.probe_auto_approve is false): after drafting, each probe "
                   "pauses until you run `./qloop.sh inner --name <run> --approve <qid> --by <name>` (or `--revise`).")
    if ist["controls"]:
        out.append("Control questions also use the run's inner exploration mode (inner.controls is true).")
    if ist["setup_fallback"]:
        out.append("If probe setup fails, the question falls back to a single explorer (inner.setup_fallback is true).")
    if not ist["require_accepted"]:
        out.append("SETTLED / CONJECTURE_ONLY claims from the reporter do not require campaign-accepted supporting nodes "
                   "(inner.require_accepted is false): claims are not downgraded and proceed to verification checks.")
    if ist["expand_auto_approve"]:
        out.append("Expansion setups auto-approve without human review (inner.expand_auto_approve is true).")
    return out


def inner_concurrency(cfg: Dict[str, Any]) -> int:
    ist = config.inner_settings(cfg)
    return int(cfg["parallel"]) + int(ist["parallel_probes"]) * (int(ist["limits"]["max_children"]) + 1)


INNER_PRICE_NOTE = (
    "Inner-layer cost estimates are approximate and based on configured per-task estimates. "
    "The research task count reflects probe_tasks; once the limit is reached, active jobs finish, "
    "so up to max_children - 1 additional jobs may complete"
)


def _yn(v: bool) -> str:
    return "yes" if v else "no"


def _limit(cfg: Dict[str, Any], role: str) -> str:
    m = config.timeout(cfg, role)
    return "none" if m is None else f"{m:g}"


def plan_rows(cfg: Dict[str, Any], prompts: PromptSet, e: Dict[str, Any]) -> List[List[str]]:
    rows = [["Task", "Model", "Effort", "Search", "Shell net", "Limit(m)", "Tasks", "Est/task($)", "Subtotal($)"]]
    for kind in PLAN_KINDS:
        if kind == "judge":
            for j in prompts.judges():
                b = e["by_judge"][j.name]
                st = b["settings"]
                rows.append([f"Judge {j.name} ({','.join(j.dims)})", st["model"], st["effort"], _yn(st["web_search"]),
                             _yn(st["shell_network"]), _limit(cfg, "judge"), str(b["tasks"]),
                             f"{b['each']:.2f}", f"{b['usd']:.1f}"])
            continue
        n = e["tasks"].get(kind, 0)
        if not n and (kind in ("screen", "auditor", "checker", "reviser", "inner_setup", "inner_job", "inner_report")
                      or (kind == "explorer" and e.get("explore_with") == "ramulus")):
            continue
        if kind in INNER_PLAN_ROLE:
            ov = config.inner_settings(cfg)
            erole = INNER_PLAN_ROLE[kind]
            ws = ov["web_search"] if ov["web_search"] is not None else config.web_search(cfg, "explorer")
            net = ov["child_network"] if ov["child_network"] is not None else config.shell_network(cfg, "explorer")
            rows.append([PLAN_LABELS[kind], config.inner_model(cfg, erole), config.inner_effort(cfg, erole), _yn(ws), _yn(net),
                         "none", str(n), f"{inner_each(cfg, kind):.2f}", f"{e['usd'][kind]:.1f}"])
            continue
        role = config.kind_role(kind)
        rows.append([PLAN_LABELS[kind], config.role_model(cfg, role), config.role_effort(cfg, role),
                     _yn(config.web_search(cfg, role)), _yn(config.shell_network(cfg, role)),
                     _limit(cfg, role), str(n), f"{config.task_estimate(cfg, kind):.2f}",
                     f"{e['usd'][kind]:.1f}"])
    return rows


def loops_text(cfg: Dict[str, Any], imported: int = 0, plan: Optional[List[Dict[str, Any]]] = None) -> str:
    from . import topic as topics
    lp = cfg["loop"]
    n = config.loops(cfg)
    plan = plan if plan is not None else topics.loop_plan(cfg, None, n, imported)
    free = [p["k"] for p in plan if p["mode"] == "free"]
    emp = [p["k"] for p in plan if p["kind"] == "E"]
    own = n - imported
    bits = []
    if free:
        bits.append(("all free loops" if len(free) == own else f"loops {topics.ranges_text(free)} are free")
                    + " (no domain map, proposer chooses type)")
    if emp:
        bits.append(("all empirical hypotheses (E)" if len(emp) == own else f"loops {topics.ranges_text(emp)} propose empirical hypotheses (E)"))
    rest = own - len(free) - len(emp)
    if not own:
        kinds = ""
    elif not bits:
        kinds = ", all proposing theory questions"
    else:
        kinds = ", " + ", ".join(bits) + (", rest proposing theory questions" if rest else "")
    head = (f"{n} question loops in parallel, 1 question each" if not imported else
            f"{n} question loops in parallel: {imported} imported question(s) (no proposer tasks)"
            + (f", plus {own} newly proposed loop(s)" if own else ""))
    rounds = int(lp["rounds"])
    return head + kinds + (f"; up to {rounds} revision round(s) per loop" if rounds else "; no revisions (use --rounds 1 to enable)")


def _cut(text: Any, n: int) -> str:
    text = re.sub(r"\s+", " ", str(text or "")).strip()
    return text if len(text) <= n else text[:n - 1] + "…"


KIND_PLAN_LABELS = {"theory": "Theory", "E": "Empirical (E)", "free": "Proposer decides", "imported": "Imported"}


def loop_table(plan: List[Dict[str, Any]]) -> List[List[str]]:
    rows = [["Loop", "Mode", "Focus", "Type"]]
    for p in plan:
        mode = {"guided": "Guided", "free": "Free", "imported": "Imported"}.get(p["mode"], p["mode"])
        if p["mode"] == "guided":
            focus = (f"{p['direction']}. " if p.get("direction") else "") + _cut(p.get("focus"), 44)
        elif p["mode"] == "free":
            focus = "– (no map; proposer chooses focus)"
        else:
            focus = "–"
        rows.append([f"L{p['k']}", mode, focus, KIND_PLAN_LABELS.get(p["kind"], p["kind"])])
    return rows


def unvisited_text(cfg: Dict[str, Any], plan: List[Dict[str, Any]], pmap: Optional[Dict[str, Any]],
                   imported: int = 0) -> Optional[str]:
    from . import topic as topics
    if not (pmap or {}).get("has_map"):
        return None
    miss = topics.unvisited(plan, pmap)
    if not miss:
        return None
    need = topics.guided_needed(cfg, len(pmap.get("focus") or []), imported)
    return f"Focus area(s) {topics.ranges_text(miss)} are not covered by this run; increase --loops to {need} to cover all"


def print_plan(cfg: Dict[str, Any], prompts: PromptSet, n_start: Optional[int] = None, pack: Any = None) -> Dict[str, Any]:
    from . import gpu
    from . import topic as topics
    pmap = pack.map if pack is not None else None
    e = estimate(cfg, prompts, n_start, pmap)
    if pack is not None:
        log(topics.summary(pack))
    log("Loop plan:")
    for line in table_lines(loop_table(e["plan"])):
        log("  " + line)
    miss = unvisited_text(cfg, e["plan"], pmap, e["imported"])
    if miss:
        log("Note: " + miss + ".")
    log(f"{loops_text(cfg, e['imported'], e['plan'])}. Up to ~{e['questions']} question(s), {e['total_tasks']} task(s):")
    for line in table_lines(plan_rows(cfg, prompts, e)):
        log("  " + line)
    unlimited = any(config.timeout(cfg, r) is None for r in config.ROLES)
    log(f"Task termination policy: {config.stop_text(cfg)}")
    if unlimited:
        log("Total wall-clock duration cannot be estimated upfront: tasks without a time limit run as long as "
            "needed (from minutes to hours); loops do not wait for one another.")
    max_usd, max_tasks = config.cap(cfg, "max_usd"), config.cap(cfg, "max_tasks")
    if max_usd is None and max_tasks is None:
        caps = "no caps set (pass --max-usd or --max-tasks to limit)"
    else:
        caps = f"spend {config.cap_text(max_usd)}, tasks {config.cap_text(max_tasks, 'tasks')} (pauses on cap)"
    log(f"Estimated total cost (configured task_estimate_usd per model): ~${e['total_usd']:.0f}; " + caps)
    log("Note: cost estimates are approximate, based on per-task estimates in the configuration. "
        "Free loops are estimated as theory loops; first and second checks are counted as if every exploration "
        "claimed a result (actual checks run only on claims); re-sharpened duplicates are excluded; "
        "tasks without a time limit run until completion.")
    if e.get("explore_with", "explorer") != "explorer":
        ist = config.inner_settings(cfg)
        from .loop import EXPLORE_LABELS
        log(f"Exploration mode: {EXPLORE_LABELS[e['explore_with']]} (skip_types: "
            f"{','.join(ist['skip_types'] or []) or 'none'} and controls use a single explorer); "
            f"{e['inner_questions']} question(s) go through the inner layer, each running 1 setup, "
            f"{'15 (default estimate when probe_tasks is unset)' if ist['probe_tasks'] is None else ist['probe_tasks']} "
            "research job(s), and 1 report.")
        log(f"With the inner layer enabled, peak concurrent Codex processes = parallel + parallel_probes * (max_children + 1) = "
            f"{cfg['parallel']} + {ist['parallel_probes']} * ({ist['limits']['max_children']} + 1) = {inner_concurrency(cfg)}.")
        log(INNER_PRICE_NOTE + ".")
        for line in inner_switch_lines(cfg):
            log(line)
    note = gpu.unchecked_note(cfg)
    if note:
        log("Note: " + note)
    legacy = config.legacy_loop_keys(cfg)
    if legacy:
        log("Note: " + config.legacy_text(legacy))
    if (max_usd is not None and e["total_usd"] > max_usd) or (max_tasks is not None and e["total_tasks"] > max_tasks):
        log("Warning: estimated cost or task count exceeds configured cap; the run will pause partway "
            "(raise the cap and re-run to resume).")
    return e


SEEDS_GONE = ("--seeds has been replaced by --topic (topic packs); legacy seed folders need brief.md and topic.md "
              "(see topics/README.md)")


def load_pack(cfg: Dict[str, Any], text: Optional[str], prompts_dir: Optional[Path] = None):
    from . import topic as topics
    pack, warnings = topics.load(topics.choose(cfg, text), prompts_dir or config.prompts_dir(cfg))
    for w in warnings:
        log(f"Warning (topic pack {pack.name}): {w}")
    return pack


def scoring_prompts(cfg: Dict[str, Any], rcfg: Dict[str, Any], run_dir: Path, prompts_arg: Optional[str],
                    topic_arg: Optional[str], default_prompts: Path):
    from . import topic as topics
    src = Path(prompts_arg) if prompts_arg else Path(default_prompts)
    name = ((read_json(Path(run_dir) / "run.json", {}) or {}).get("topic") or {}).get("name")
    note = ""
    if topic_arg:
        pack_dir, pack_name = topics.resolve(topic_arg), None
    elif name and (config.topics_root() / name).is_dir():
        pack_dir, pack_name = config.topics_root() / name, name
    else:
        pack_dir, pack_name = Path(run_dir) / "topic", name
        note = (f"No pack named {name!r} in {config.topics_root() / str(name)}; using the run's own copy"
                if name else "Using the run's own topic pack copy")
    pack, warnings = topics.load(pack_dir, src, name=pack_name)
    for w in warnings:
        log(f"Warning (topic pack {pack.name}): {w}")
    return PromptSet.load(src, rcfg["loop"]["explorers"], topic=pack), src, pack, note


def pack_line(src: Path, pack: Any, note: str = "") -> str:
    return (f"Prompts: {src}; topic pack: {pack.name} ({pack.root}, version {pack.version})"
            + (f". {note}" if note else ""))


def cmd_doctor(cfg, args) -> int:
    from . import doctor
    if args.live and not confirm("--live makes real Codex API calls: one check per configured (model, effort) pair "
                                 "plus one sandbox test (estimated under $1 total). Continue?", args.yes):
        return 2
    net_check = not args.no_net_check and os.environ.get("QLOOP_NO_NET_CHECK", "") not in ("1", "true", "yes")
    return doctor.run(cfg, live=args.live, log=log, net_check=net_check, topic=args.topic,
                      engine_doctor=bool(getattr(args, "inner", False)))


QUESTIONS_GONE = "Each loop produces one question; to generate more questions, increase --loops (loops run in parallel)"


def apply_size(cfg: Dict[str, Any], args) -> None:
    if getattr(args, "questions", None) is not None:
        raise ConfigError(QUESTIONS_GONE)
    for attr, key in (("rounds", "rounds"), ("loops", "loops")):
        val = getattr(args, attr, None)
        if val is not None:
            cfg["loop"][key] = val
    config.check(cfg)


def start_count(path: Optional[str]) -> Optional[int]:
    if not path:
        return None
    data = read_json(path)
    items = data.get("questions") if isinstance(data, dict) else data
    return len(items) if isinstance(items, list) else 0


def cmd_plan(cfg, args) -> int:
    apply_size(cfg, args)
    pack = load_pack(cfg, args.topic)
    prompts = PromptSet.load(config.prompts_dir(cfg), cfg["loop"]["explorers"], topic=pack)
    print_plan(cfg, prompts, pack=pack)
    return 0


def cmd_prompts(cfg, args) -> int:
    from . import topic as topics
    root = Path(args.dir) if args.dir else config.prompts_dir(cfg)
    pack = topics.read_pack(topics.choose(cfg, args.topic))
    perrors, pwarnings = topics.check(pack, root)
    prompts = PromptSet.load(root, cfg["loop"]["explorers"], topic=pack)
    problems = prompts.problems(cfg) + [f"Topic pack {pack.name}: {x}" for x in perrors]
    from .prepare import setup_problems
    problems += setup_problems(root)
    log(f"Prompt folder: {root}")
    for rel in sorted(prompts.files):
        log(f"  {rel}")
    n_setup = len(list((root / "setup").glob("*.md"))) if (root / "setup").is_dir() else 0
    if n_setup:
        log(f"  setup/ contains {n_setup} topic-preparation prompt(s) for `./qloop.sh topic` "
            "(excluded from question loops and scoring version)")
    log(topics.summary(pack))
    for w in pwarnings:
        log(f"Warning (topic pack {pack.name}): {w}")
    if problems:
        log("Problems found:\n  - " + "\n  - ".join(problems))
        return 2
    rubric = prompts.rubric()
    used = set(prompts.scored_topic_keys())
    titles = [topics.TITLE[k] for k in topics.KEYS if k in used]
    log(f"Scoring version: {prompts.scoring_version(cfg)} (for topic pack {pack.name}; hashed from filled rubric.md, "
        f"judges/, calibration_examples.md, and each judge's model/effort/network settings; changing scored topic "
        f"sections [{', '.join(titles) or 'none'}] updates the scoring version); full prompt version: p{prompts.version()}")
    for j in prompts.judges():
        st = j.settings(cfg)
        log(f"Judge {j.name}: dims {', '.join(j.dims)}, {j.samples} sample(s), weight {j.weight:g}, sees {', '.join(j.sees)}; "
            f"{st['model']} {st['effort']}, web search {_yn(st['web_search'])}"
            + (f"; required facts: {', '.join(j.facts)}" if j.facts else ""))
    log(f"Selection score: {rubric.score_text}; gates: {rubric.gates_text or 'none'}")
    base = config.runs_dir(cfg)
    if base.is_dir():
        for d in sorted(p for p in base.iterdir() if (p / "run.json").exists()):
            meta = read_json(d / "run.json", {})
            extra = sorted(p.name for p in (d / "scoring_versions").iterdir()) if (d / "scoring_versions").is_dir() else []
            tp = (meta.get("topic") or {}).get("name")
            log(f"  Run {d.name}: " + (f"topic {tp}, " if tp else "") + f"scoring version {meta.get('scoring_version')}"
                + (f", rescored: {', '.join(extra)}" if extra else ""))
    return 0


def run_ledger(rcfg: Dict[str, Any], run_dir: Path, name: str = ""):
    from .ledger import Ledger
    return Ledger(rcfg, run_dir, "loop", config.cap(rcfg, "max_usd"), config.cap(rcfg, "max_tasks"),
                  scopes=["loop", "controls"], name=name)


def cmd_run(cfg, args) -> int:
    from . import codexhome
    from .codex import Runner
    from .ledger import BudgetStop, FatalStop, Interrupted
    from . import probe
    from .loop import EXPLORE_LABELS, Loop, check_current, check_resumable, create_run, explore_mode, load_run_config
    from .report import pass_sentence, status
    if getattr(args, "seeds", None):
        raise ConfigError(SEEDS_GONE)
    run_dir = config.runs_dir(cfg) / args.name
    new = not (run_dir / "run.json").exists()
    wanted = getattr(args, "explore_with", None)
    if not new:
        check_resumable(run_dir)
        check_current(run_dir)
        had = explore_mode(run_dir)
        if wanted and wanted != had:
            raise ConfigError(f"Run {args.name} was created with exploration mode '{EXPLORE_LABELS[had]}' ({had}) and "
                              f"cannot be switched to {wanted!r}; create a new run to change exploration mode")
    lessons_from = [x.strip() for x in (args.lessons_from or "").split(",") if x.strip()]
    if args.questions is not None:
        raise ConfigError(QUESTIONS_GONE)
    if new:
        n_start = start_count(args.start_from)
        if n_start is not None and args.loops is not None and args.loops < n_start:
            raise ConfigError(f"--start-from file contains {n_start} question(s) (1 per loop): --loops must be >= {n_start}")
        apply_size(cfg, args)
        if n_start is not None and args.loops is None:
            cfg["loop"]["loops"] = max(1, n_start)
        if args.max_usd is not None:
            cfg["budget"]["max_usd"] = cap_value(args.max_usd)
        if args.max_tasks is not None:
            cfg["budget"]["max_tasks"] = cap_value(args.max_tasks)
        if wanted:
            cfg["inner"] = dict(cfg.get("inner") or {}, explore_with=wanted)
        config.check(cfg)
        pack = load_pack(cfg, args.topic)
        if not pack.has_map:
            log(f"Note: topic pack {pack.name} has no domain map (domain.md); all loops will run as free loops.")
        prompts = PromptSet.load(config.prompts_dir(cfg), cfg["loop"]["explorers"], topic=pack)
        print_plan(cfg, prompts, n_start, pack=pack)
        if not config.api_key_source():
            log("Warning: no API key configured (config/secrets.env or CODEX_API_KEY); tasks will fail.")
        if config.explore_with(cfg) != "explorer":
            for note in inner_notes(cfg):
                log("Note: " + note)
        if not confirm(f"Create and start run {args.name}?", args.yes):
            return 2
        create_run(cfg, args.name, start_from=Path(args.start_from) if args.start_from else None, topic=pack.root,
                   lessons_from=lessons_from, log=log, warn=False, explore_with=config.explore_with(cfg))
    elif args.start_from or args.topic or lessons_from:
        raise ConfigError("--start-from, --topic, and --lessons-from can only be set when creating a new run")
    rcfg = load_run_config(run_dir)
    if not new:
        from . import gpu
        for note in (gpu.unchecked_note(rcfg),
                     config.legacy_text(config.legacy_loop_keys(rcfg)) if config.legacy_loop_keys(rcfg) else None):
            if note:
                log("Note: " + note)
        if explore_mode(run_dir) != "explorer":
            baseline_check(rcfg)
            probe.check_engines(run_dir, rcfg, ("loop",))
            for note in inner_notes(rcfg):
                log("Note: " + note)
    changes = {}
    if not new and args.loops is not None and args.loops < config.loops(rcfg):
        raise ConfigError(f"Run {args.name} already has {config.loops(rcfg)} loop(s): --loops can only be increased")
    for key, given, path in (("rounds", args.rounds, ("loop", "rounds")), ("loops", args.loops, ("loop", "loops")),
                             ("max_usd", args.max_usd, ("budget", "max_usd")),
                             ("max_tasks", args.max_tasks, ("budget", "max_tasks"))):
        if given is None or new:
            continue
        val = cap_value(given) if path[0] == "budget" else given
        cur = rcfg[path[0]].get(path[1]) if key != "loops" else config.loops(rcfg)
        if cur != val:
            changes[key] = {"from": cur, "to": val}
            rcfg[path[0]][path[1]] = val
    if changes:
        shown = lambda v: "unlimited" if v is None else v  # noqa: E731
        what = {"rounds": "max revision rounds per loop", "loops": "number of loops", "max_usd": "USD cap",
                "max_tasks": "task cap"}
        extra = []
        if "loops" in changes:
            a, b = changes["loops"]["from"] + 1, changes["loops"]["to"]
            extra.append((f"adding loop L{a}" if a == b else f"adding loops L{a}..L{b}")
                         + ", continuing focus and angle rotation")
        if "rounds" in changes and (changes["rounds"]["to"] or 0) > (changes["rounds"]["from"] or 0):
            extra.append("loops that stopped only due to round count will resume revising")
        log("Updating run settings: " + ", ".join(f"{what.get(k, k)} from {shown(v['from'])} to {shown(v['to'])}"
                                                  for k, v in changes.items())
            + (" (" + "; ".join(extra) + ")" if extra else "") + ".")
        if not confirm("Continue?", args.yes):
            return 2
        config.check(rcfg)
        write_json(run_dir / "config.json", {k: v for k, v in rcfg.items() if not k.startswith("_")})
        meta = read_json(run_dir / "run.json", {})
        meta.setdefault("changes", []).append(dict(changes=changes, at=now_iso()))
        write_json(run_dir / "run.json", meta)
    with RunLock(run_dir):
        codexhome.prepare(run_dir, log=log)
        ledger = run_ledger(rcfg, run_dir)
        runner = Runner(rcfg, run_dir, ledger, log=log)
        loop = Loop(run_dir, rcfg, runner, log=log)
        paused = run_dir / "PAUSED.txt"
        old_handler = signal.signal(signal.SIGTERM, _sigterm)
        try:
            if paused.exists():
                paused.unlink()
            loop.run()
        except BudgetStop as exc:
            probe.halt_all(exc)
            write_text(paused, f"{now_iso()} {exc}\n")
            log(f"\nPaused: {exc}\nRaise the cap (`run --name {args.name} --max-usd ...`, or `none` for unlimited) "
                "and re-run to resume without repeating completed tasks.")
            log(status(run_dir, loop.version, ledger.totals(), busy=False))
            return 3
        except FatalStop as exc:
            probe.halt_all(exc)
            write_text(paused, f"{now_iso()} {exc}\n")
            log(f"\nStopped: {exc}\nNo automatic model switch or retry. Fix the issue and re-run to resume.")
            return 4
        except (KeyboardInterrupt, Interrupted) as exc:
            runner.kill_all()
            probe.halt_all(exc)
            write_text(paused, f"{now_iso()} interrupted\n")
            log("\nInterrupted. Re-run the same command to resume without repeating completed tasks.")
            return 130
        except Exception as exc:
            from .ledger import Crashed
            probe.halt_all(Crashed(repr(exc)))
            write_text(paused, f"{now_iso()} error: {exc!r}\n")
            log("\nStopped due to an unexpected error (active tasks were cleaned up and saved). "
                "Inspect the traceback below, fix the issue, and re-run to resume.")
            raise
        finally:
            probe.halt_all(Interrupted("process exit"))
            signal.signal(signal.SIGTERM, old_handler)
        log("\n" + status(run_dir, loop.version, ledger.totals(), busy=False))
        log("\n" + pass_sentence(run_dir, loop.version))
        log(f"Leaderboard: {run_dir / 'leaderboard.md'}" + (f"; candidates: {run_dir / 'candidates.md'}"
                                                            if (run_dir / "candidates.md").exists() else ""))
        return 0


def inner_notes(cfg: Dict[str, Any]) -> List[str]:
    from . import inner
    out = []
    note = inner.key_note(cfg)
    if note:
        out.append(note + ".")
    if inner.tree_hash(inner.engine_dir(cfg)) is None:
        out.append(f"Engine not found: no ramulus/ package under {inner.engine_dir(cfg)} (inner.engine_dir); "
                   "inner layer cannot start.")
    if str(cfg.get("sandbox_mode") or "") == "danger-full-access" and config.inner_settings(cfg)["sandbox"] is None:
        out.append(SANDBOX_NOTE)
    return out


def baseline_check(cfg: Dict[str, Any]) -> None:
    from . import inner
    bad = inner.baseline_problems(cfg)
    if bad:
        raise ConfigError("Configuration problems:\n  - " + "\n  - ".join(bad))


SANDBOX_NOTE = (
    "sandbox_mode is danger-full-access, so inner-engine agents also run without an OS sandbox. "
    "Write boundaries are enforced via role conventions, node cards, and content-ledger audits "
    "(see the engine's docs/SECURITY.md); ramulus audit results are written to engine_audit.json in each "
    "probe directory, and any violations are highlighted in the inner command summary."
)


def cmd_status(cfg, args) -> int:
    from .controls import latest_results
    from .ledger import Ledger
    from .loop import load_run_config
    from .report import status
    run_dir = find_run(cfg, args.name)
    rcfg = load_run_config(run_dir)
    meta = read_json(run_dir / "run.json", {})
    ledger = run_ledger(rcfg, run_dir)
    totals = ledger.totals()
    log(status(run_dir, meta["scoring_version"], totals))
    if totals.get("inner_tasks") or totals.get("inner_usd"):
        log(f"Inner layer (engine jobs & root): ~${totals['inner_usd']:.2f}, {totals['inner_tasks']} task(s) "
            "(probe reporting tasks are counted under exploration)")
    if (run_dir / "inner" / "expand").is_dir() or (run_dir / "tasks" / "expand").is_dir():
        from .expand import expansions
        xl = Ledger(rcfg, run_dir, "expand", None, None)
        xt = xl.totals()
        log(f"Expansions ({len(expansions(run_dir))}, separate from run caps): ~${xt['usd']:.2f} "
            f"(engine: ${xt['inner_usd']:.2f}), {xt['tasks']} task(s) "
            f"(run `./qloop.sh inner --name {run_dir.name}` for details)")
    if (run_dir / "tasks" / "controls").is_dir():
        cl = Ledger(rcfg, run_dir, "controls", config.cap(rcfg, "controls_max_usd"), config.cap(rcfg, "max_tasks"))
        t = cl.totals()
        res = latest_results(run_dir)
        log(f"Controls: ~${t['usd']:.2f} (cap: {config.cap_text(t['cap_usd'])})"
            + (f"; scoring version {res['version']}: {res['passed']}/{res['total']} passed (see controls/{res['version']}.md)"
               if res else ""))
    return 0


def cmd_expand(cfg, args) -> int:
    from .expand import Expansion
    if getattr(args, "approve", False) and not (args.by or "").strip():
        raise ConfigError("--approve requires --by <reviewer-name> to record who approved the setup")
    ex = Expansion(cfg, args, log=log, confirm=confirm)
    old_handler = signal.signal(signal.SIGTERM, _sigterm)
    try:
        return ex.command()
    finally:
        signal.signal(signal.SIGTERM, old_handler)


def cmd_inner(cfg, args) -> int:
    from . import expand
    run_dir = find_run(cfg, args.name)
    if args.stop:
        return expand.stop_all(cfg, run_dir, log)
    if getattr(args, "engine", None):
        if args.feedback or args.by or args.json:
            raise ConfigError("--engine cannot be combined with --feedback, --by, or --json")
        return expand.engine_command(cfg, run_dir, args.engine, list(args.engine_args or []), log)
    if getattr(args, "engine_args", None):
        raise ConfigError("Engine commands require --engine <project>, e.g. --engine loop/Q003 -- sync-protocol")
    if args.review or args.approve or args.revise:
        from . import probe
        return probe.review_command(run_dir, review=args.review, approve=args.approve, revise=args.revise,
                                    feedback=args.feedback, by=args.by, log=log)
    if args.feedback or args.by:
        raise ConfigError("--feedback and --by are only valid with --approve or --revise")
    s = expand.summary(run_dir)
    md = expand.summary_md(s)
    write_text(run_dir / "inner" / "SUMMARY.md", md)
    if args.json:
        import json as _json
        log(_json.dumps(s, ensure_ascii=False, indent=1))
    else:
        log(md.rstrip())
        log(f"\n(Saved to {run_dir / 'inner' / 'SUMMARY.md'})")
    return 0


def cmd_stop_task(cfg, args) -> int:
    from .report import duration_text, running_tasks
    from .watch import POLL_SECONDS, STOP_FILE
    topic = getattr(args, "topic", None)
    if topic and args.name:
        raise ConfigError("Specify either --name (run) or --topic (topic preparation), not both")
    if topic:
        from .prepare import setup_dir_of
        run_dir = setup_dir_of(topic)
        where, look = f"topic preparation {topic!r}", f"./qloop.sh topic --name {topic} --status"
    else:
        run_dir = find_run(cfg, args.name)
        where, look = f"run {run_dir.name!r}", f"./qloop.sh status --name {run_dir.name}"
    running = [r for r in running_tasks(run_dir) if not r["stale"]]
    if not running:
        log(f"No active tasks in {where} (check `{look}`).")
        return 1
    want = args.task.strip().strip("/")
    hits = ([r for r in running if r["task_id"] == want]
            or [r for r in running if r["task_id"].endswith("/" + want)]
            or [r for r in running if want in r["task_id"]])
    if len(hits) != 1:
        log(("No" if not hits else "More than one") + f' active task matches "{want}". Active tasks:')
        for r in running:
            log(f"  {r['task_id']}")
        return 1
    r = hits[0]
    write_json(run_dir / "tasks" / r["task_id"] / STOP_FILE, {"requested_at": now_iso(), "attempt": r.get("attempt")})
    if r.get("probe"):
        what = "inner probe" if r.get("kind") == "probe" else "expansion"
        log(f"Requested stop for {what} {r['task_id']} (dir {(r.get('probe') or {}).get('dir')}). "
            "It will wrap up within one poll interval (inner.poll_seconds): pausing the campaign, stopping unsubmitted "
            "engine jobs (waiting up to 5m for submitted ones), terminating root, processing completed results, and "
            "writing records; " + ("reporting and verification checks will proceed normally, noting the manual stop."
                                   if r.get("kind") == "probe" else "reporting, verification, and closure records will proceed normally."))
        return 0
    head = (f"Requested stop for {r['task_id']} ({config.KIND_LABELS.get(r.get('kind') or r.get('role'), r.get('role'))}, "
            f"attempt {r.get('attempt')}, elapsed {duration_text(float(r.get('running_seconds') or 0) + r['age_seconds'])}). "
            f"It will terminate within ~{POLL_SECONDS:g}s: ")
    if topic:
        log(head + "if files written so far pass the step's check, they will be used; otherwise the attempt is marked "
            "failed without retry (stopping one surveyor still allows proceeding if >=2 surveys succeed; stopping "
            "other steps halts preparation there, or leaves controls/report omitted).")
    else:
        log(head + "explorers salvage their last saved report; other roles record a failed attempt without retry, "
            "leaving that result missing (e.g., one fewer judge sample or a missing scout report).")
    return 0


def cmd_leaderboard(cfg, args) -> int:
    from .judge import deliverable_mark
    from .report import (FIT_ONLY_NONE, FIT_ONLY_TITLE, fit_only, loop_modes, loop_tag, mode_comparison, padded,
                         pass_sentence, write_leaderboard)
    run_dir = find_run(cfg, args.name)
    version = args.version or read_json(run_dir / "run.json", {})["scoring_version"]
    rows = write_leaderboard(run_dir, version)
    looped = any(r.get("loop") is not None for r in rows)
    modes = loop_modes(run_dir)
    log(pass_sentence(run_dir, version, rows))
    comparison = mode_comparison(run_dir, version, rows, modes)
    if comparison:
        log(comparison)
    log("")
    labels = padded([loop_tag(r.get("loop"), modes) for r in rows[:args.top]]) if looped else [""] * len(rows[:args.top])
    for i, (r, label) in enumerate(zip(rows[:args.top], labels), 1):
        deliv = r.get("deliverable") or ""
        log(f"{i:>3}. {label}{r['best']}  {fmt_score(r['score'])}  {deliverable_mark(r) if r['finished'] else '      '}  "
            f"{(r.get('status_label') or r['status'] or '–')}  {r['title'][:80]}"
            + (f"  [{deliv}]" if re.match(r"^No\s*\(", deliv) else ""))
    if modes:
        second = fit_only(run_dir, version, modes)
        log(f"\n{FIT_ONLY_TITLE}: " + ("; ".join(f"{x['qid']} ({loop_tag(x.get('loop'), modes)}, {fmt_score(x['score'])})"
                                                 for x in second) + " (not deliverable; see leaderboard.md)"
                                       if second else FIT_ONLY_NONE))
    found = read_json(run_dir / "findings.json", {}).get("findings") or []
    log(f"\nFull leaderboard: {run_dir / 'leaderboard.md'}; verified findings ({len(found)}): {run_dir / 'findings.md'}"
        + (f"; candidates: {run_dir / 'candidates.md'}" if (run_dir / "candidates.md").exists() else ""))
    return 0


def cmd_show(cfg, args) -> int:
    from .report import show, show_loop, show_notes
    run_dir = find_run(cfg, args.name)
    version = args.version or read_json(run_dir / "run.json", {})["scoring_version"]
    what = args.qid.strip().upper()
    m = re.match(r"^L0*(\d+)$", what)
    if m:
        log(show_loop(run_dir, int(m.group(1))))
    elif args.notes:
        log(show_notes(run_dir, what))
    else:
        log(show(run_dir, what, version))
    return 0


def cmd_export_review(cfg, args) -> int:
    from .review import choose, export
    run_dir = find_run(cfg, args.name)
    rcfg = read_json(run_dir / "config.json", {})
    rv = rcfg.get("review") or {}
    version = args.version or read_json(run_dir / "run.json", {})["scoring_version"]
    reviewers = [r.strip() for r in args.reviewers.split(",") if r.strip()]
    if args.qids:
        qids = [q.strip().upper() for q in args.qids.split(",") if q.strip()]
    else:
        qids = choose(run_dir, version, args.top if args.top is not None else rv.get("top", 10),
                      args.spread if args.spread is not None else rv.get("spread", 6), int(rv.get("seed", 42)))
    if len(qids) < 2:
        raise ConfigError("Fewer than 2 scored questions available to export; complete at least one round first")
    out = export(run_dir, version, qids, reviewers, mode=args.mode, n_pairs=args.pairs, batch=args.batch,
                 with_record=not args.no_record, seed=int(rv.get("seed", 42)))
    log(f"Exported {len(qids)} question(s) for {len(reviewers)} reviewer(s) to: {out}")
    log("Send each reviewer packet-<name>.md and form-<name>.csv; do NOT share key_DO_NOT_SHARE.json. "
        "Place completed forms back in this folder and run import-review.")
    return 0


def cmd_import_review(cfg, args) -> int:
    from .review import import_forms
    run_dir = find_run(cfg, args.name)
    s = import_forms(run_dir, [Path(p) for p in args.files], batch=args.batch)
    log(f"Imported {s['files']} file(s), {s['rows']} row(s)")
    for p in s["problems"]:
        log(f"  Warning: {p}")
    return 0 if s["files"] else 2


def cmd_calibrate(cfg, args) -> int:
    from .calibrate import write_report
    run_dir = find_run(cfg, args.name)
    versions = [v.strip() for v in args.versions.split(",")] if args.versions else None
    path, data = write_report(run_dir, versions)
    log(path.read_text(encoding="utf-8"))
    log(f"Report: {path}\nSuggested calibration examples: {run_dir / 'calibration' / 'suggested_examples.md'}")
    return 0


def cmd_rescore(cfg, args) -> int:
    from .ledger import BudgetStop, FatalStop, Interrupted
    from .loop import check_resumable, load_run_config
    from .rescore import rescore
    from .review import reviewed_qids
    from . import codexhome
    run_dir = find_run(cfg, args.name)
    check_resumable(run_dir, "rescore")
    rcfg = load_run_config(run_dir)
    prompts, src, pack, note = scoring_prompts(cfg, rcfg, run_dir, args.prompts, args.topic, config.prompts_dir(cfg))
    log(pack_line(src, pack, note))
    problems = prompts.problems(rcfg)
    if problems:
        raise TemplateError("Prompt problems:\n  - " + "\n  - ".join(problems))
    from .questions import Store
    store = Store(run_dir)
    if args.qids:
        qids = [q.strip().upper() for q in args.qids.split(",") if q.strip()]
    elif args.all:
        qids = [q for q in store.ids() if (store.exploration(q) or {}).get("complete")]
    else:
        qids = reviewed_qids(run_dir)
        if not qids:
            raise ConfigError("No human-reviewed questions found in this run: pass --qids or --all to choose questions to rescore")
    version = prompts.scoring_version(rcfg)
    todo = [q for q in qids if not store.scores(q, version)]
    samples = sum(j.samples for j in prompts.judges())
    cap = cap_value(args.max_usd) if args.max_usd is not None else config.cap(rcfg, "rescore_max_usd")
    est = len(todo) * sum(j.samples * config.task_estimate(rcfg, "judge", j.settings(rcfg)["model"])
                          for j in prompts.judges())
    log(f"Scoring version {version} (from {src} + topic {pack.name}): {len(qids)} question(s), {len(todo)} to score, "
        f"{len(todo) * samples} judge task(s), est. ~${est:.2f}, cap {config.cap_text(cap)}")
    if todo and not confirm("Continue?", args.yes):
        return 2
    with RunLock(run_dir):
        codexhome.prepare(run_dir, log=log)
        old_handler = signal.signal(signal.SIGTERM, _sigterm)
        try:
            res = rescore(run_dir, rcfg, prompts, src, qids, cap, log=log)
        except BudgetStop as exc:
            log(f"Paused: {exc}. Raise --max-usd and re-run to resume rescoring.")
            return 3
        except FatalStop as exc:
            log(f"Stopped: {exc}")
            return 4
        except (KeyboardInterrupt, Interrupted):
            log("Interrupted. Re-run the same command to resume rescoring.")
            return 130
        finally:
            signal.signal(signal.SIGTERM, old_handler)
    base = read_json(run_dir / "run.json", {})["scoring_version"]
    log(f"\n{'QID':<6} {base:>12} {version:>12}")
    for q in qids:
        old, new = store.scores(q, base), store.scores(q, version)
        log(f"{q:<6} {fmt_score((old or {}).get('score')):>12} {fmt_score((new or {}).get('score')):>12}")
    if res["skipped"]:
        log(f"Skipped (no exploration record): {', '.join(res['skipped'])}")
    log(f"Spent ~${res['spend']['usd']:.2f}. Run `./qloop.sh calibrate` next to compare agreement with human reviews.")
    return 0


def cmd_recheck(cfg, args) -> int:
    from .recheck import recheck_run
    run_dir = find_run(cfg, args.name)
    with RunLock(run_dir):
        recheck_run(run_dir, log=log)
    return 0


def cmd_export_questions(cfg, args) -> int:
    from .questions import Store
    from .report import findings, leaderboard
    run_dir = find_run(cfg, args.name)
    store = Store(run_dir)
    version = read_json(run_dir / "run.json", {})["scoring_version"]
    if args.qids:
        qids = [q.strip().upper() for q in args.qids.split(",") if q.strip()]
    else:
        rows = [r for r in leaderboard(run_dir, version) if r["score"] is not None and (r["finished"] or not args.finished_only)]
        qids = [r["best"] for r in rows[:args.top]]
    items = []
    for q in qids:
        qq = store.get(q)
        if qq is None:
            raise ConfigError(f"Unknown question {q}")
        item = {k: qq.get(k) for k in ("title", "statement", "type", "known", "why")}
        for k in ("problem", "conjecture", "advance", "context", "progress", "move"):
            if qq.get(k):
                item[k] = qq[k]
        items.append(item | {"from": f"{run_dir.name}/{q}"})
    found = findings(run_dir, version)
    write_json(args.out, {"questions": items, "findings": found})
    log(f"Exported {len(items)} question(s) to {args.out} (with {len(found)} verified finding(s)); "
        f"use `--start-from {args.out}` on a new run to start from them.")
    return 0


def controls_mode(rcfg: Dict[str, Any], run_dir: Path, flag: Optional[bool]) -> str:
    from .loop import explore_mode
    want = bool(config.inner_settings(rcfg).get("controls")) if flag is None else bool(flag)
    if not want:
        return "explorer"
    had = explore_mode(run_dir)
    if had == "explorer":
        if flag:
            raise ConfigError(f"Run {Path(run_dir).name} was created without the inner layer (mode explorer), "
                              "so controls cannot use the inner layer either: --inner only matches the run's mode")
        return "explorer"
    return had


def controls_inner_estimate(rcfg: Dict[str, Any], stage, mode: str, checks: bool, audits: bool) -> Tuple[float, int]:
    from . import probe
    ist = config.inner_settings(rcfg)
    ex = len(rcfg["loop"]["explorers"])
    one_probe = probe.estimate(rcfg, ist["probe_tasks"]) + inner_each(rcfg, "inner_report")
    est, n_in = 0.0, 0
    for q in stage.to_explore():
        t = q.get("type") or ""
        to_inner = t not in (ist["skip_types"] or [])
        rows_e = ex if (mode != "ramulus" or not to_inner) else 0
        rows_i = 1 if to_inner else 0
        n_in += rows_i
        est += config.task_estimate(rcfg, "scout") + rows_e * config.task_estimate(rcfg, "explorer") + rows_i * one_probe
        if checks:
            est += (rows_e + rows_i) * config.task_estimate(rcfg, "checker")
        if audits and t != "E":
            est += (rows_e + rows_i) * config.task_estimate(rcfg, "auditor")
    return est, n_in


def cmd_controls(cfg, args) -> int:
    from . import codexhome
    from .codex import Runner, parallel
    from .controls import Controls, parse_only, table
    from .ledger import BudgetStop, FatalStop, Interrupted, Ledger
    from .loop import check_current, check_resumable, load_run_config
    from .rescore import snapshot_scoring
    from .topic import run_prompts as load_run_prompts
    run_dir = find_run(cfg, args.name)
    check_resumable(run_dir, "run controls")
    rcfg = load_run_config(run_dir)
    meta = read_json(run_dir / "run.json", {})
    run_prompts = load_run_prompts(run_dir, rcfg["loop"]["explorers"])
    problems = run_prompts.problems(rcfg)
    if problems:
        raise TemplateError("Problems in run's prompt snapshot:\n  - " + "\n  - ".join(problems))
    scoring, src = run_prompts, run_dir / "prompts"
    if args.prompts or args.topic:
        scoring, src, pack, note = scoring_prompts(cfg, rcfg, run_dir, args.prompts, args.topic, run_dir / "prompts")
        log("Scoring " + pack_line(src, pack, note) + " (controls, scout, and exploration still use the run's copies)")
        problems = scoring.problems(rcfg)
        if problems:
            raise TemplateError("Prompt problems:\n  - " + "\n  - ".join(problems))
    version = scoring.scoring_version(rcfg)
    judge_scope = "controls" if version == meta.get("scoring_version") else f"controls/judges-{version}"
    if args.run_max_usd is not None and cap_value(args.run_max_usd) != config.cap(rcfg, "max_usd"):
        new_cap, cur = cap_value(args.run_max_usd), config.cap(rcfg, "max_usd")
        change = {"max_usd": {"from": cur, "to": new_cap}}
        if not confirm(f"Update run USD cap from {cap_shown(cur)} to {cap_shown(new_cap)}. Continue?", args.yes):
            return 2
        rcfg["budget"]["max_usd"] = new_cap
        config.check(rcfg)
        write_json(run_dir / "config.json", {k: v for k, v in rcfg.items() if not k.startswith("_")})
        meta.setdefault("changes", []).append(dict(changes=change, at=now_iso(), by="controls"))
        write_json(run_dir / "run.json", meta)
    cap = cap_value(args.max_usd) if args.max_usd is not None else config.cap(rcfg, "controls_max_usd")
    parent = run_ledger(rcfg, run_dir, name="full run")
    ledger = Ledger(rcfg, run_dir, "controls", cap, config.cap(rcfg, "max_tasks"), parent=parent, name="controls")
    runner = Runner(rcfg, run_dir, ledger, log=log)
    stage = Controls(run_dir, rcfg, runner, run_prompts, version, judge_scope, log=log)
    stage.use_scoring(scoring)
    if not stage.controls:
        raise ConfigError(f"No control questions found in {run_dir / 'topic' / 'controls'} (this topic pack has no controls/)")
    stage.only = parse_only(args.only, stage.controls)
    bad = [c for c in stage.controls if c["problems"] and stage.selected(c)]
    for c in bad:
        log(f"Warning: skipping malformed control {c['file']}: {'; '.join(c['problems'])}")
    n_ex, n_theory, n_sc = stage.todo()
    lp = rcfg["loop"]
    ex = len(lp["explorers"])
    checks = bool(lp.get("check_claims", True))
    audits = checks and config.loop_switch(rcfg, "second_check")
    mode = controls_mode(rcfg, run_dir, getattr(args, "inner", None))
    stage.explore_with = None if mode == "explorer" else mode
    if stage.explore_with is None:
        est = n_ex * (config.task_estimate(rcfg, "scout") + ex * config.task_estimate(rcfg, "explorer")
                      + (ex * config.task_estimate(rcfg, "checker") if checks else 0.0)) \
            + (n_theory * ex * config.task_estimate(rcfg, "auditor") if audits else 0.0)
        n_in = 0
    else:
        est, n_in = controls_inner_estimate(rcfg, stage, mode, checks, audits)
    est += n_sc * sum(j.samples * config.task_estimate(rcfg, "judge", j.settings(rcfg)["model"]) for j in scoring.judges())
    t = parent.totals()
    chosen = (f" (filtered: {', '.join(stage.only)})" if stage.only is not None else "")
    log(f"Controls: {len(stage.controls)} total{chosen} (scoring version {version}"
        f"{', from ' + str(src) if args.prompts or args.topic else ''}): "
        f"{n_ex} to explore, {n_sc} to score; est. ~${est:.0f} (approximate, based on configured per-task estimates; "
        "checks and audits counted for every explored control). "
        f"Controls cap: {config.cap_text(cap)}; run spend so far: ~${t['usd']:.2f} ({config.cap_text(config.cap(rcfg, 'max_usd'))})")
    if stage.explore_with is not None:
        from .loop import EXPLORE_LABELS
        ist = config.inner_settings(rcfg)
        log(f"Controls will also use the run's inner exploration mode ({EXPLORE_LABELS[mode]}) via "
            + ("--inner" if getattr(args, "inner", None) else "inner.controls") + ": "
            f"{n_in} control(s) to probe (skip_types: {','.join(ist['skip_types'] or []) or 'none'} use single explorer), "
            "estimated at 1 setup, "
            f"{'15 (default estimate when probe_tasks is unset)' if ist['probe_tasks'] is None else ist['probe_tasks']} "
            "research job(s), and 1 report each. Already-explored controls are not re-run.")
        check_current(run_dir, "run controls with the inner layer")
        baseline_check(rcfg)
        from . import probe as _probe
        _probe.check_engines(run_dir, rcfg, ("controls",))
        for note in inner_notes(rcfg):
            log("Note: " + note)
    run_cap = config.cap(rcfg, "max_usd")
    if run_cap is not None and t["usd"] + est > run_cap:
        log("Warning: estimated spend may reach the overall run cap and pause; pass --run-max-usd to raise it (or 'none').")
    from . import gpu
    note = gpu.unchecked_note(rcfg) if n_ex else None
    if note:
        log("Note: " + note)
    if (n_ex or n_sc) and not confirm("Start controls?", args.yes):
        return 2
    if version != meta.get("scoring_version"):
        snapshot_scoring(scoring, run_dir, src, rcfg)
    with RunLock(run_dir):
        codexhome.prepare(run_dir, log=log)
        stage.save_questions()
        old_handler = signal.signal(signal.SIGTERM, _sigterm)
        code = 0
        from . import probe
        try:
            parallel(runner, stage.one, stage.usable())
            if runner.stop_exc is not None:
                raise runner.stop_exc
        except BudgetStop as exc:
            probe.halt_all(exc)
            log(f"\nPaused: {exc}\nRaise the cap (--max-usd or --run-max-usd) and re-run to resume without repeating completed tasks.")
            code = 3
        except FatalStop as exc:
            probe.halt_all(exc)
            log(f"\nStopped: {exc}")
            code = 4
        except (KeyboardInterrupt, Interrupted) as exc:
            runner.kill_all()
            probe.halt_all(exc)
            log("\nInterrupted. Re-run the same command to resume without repeating completed tasks.")
            code = 130
        except Exception as exc:
            from .ledger import Crashed
            probe.halt_all(Crashed(repr(exc)))
            raise
        finally:
            probe.halt_all(Interrupted("process exit"))
            signal.signal(signal.SIGTERM, old_handler)
        data = stage.write_results()
    log("\n" + table(data))
    log(f"Results: {run_dir / 'controls' / (version + '.json')}; controls spend: ~${ledger.totals()['usd']:.2f}")
    return code


def cmd_topic(cfg, args) -> int:
    from . import codexhome, prepare
    from . import topic as topics
    from .codex import Runner
    from .ledger import BudgetStop, FatalStop, Interrupted
    attach = [a for group in (args.attach or []) for a in group]
    pack = prepare.pack_path(args.name)
    if args.status:
        if args.brief or attach or args.redo:
            raise ConfigError("--status only shows progress and cannot be combined with --brief, --attach, or --redo")
        log(prepare.status_of(pack, cfg))
        return 0
    if attach and not args.brief:
        raise ConfigError("--attach can only be used when creating a new topic pack (together with --brief)")
    new = bool(args.brief)
    if new:
        if args.redo:
            raise ConfigError("--redo re-runs a step on an existing topic pack and cannot be combined with --brief")
        if pack.exists():
            raise topics.TopicError(prepare.exists_text(args.name))
        prepare.read_brief(Path(args.brief))
        plan = prepare.plan_attachments(attach)
        problems = prepare.setup_problems(config.prompts_dir(cfg))
        if problems:
            raise topics.TopicError("Setup prompt problems:\n  - " + "\n  - ".join(problems))
        scfg = dict(cfg)
        scfg["budget"] = dict(cfg.get("budget") or {})
        if args.max_usd is not None:
            scfg["budget"]["setup_max_usd"] = cap_value(args.max_usd)
        config.check(scfg)
        names = [n for n, _ in prepare.read_stances(config.prompts_dir(cfg) / "setup")]
        est = {s: config.task_estimate(scfg, k) * (len(names) if s == "survey" else 1) for s, k in prepare.STEP_KIND.items()}
        log(f"Creating topic pack {args.name}: {prepare.shown_path(pack)}/")
        log(f"  Brief: {args.brief} -> brief.md (copied verbatim)")
        log(f"  Attachments: {len(plan['files'])} file(s), {prepare.size_text(plan['bytes'])} -> brief/ (setup stage only)"
            if plan["files"] else "  Attachments: none")
        log("Seven preparation steps:")
        for i, s in enumerate(prepare.STEPS, 1):
            what = (f"{len(names)} surveyors ({', '.join(names)}), run in parallel independently" if s == "survey" else "1 task")
            log(f"  {i}. {prepare.STEP_LABELS[s]} ({s}): {what}, ~${est[s]:.0f}")
        log(f"Estimated total cost: ~${sum(est.values()):.0f} (approximate, based on configured per-task estimates).")
        st_model = config.role_model(scfg, config.SETUP_ROLE)
        log(f"Model: {st_model}, effort {config.role_effort(scfg, config.SETUP_ROLE)}; "
            f"setup spend cap: {config.cap_text(config.cap(scfg, 'setup_max_usd'))}.")
        if not config.api_key_source():
            log("Warning: no API key configured (config/secrets.env or CODEX_API_KEY); tasks will fail.")
        if not confirm(f"Create topic pack {args.name} and start preparation?", args.yes):
            return 2
        prepare.create(scfg, args.name, Path(args.brief), plan, log)
    elif not pack.is_dir():
        raise topics.TopicError(f"No topic pack named {args.name!r} under {prepare.shown_path(config.topics_root())}: "
                                "pass --brief <file> to create a new pack")
    elif not (pack / "setup" / "setup.json").is_file():
        raise topics.TopicError(f"{prepare.NOT_PREPARED} (no setup/setup.json in {prepare.shown_path(pack)}), "
                                "so there is no preparation workflow to resume or redo. Choose a new name with "
                                "`./qloop.sh topic --name <new-name> --brief <file>` to generate a pack.")
    setup = prepare.Setup(pack, cfg, log=log)
    if not new:
        problems = prepare.check_folder(setup.prompts) if not args.redo else prepare.setup_problems(config.prompts_dir(cfg))
        if problems:
            raise topics.TopicError("Setup prompt problems:\n  - " + "\n  - ".join(problems))
        if args.max_usd is not None and cap_value(args.max_usd) != config.cap(setup.cfg, "setup_max_usd"):
            cur, to = config.cap(setup.cfg, "setup_max_usd"), cap_value(args.max_usd)
            if not confirm(f"Update setup USD cap for topic pack {args.name} from {cap_shown(cur)} to {cap_shown(to)}. Continue?", args.yes):
                return 2
            setup.cfg["budget"]["setup_max_usd"] = to
            config.check(setup.cfg)
            write_json(setup.dir / "config.json", {k: v for k, v in setup.cfg.items() if not k.startswith("_")})
            setup.state.setdefault("changes", []).append({"at": now_iso(), "setup_max_usd": {"from": cur, "to": to}})
            setup.save()
        if args.redo:
            moves = setup.redo_moves(args.redo)
            later = prepare.STEPS[prepare.STEPS.index(args.redo):]
            log(f"Redoing step {prepare.STEPS.index(args.redo) + 1} ({args.redo}) and subsequent steps for {args.name}: "
                + ", ".join(later) + ". New task IDs will be used; old task logs remain intact.")
            log("Files archived to setup/old/<timestamp>/: " + (", ".join(moves) if moves else "none")
                + ("; prompts/setup/ differs from the pack's snapshot and will be refreshed" if setup.prompts_differ() else ""))
            if not confirm("Continue?", args.yes):
                return 2
        elif setup.all_ended():
            log(f"Preparation for topic pack {args.name} is already complete: report at {prepare.shown_path(setup.dir / 'REPORT.md')}. "
                f"To re-run from a step, pass `--redo <step>` ({', '.join(prepare.STEPS)}).")
            return 0
        else:
            log(f"Resuming preparation for topic pack {args.name} (completed tasks will not be repeated):")
    with RunLock(setup.dir):
        if args.redo:
            setup.redo(args.redo)
        if not new:
            log(setup.plan_text())
        codexhome.prepare(setup.dir, log=log)
        ledger = setup.ledger()
        runner = Runner(setup.cfg, setup.dir, ledger, log=log)
        setup.runner = runner
        paused = setup.dir / "PAUSED.txt"
        old_handler = signal.signal(signal.SIGTERM, _sigterm)
        try:
            if paused.exists():
                paused.unlink()
            setup.run()
        except BudgetStop as exc:
            write_text(paused, f"{now_iso()} {exc}\n")
            log(f"\nPaused: {exc}\nRaise the cap (`./qloop.sh topic --name {args.name} --max-usd ...`, or `none`) "
                "and re-run to resume without repeating completed tasks.")
            return 3
        except FatalStop as exc:
            write_text(paused, f"{now_iso()} {exc}\n")
            log(f"\nStopped: {exc}\nNo automatic model switch or retry. Fix the issue and re-run "
                f"`./qloop.sh topic --name {args.name}` to resume.")
            return 4
        except (KeyboardInterrupt, Interrupted):
            runner.kill_all()
            write_text(paused, f"{now_iso()} interrupted\n")
            log(f"\nInterrupted. Re-run `./qloop.sh topic --name {args.name}` to resume without repeating completed tasks.")
            return 130
        except prepare.StepFailed as exc:
            log(f"\nStopped: {exc}")
            return 6
        except Exception as exc:
            write_text(paused, f"{now_iso()} error: {exc!r}\n")
            log("\nStopped due to an unexpected error (active tasks were saved). "
                "Inspect the traceback below, fix the issue, and re-run to resume.")
            raise
        finally:
            signal.signal(signal.SIGTERM, old_handler)
            setup.save()
        log("\n" + setup.final_text())
        return 0


TOPIC_HELP = "Topic pack: a name under topics/ (e.g. my-topic) or a directory path (defaults to topic_dir in config)"


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="qloop.sh", description=f"Ramulus Question Loop {__version__}: propose, explore, score, and revise research questions")
    sub = p.add_subparsers(dest="cmd", required=True, metavar="COMMAND")
    s = sub.add_parser("doctor", help="Check environment, configuration, prompts, and engine; --live runs live Codex checks (est. <$1)")
    s.add_argument("--live", action="store_true")
    s.add_argument("--yes", action="store_true")
    s.add_argument("--no-net-check", action="store_true", help="Skip HTTPS reachability checks for common hosts (arxiv.org, pypi.org, etc.)")
    s.add_argument("--topic", help=TOPIC_HELP)
    s.add_argument("--inner", action="store_true",
                   help="Also run the inner engine's own `ramulus doctor` (automatic when the inner layer is enabled)")
    s = sub.add_parser("plan", help="Estimate task counts and costs from the current configuration (no API calls)")
    s.add_argument("--loops", "--proposers", dest="loops", type=int, help="Number of parallel question loops (1 question per loop)")
    s.add_argument("--rounds", type=int, help="Maximum revision rounds per loop")
    s.add_argument("--topic", help=TOPIC_HELP)
    s.add_argument("--questions", type=int, help=argparse.SUPPRESS)
    s = sub.add_parser("prompts", help="Validate prompt files and topic pack, and show the scoring version")
    s.add_argument("--dir", help="Alternate prompt directory (defaults to prompts/)")
    s.add_argument("--topic", help=TOPIC_HELP)
    s = sub.add_parser("run", help="Create and start a new run, or resume an existing run")
    s.add_argument("--name", required=True, help="Run name, e.g. run-01")
    s.add_argument("--loops", "--proposers", dest="loops", type=int,
                   help="Number of parallel question loops (1 question each); on an existing run, can only be increased")
    s.add_argument("--rounds", type=int, help="Max revision rounds per loop; increasing on an existing run resumes loops that hit the round cap")
    s.add_argument("--questions", type=int, help=argparse.SUPPRESS)
    s.add_argument("--max-usd", type=cap_arg(float), help="Spend cap in USD for this run (default: unlimited; pass 'none' to remove cap)")
    s.add_argument("--max-tasks", type=cap_arg(int), help="Task count cap for this run (default: unlimited; pass 'none' to remove cap)")
    s.add_argument("--start-from", help="Start from a question JSON file (written by export-questions), skipping proposal")
    s.add_argument("--topic", help=TOPIC_HELP + "; only when creating a new run")
    s.add_argument("--seeds", help=argparse.SUPPRESS)
    s.add_argument("--lessons-from", help="Comma-separated run names whose scoring summaries are shown to proposers (new run only)")
    s.add_argument("--explore-with", choices=("explorer", "ramulus", "both"),
                   help="Exploration mode (new run only; defaults to inner.explore_with): 'explorer' single explorer, "
                        "'ramulus' inner-layer probe (Ramulus engine), or 'both' side by side")
    s.add_argument("--yes", action="store_true", help="Skip confirmation prompts")
    for name, hlp in (("status", "Show progress and spend for a run"), ("calibrate", "Compare scoring versions against human reviews")):
        s = sub.add_parser(name, help=hlp)
        s.add_argument("--name", help="Run name (defaults to the most recent run)")
        if name == "calibrate":
            s.add_argument("--versions", help="Comma-separated list of scoring versions to compare")
    s = sub.add_parser("stop-task", help="Stop one active task without stopping the whole run (see task IDs in status)")
    s.add_argument("task", help="Task ID (from status active tasks; a unique suffix is enough, e.g. Q003/explore-explorer)")
    s.add_argument("--name", help="Run name (defaults to the most recent run)")
    s.add_argument("--topic", help="Stop a task in this topic pack's preparation (see `topic --name <pack> --status`, e.g. critique)")
    s = sub.add_parser("leaderboard", help="Show the leaderboard (best version per question loop)")
    s.add_argument("--name")
    s.add_argument("--version", help="Rank using another scoring version")
    s.add_argument("--top", type=int, default=20)
    s = sub.add_parser("show", help="Show the full record of a question (Q003) or all candidates of a loop (L01)")
    s.add_argument("qid", help="Question ID (e.g. Q003) or loop ID (e.g. L01 for candidates, screening feedback, and selection)")
    s.add_argument("--name")
    s.add_argument("--version")
    s.add_argument("--notes", action="store_true", help="Show only the proposer's survey notes (GAPS.md)")
    s = sub.add_parser("export-review", help="Export a blind review batch for human reviewers")
    s.add_argument("--name")
    s.add_argument("--reviewers", required=True, help="Comma-separated reviewer names, e.g. alice,bob,carol")
    s.add_argument("--top", type=int, help="Number of top leaderboard lines to include (defaults to review.top)")
    s.add_argument("--spread", type=int, help="Number of additional lines sampled across the remaining ranking (defaults to review.spread)")
    s.add_argument("--qids", help="Explicit comma-separated question IDs to export")
    s.add_argument("--mode", choices=("ratings", "pairs"), default="ratings", help="Review format: per-question ratings or pairwise comparisons")
    s.add_argument("--pairs", type=int, help="Number of pairs in pairwise mode (defaults to number of questions)")
    s.add_argument("--batch", help="Batch name (defaults to timestamp)")
    s.add_argument("--no-record", action="store_true", help="Omit exploration records from review packets")
    s.add_argument("--version")
    s = sub.add_parser("import-review", help="Import completed human review CSV forms")
    s.add_argument("files", nargs="+")
    s.add_argument("--name")
    s.add_argument("--batch")
    s = sub.add_parser("recheck", help="Re-evaluate completed tasks against current netcheck rules and refresh scores/leaderboard (offline)")
    s.add_argument("--name")
    s = sub.add_parser("rescore", help="Re-score existing questions with updated scoring prompts (judges only)")
    s.add_argument("--name")
    s.add_argument("--prompts", help="Prompt directory (defaults to prompts/)")
    s.add_argument("--topic", help="Topic pack (defaults to topics/<run-topic>/ if present, else the run's own copy)")
    s.add_argument("--qids", help="Comma-separated question IDs (defaults to human-reviewed questions)")
    s.add_argument("--all", action="store_true", help="Rescore all explored questions")
    s.add_argument("--max-usd", type=cap_arg(float), help="Spend cap in USD for rescoring (default: unlimited)")
    s.add_argument("--yes", action="store_true")
    s = sub.add_parser("controls", help="Explore and score topic control questions to check the scoring setup (excluded from leaderboard)")
    s.add_argument("--name", required=True, help="Run name")
    s.add_argument("--max-usd", type=cap_arg(float), help="Controls spend cap in USD (defaults to budget.controls_max_usd)")
    s.add_argument("--run-max-usd", type=cap_arg(float), help="Also update the overall run USD cap (recorded in run.json; 'none' for unlimited)")
    s.add_argument("--prompts", help="Alternate prompt directory for scoring controls (exploration still uses the run's copy)")
    s.add_argument("--topic", help="Topic pack for scoring (when --prompts is given without --topic, uses topics/<run-topic>/ if present)")
    s.add_argument("--only", help="Run only controls matching these filename prefixes, comma-separated, e.g. 08,09,10")
    s.add_argument("--inner", action=argparse.BooleanOptionalAction, default=None,
                   help="Use the run's inner exploration mode for controls (defaults to inner.controls); --no-inner disables for this run. "
                        "Applies only to controls not yet explored")
    s.add_argument("--yes", action="store_true")
    s = sub.add_parser("topic", help="Prepare a topic pack: survey, compile, critique, revise, controls, check, report (create, resume, redo, status)")
    s.add_argument("--name", required=True, help="Topic pack name / folder under topics/ (lowercase letters, digits, dots, underscores, hyphens)")
    s.add_argument("--brief", help="Brief file describing the topic (new pack only; copied verbatim to brief.md; see topics/_brief-template.md)")
    s.add_argument("--attach", action="append", nargs="+", metavar="PATH",
                   help="Supporting files or folders for the brief (new pack only; copied into brief/, 100 MB total limit)")
    s.add_argument("--redo", choices=("survey", "compile", "critique", "revise", "controls", "controls-check", "report"),
                   help="Re-run from this step onward (replaced files are archived to setup/old/)")
    s.add_argument("--status", action="store_true", help="Show preparation step progress, spend, and report path")
    s.add_argument("--max-usd", type=cap_arg(float), help="Preparation spend cap in USD (defaults to budget.setup_max_usd; 'none' for unlimited)")
    s.add_argument("--yes", action="store_true", help="Skip confirmation prompts")
    s = sub.add_parser("expand", help="Continue a question in the Ramulus engine (or start a fresh campaign) and write closure/division records")
    s.add_argument("--name", required=True, help="Run name")
    s.add_argument("--qid", required=True, help="Question ID, e.g. Q003 (any question readable by `show`)")
    s.add_argument("--fresh", action="store_true", help="Start a fresh campaign instead of continuing from the probe (requires setup approval)")
    s.add_argument("--baseline", action="append", metavar="FILE",
                   help="Baseline document(s) handed to the engine for a fresh campaign (repeatable)")
    s.add_argument("--tag", help="Tag for an additional expansion of the same question (directory <qid>-<tag>)")
    g = s.add_mutually_exclusive_group()
    g.add_argument("--review", action="store_true", help="Inspect the setup draft (fresh campaign) or probe setup")
    g.add_argument("--approve", action="store_true", help="Approve setup and start the campaign (requires --by)")
    g.add_argument("--revise", metavar="FEEDBACK_OR_FILE", help="Provide feedback text or file path to revise a fresh campaign setup draft")
    s.add_argument("--by", help="Reviewer name (required with --approve; optional with --revise)")
    s.add_argument("--auto-approve", action=argparse.BooleanOptionalAction, default=None,
                   help="Auto-approve setup without human review (new expansion only; defaults to inner.expand_auto_approve)")
    s.add_argument("--tasks", type=cap_arg(int), help="Research task limit (defaults to inner.expand_tasks; 'none' for unlimited)")
    s.add_argument("--max-usd", type=cap_arg(float),
                   help="USD cap for this expansion (defaults to budget.expand_max_usd; 'none' for unlimited; independent of run cap)")
    s.add_argument("--yes", action="store_true", help="Skip confirmation prompts")
    s = sub.add_parser("inner", help="Summarize inner-layer campaigns (writes inner/SUMMARY.md), --stop active campaigns, "
                                     "--review/--approve/--revise probe setups, or pass through --engine commands")
    s.add_argument("--name", required=True, help="Run name")
    s.add_argument("--json", action="store_true", help="Output machine-readable JSON summary")
    g = s.add_mutually_exclusive_group()
    g.add_argument("--stop", action="store_true",
                   help="Emergency stop: pause all campaigns and stop live engine jobs when no command holds the run lock")
    g.add_argument("--review", metavar="QID", help="Inspect a probe's pending setup draft (when inner.probe_auto_approve is false)")
    g.add_argument("--approve", metavar="QID", help="Approve a probe's pending setup (requires --by)")
    g.add_argument("--revise", metavar="QID", help="Request revision of a probe's setup draft (provide notes via --feedback)")
    s.add_argument("--engine", metavar="PROJECT",
                   help="Pass an engine operator command to a campaign: PROJECT is loop/<qid>, controls/<qid>, or expand/<dir>; "
                        "place engine arguments after --, e.g. --engine loop/Q003 -- sync-protocol --renew-queued")
    s.add_argument("--feedback", metavar="FEEDBACK_OR_FILE", help="Revision feedback for --revise: inline text or file path")
    s.add_argument("--by", help="Reviewer name (required with --approve; optional with --revise)")
    s.add_argument("engine_args", nargs="*", metavar="ENGINE_ARGS", help="Engine subcommand and arguments for --engine (after --)")
    s = sub.add_parser("export-questions", help="Export questions to a JSON file for starting a new run via --start-from")
    s.add_argument("--name")
    s.add_argument("--qids")
    s.add_argument("--top", type=int, default=10)
    s.add_argument("--finished-only", action="store_true", help="Export deliverable questions only")
    s.add_argument("--out", required=True)
    return p


COMMANDS = {"doctor": cmd_doctor, "plan": cmd_plan, "prompts": cmd_prompts, "run": cmd_run, "status": cmd_status,
            "leaderboard": cmd_leaderboard, "show": cmd_show, "export-review": cmd_export_review,
            "import-review": cmd_import_review, "calibrate": cmd_calibrate, "rescore": cmd_rescore,
            "recheck": cmd_recheck, "export-questions": cmd_export_questions, "controls": cmd_controls, "stop-task": cmd_stop_task,
            "topic": cmd_topic, "expand": cmd_expand, "inner": cmd_inner}


def main(argv: Optional[List[str]] = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        cfg = config.load()
        return COMMANDS[args.cmd](cfg, args)
    except (ConfigError, TemplateError, ValueError) as exc:
        log(f"Error: {exc}")
        return 2
    except Busy as exc:
        log(f"Error: {exc}")
        return 5
    except KeyboardInterrupt:
        log("Interrupted.")
        return 130
