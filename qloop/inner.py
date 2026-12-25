"""The inner layer's access to the Ramulus engine."""
from __future__ import annotations

import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from . import __version__, config
from .config import ENGINE_ROLES, PKG_ROOT
from .util import now_iso, read_json

PROCWRAP = PKG_ROOT / "qloop" / "procwrap.py"
INNER_CODEX = PKG_ROOT / "qloop" / "inner_codex.py"
ENGINE_JSON = PKG_ROOT / "engine" / "ENGINE.json"
CLI_TIMEOUT = 600
CLI_GRACE = 60
OPERATOR_COMMANDS = ("approve", "revise", "review", "pause", "unpause", "resume", "stop", "process", "retry", "limits",
                     "checkpoint", "audit", "report", "status", "doctor", "sync-protocol")
PASSTHROUGH_COMMANDS = tuple(c for c in OPERATOR_COMMANDS if c not in ("approve", "revise"))
STOP_NOTE = "stopped by operator"
FATAL_OUTCOMES = ("fatal_error", "launch_error")
CAPACITY_OUTCOME = "capacity_blocked"
CONSTRUCTION_KINDS = ("construction", "repair", "salvage")
ENV_DROP = ("RAMULUS_JOB", "RAMULUS_JOB_TOKEN", "RAMULUS_ROLE", "RAMULUS_WORKSPACE")
LAUNCHER_FAILURE = "qloop inner_codex: cannot"


def settings(cfg: Dict[str, Any]) -> Dict[str, Any]:
    return config.inner_settings(cfg)


def engine_dir(cfg: Dict[str, Any]) -> Path:
    p = Path(str(settings(cfg)["engine_dir"])).expanduser()
    return p if p.is_absolute() else PKG_ROOT / p


def probe_baselines(cfg: Dict[str, Any]) -> Tuple[List[Path], bool]:
    files: List[Path] = []
    as_baseline = False
    for x in settings(cfg).get("probe_baselines") or []:
        if x == config.CONTEXT_BASELINE:
            as_baseline = True
            continue
        if x == config.STATEMENT_BASELINE:
            continue
        p = Path(str(x)).expanduser()
        files.append(p if p.is_absolute() else PKG_ROOT / p)
    return files, as_baseline


def statement_baseline(cfg: Dict[str, Any]) -> bool:
    return config.STATEMENT_BASELINE in (settings(cfg).get("probe_baselines") or [])


_KEY_RE = re.compile(r"[^A-Za-z0-9_.-]+")
CONTEXT_FILE = "question-context.md"
STATEMENT_FILE = "problem-statement.md"
STATEMENT_KEY = "problem-statement"


def baseline_key(path: Path) -> str:
    path = Path(path)
    stem = path.name if path.is_dir() else path.stem
    return _KEY_RE.sub("_", stem).strip("._-") or "document"


def baseline_problems(cfg: Dict[str, Any]) -> List[str]:
    if not (settings(cfg).get("probe_baselines") or []):
        return [config.EMPTY_BASELINES]
    files, ctx = probe_baselines(cfg)
    out = [f"File or directory in inner.probe_baselines not found: {p}" for p in files if not p.exists()]
    keys = ([baseline_key(p) for p in files if p.exists()] + ([Path(CONTEXT_FILE).stem] if ctx else [])
            + ([STATEMENT_KEY] if statement_baseline(cfg) else []))
    dup = sorted({k for k in keys if keys.count(k) > 1})
    if dup:
        why = [x for x, on in (('"context" is passed to the engine as question-context', ctx),
                               ('"statement" is passed to the engine as problem-statement', statement_baseline(cfg))) if on]
        out.append("Multiple documents in inner.probe_baselines share the same engine key "
                   "(the engine indexes baselines by filename stem and rejects duplicates): "
                   + ", ".join(dup) + "; rename one of them" + (f" ({'; '.join(why)})" if why else ""))
    return out


def baseline_label(entries: List[Dict[str, Any]]) -> str:
    real = [str(b.get("name")) for b in entries or [] if not b.get("statement")]
    has_statement = any(b.get("statement") for b in entries or [])
    if has_statement and not real:
        return "Baselines: problem statement only (no literature)"
    if not real:
        return "Baselines: none"
    return "Baselines: " + ", ".join(real) + (" (plus problem statement)" if has_statement else "")


def tree_hash(root: Path) -> Optional[str]:
    base = Path(root) / "ramulus"
    if not base.is_dir():
        return None
    files = []
    for dirpath, dirs, names in os.walk(base):
        dirs[:] = sorted(d for d in dirs if d != "__pycache__")
        for name in names:
            if name.endswith(".pyc"):
                continue
            p = Path(dirpath) / name
            if p.is_file():
                files.append((p.relative_to(base).as_posix(), p))
    h = hashlib.sha256()
    for rel, p in sorted(files):
        h.update(rel.encode("utf-8") + b"\0" + hashlib.sha256(p.read_bytes()).hexdigest().encode("ascii"))
    return h.hexdigest()


def engine_version(root: Path) -> Optional[str]:
    try:
        text = (Path(root) / "ramulus" / "__init__.py").read_text(encoding="utf-8")
    except OSError:
        return None
    m = re.search(r"^__version__\s*=\s*[\"']([^\"']+)[\"']", text, re.M)
    return m.group(1) if m else None


def shipped() -> Dict[str, Any]:
    return read_json(ENGINE_JSON, {}) or {}


def engine_info(cfg: Dict[str, Any]) -> Dict[str, Any]:
    root = engine_dir(cfg)
    th = tree_hash(root)
    ship = shipped()
    return {"dir": str(root), "version": engine_version(root), "tree_hash": th,
            "vendored": bool(th) and th == ship.get("tree_hash")}


class EngineChanged(config.ConfigError):
    pass


def campaign_baselines(camp: Path) -> Optional[List[str]]:
    cj = campaign_json(camp)
    setup = cj.get("setup")
    if isinstance(setup, dict) and isinstance(setup.get("baseline"), list):
        return [str(x) for x in setup["baseline"]]
    pack = read_json(Path(camp) / ".ramulus" / "pack" / "pack.json", None)
    if isinstance(pack, dict) and isinstance(pack.get("baseline"), list):
        return [str((x or {}).get("key") if isinstance(x, dict) else x) for x in pack["baseline"]]
    return None


def engine_change(cfg: Dict[str, Any], recorded: Optional[Dict[str, Any]], *, what: str, camp: Optional[Path] = None,
                  fresh_hint: str = "", where: str = "") -> Optional[Dict[str, Any]]:
    cur = engine_info(cfg)
    rec = recorded if isinstance(recorded, dict) else {}
    old_v, new_v = rec.get("version"), cur.get("version")
    old_h, new_h = rec.get("tree_hash"), cur.get("tree_hash")
    if old_v == new_v:
        if old_h and new_h and old_h != new_h:
            return {"kind": "tree_hash", "at": now_iso(), "from": {"version": old_v, "tree_hash": old_h},
                    "to": {"version": new_v, "tree_hash": new_h, "dir": cur.get("dir")},
                    "note": f"{what}: engine version matches ({new_v}), but tree_hash differs "
                            f"(created with {str(old_h)[:16]}..., now {str(new_h)[:16]}...; local engine changes detected). "
                            "Continuing and recording this in the campaign record."}
        return None
    no_base = camp is not None and campaign_baselines(camp) == []
    head = (f"The engine campaign for {what} was created by engine {old_v or '(version not recorded)'}"
            + (f" (tree_hash {str(old_h)[:16]}...)" if old_h else "")
            + f", while the active engine is {new_v or '(version unreadable)'} ({cur.get('dir')}). ")
    if settings(cfg).get("allow_engine_change"):
        return {"kind": "version", "at": now_iso(), "from": {"version": old_v, "tree_hash": old_h},
                "to": {"version": new_v, "tree_hash": new_h, "dir": cur.get("dir")},
                "note": head + "inner.allow_engine_change is true: continuing with the active engine "
                        "(recorded in the campaign record)."
                        + (" Note: this campaign has no baseline documents, which the active engine does not accept; "
                           "commands will likely fail." if no_base else "")}
    ways = ["continue from the package directory that created this campaign",
            (f"run `{fresh_hint}` to start a fresh campaign with the active engine "
             "(existing exploration records, including findings from the previous campaign, will be passed as context)"
             if fresh_hint else
             "run `expand --fresh` to start a fresh campaign for this question with the active engine "
             "(existing exploration records will be passed as context)"),
            f"point inner.engine_dir in {where or 'config'} to the engine version that created it (version {old_v or '-'})"]
    raise EngineChanged(
        head + "A campaign is only operated by the engine version that created it; the engine was not invoked. "
        + ("This campaign has no baseline documents, which the active engine does not support. " if no_base else "")
        + "Options (choose one): " + "; ".join(f"({i}) {w}" for i, w in enumerate(ways, 1)) + ". "
        + "If a newer engine version is compatible with older campaigns, set inner.allow_engine_change to true "
        "to allow it (with a warning).")


def wrapper_path(run_dir: Path) -> Path:
    return Path(run_dir) / "inner" / "bin" / "codex"


def real_codex(cfg: Dict[str, Any]) -> str:
    real = config.codex_bin(cfg)
    if os.path.dirname(real):
        return str(Path(real).expanduser().resolve())
    return shutil.which(real) or real


def codex_wrapper(cfg: Dict[str, Any], run_dir: Path) -> Path:
    run_dir = Path(run_dir).resolve()
    path = wrapper_path(run_dir)
    q = shlex.quote
    text = ("#!/bin/sh\n"
            f"# Written by qloop {__version__}: every Codex process of the inner layer of this run starts here, with\n"
            "# CODEX_HOME set to the run's Codex folder and the variables of the secrets file that the environment lacks.\n"
            "# It holds no key. It is rewritten whenever the inner layer starts; do not edit it.\n"
            f"exec {q(sys.executable)} -I {q(str(INNER_CODEX))} --home {q(str(run_dir / 'codex_home'))} "
            f"--codex {q(real_codex(cfg))} --secrets {q(str(config.secrets_path()))} --skip {q(str(path.parent))} "
            "-- \"$@\"\n")
    path.parent.mkdir(parents=True, exist_ok=True)
    try:
        old = path.read_text(encoding="utf-8")
    except OSError:
        old = None
    if old != text:
        tmp = path.with_name(path.name + ".tmp")
        tmp.write_text(text, encoding="utf-8")
        os.replace(tmp, path)
    os.chmod(path, 0o755)
    return path


def engine_env(cfg: Dict[str, Any], run_dir: Path, probe_dir: Path, *, with_package: bool = False) -> Dict[str, str]:
    env = os.environ.copy()
    env.update(config.codex_env_additions())
    env["CODEX_HOME"] = str(Path(run_dir).resolve() / "codex_home")
    paths = [str(engine_dir(cfg))] + ([str(PKG_ROOT)] if with_package else [])
    env["PYTHONPATH"] = os.pathsep.join(paths)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["RAMULUS_CODEX_BIN"] = str(codex_wrapper(cfg, run_dir))
    tmp = Path(probe_dir) / "tmp"
    tmp.mkdir(parents=True, exist_ok=True)
    env["TMPDIR"] = str(tmp)
    for k in ENV_DROP:
        env.pop(k, None)
    return env


def key_note(cfg: Dict[str, Any]) -> Optional[str]:
    if config.api_key_source() == "env" and not config.read_secrets().get(config.KEY_VAR):
        return ("API key is only set in the environment (not in config/secrets.env). Child tasks launched by the "
                "inner engine's root cannot see that environment variable (Codex clears the environment when starting "
                "MCP servers) and will fail without a key. Before using the inner layer, put the key in "
                f"{config.secrets_path()} (a line CODEX_API_KEY=..., then chmod 600); the launcher passes it only "
                "to Codex processes without writing it elsewhere.")
    return None


def sandbox_pair(cfg: Dict[str, Any]) -> Tuple[Optional[str], Optional[str]]:
    sb = settings(cfg)["sandbox"]
    if isinstance(sb, dict):
        return sb.get("root"), sb.get("child")
    if str(cfg.get("sandbox_mode") or "workspace-write") == "danger-full-access":
        return "danger-full-access", "danger-full-access"
    return None, None


def overrides(cfg: Dict[str, Any], kind: str, run_dir: Path) -> Dict[str, Any]:
    s = settings(cfg)
    limits = dict(s["limits"] if kind == "probe" else s["expand_limits"])
    codex: Dict[str, Any] = {"bin": str(wrapper_path(Path(run_dir).resolve())),
                             "models": {r: config.inner_model(cfg, r) for r in ENGINE_ROLES},
                             "efforts": {r: config.inner_effort(cfg, r) for r in ENGINE_ROLES}}
    root_sb, child_sb = sandbox_pair(cfg)
    if root_sb:
        codex["root_sandbox"] = root_sb
    if child_sb:
        codex["child_sandbox"] = child_sb
    ws = s["web_search"] if s["web_search"] is not None else config.web_search(cfg, "explorer")
    codex["web_search"] = "live" if ws else "disabled"
    net = s["child_network"] if s["child_network"] is not None else config.shell_network(cfg, "explorer")
    codex["child_network_access"] = bool(net)
    extra = []
    if s["engine_mcp_required"]:
        extra.append("mcp_servers.ramulus.required=true")
    if (child_sb or "workspace-write") == "workspace-write" and cfg.get("block_slash_tmp", True):
        extra.append("sandbox_workspace_write.exclude_slash_tmp=true")
    if cfg.get("hide_api_key_from_commands", True):
        extra.append("shell_environment_policy.ignore_default_excludes=false")
    if extra:
        codex["extra_config"] = extra
    capacity_patterns = [
        r"\b429\b", r"rate.?limit", r"too many requests", r"overloaded",
        r"\bcapacity\b", r"\b503\b", r"\b529\b", r"service unavailable",
        r"server_is_overloaded", r"thread limit", r"agent limit",
        r"temporarily unavailable", r"try again later",
        r"tls handshake", r"stream disconnected", r"unexpected eof",
        r"connection reset", r"high demand", r"\b502\b", r"\b504\b",
        r"context deadline exceeded", r"websocket protocol error",
    ]
    return {"limits": limits, "codex": codex, "capacity": {"patterns": capacity_patterns}}


def root_command(camp: Path) -> List[str]:
    camp = Path(camp)
    return [sys.executable, str(PROCWRAP), "--lock", str(camp / ".ramulus" / "lock"), "--",
            sys.executable, "-m", "ramulus", "root", str(camp), "--headless"]


def call(cmd: List[str], *, env: Dict[str, str], cwd: Path, timeout: float = CLI_TIMEOUT) -> subprocess.CompletedProcess:
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, text=True,
                         env=env, cwd=str(cwd), start_new_session=True)
    try:
        out, err = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        _kill_group(p)
        p.communicate()
        raise
    except KeyboardInterrupt:
        try:
            p.communicate(timeout=CLI_GRACE)
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            _kill_group(p)
            p.communicate()
        raise
    return subprocess.CompletedProcess(cmd, p.returncode, out, err)


def _kill_group(p: subprocess.Popen) -> None:
    try:
        os.killpg(p.pid, 9)
    except OSError:
        try:
            p.kill()
        except OSError:
            pass


class EngineCLI:
    def __init__(self, cfg: Dict[str, Any], run_dir: Path, probe_dir: Path, camp: Path,
                 errors: Optional[List[Dict[str, Any]]] = None, log=None):
        self.cfg, self.run_dir, self.dir, self.camp = cfg, Path(run_dir), Path(probe_dir), Path(camp)
        self.errors = errors if errors is not None else []
        self.log = log

    def env(self, with_package: bool = False) -> Dict[str, str]:
        return engine_env(self.cfg, self.run_dir, self.dir, with_package=with_package)

    def run(self, *args: str, ok_codes: Tuple[int, ...] = (0,), record: bool = True) -> Tuple[bool, str]:
        cmd = [sys.executable, "-m", "ramulus", *args]
        try:
            r = call(cmd, env=self.env(), cwd=self.dir)
        except (subprocess.TimeoutExpired, OSError) as exc:
            if record:
                self.errors.append({"at": now_iso(), "command": "ramulus " + " ".join(args), "returncode": None,
                                    "output": str(exc)[-2000:]})
            return False, ""
        if r.returncode not in ok_codes:
            if record:
                self.errors.append({"at": now_iso(), "command": "ramulus " + " ".join(args), "returncode": r.returncode,
                                    "output": ((r.stderr or "") + (r.stdout or "")).strip()[-2000:]})
            return False, r.stdout or ""
        return True, r.stdout or ""

    def json_of(self, text: str) -> Any:
        try:
            return json.loads(text)
        except ValueError:
            return None

    def approve(self) -> bool:
        return self.run("approve", str(self.camp))[0]

    def revise(self, feedback: str) -> bool:
        return self.run("revise", str(self.camp), "--feedback", feedback)[0]

    def review(self) -> Optional[Dict[str, Any]]:
        ok, out = self.run("review", str(self.camp), "--json")
        return self.json_of(out) if ok else None

    def pause(self) -> bool:
        if is_paused(self.camp) or is_closed(self.camp):
            return True
        return self.run("pause", str(self.camp))[0]

    def unpause(self) -> bool:
        if not is_paused(self.camp):
            return True
        return self.run("unpause", str(self.camp))[0]

    def resume(self) -> bool:
        return self.run("resume", str(self.camp))[0]

    def stop(self, job_id: str) -> bool:
        return self.run("stop", str(self.camp), job_id)[0]

    def process(self, job_id: str) -> bool:
        return self.run("process", str(self.camp), job_id)[0]

    def retry(self, job_id: str) -> bool:
        return self.run("retry", str(self.camp), job_id)[0]

    def limits(self, limits: Dict[str, int]) -> bool:
        args = ["limits", str(self.camp)]
        for k in config.INNER_LIMIT_KEYS:
            if k in limits:
                args += ["--" + k.replace("_", "-"), str(int(limits[k]))]
        return self.run(*args)[0]

    def checkpoint(self) -> Optional[Dict[str, Any]]:
        ok, out = self.run("checkpoint", str(self.camp), ok_codes=(0, 1))
        return self.json_of(out) if ok else None

    def audit(self) -> Optional[Dict[str, Any]]:
        ok, out = self.run("audit", str(self.camp), ok_codes=(0, 1))
        return self.json_of(out) if ok else None

    def report(self, out: Path) -> bool:
        return self.run("report", str(self.camp), "--out", str(out))[0]

    def status(self) -> Optional[Dict[str, Any]]:
        ok, out = self.run("status", str(self.camp), "--json")
        return self.json_of(out) if ok else None

    def new(self, question: Path, overrides_: Dict[str, Any], *, context: Optional[Path] = None,
            baselines: Optional[List[Path]] = None, auto_approve: bool = False, start: bool = True,
            note: str = "") -> Dict[str, Any]:
        cmd = [sys.executable, "-m", "qloop.inner_new", str(self.camp), str(question),
               "--overrides", json.dumps(overrides_)]
        if context is not None:
            cmd += ["--context", str(context)]
        for b in baselines or []:
            cmd += ["--baseline", str(b)]
        if auto_approve:
            cmd.append("--auto-approve")
        if not start:
            cmd.append("--no-start")
        if note:
            cmd += ["--note", note]
        try:
            r = call(cmd, env=self.env(with_package=True), cwd=self.dir)
        except (subprocess.TimeoutExpired, OSError) as exc:
            raise RuntimeError(f"Failed to create engine campaign: {exc}") from exc
        if r.returncode != 0:
            raise RuntimeError(f"Failed to create engine campaign {self.camp} (exit code {r.returncode}):\n"
                               + ((r.stderr or "") + (r.stdout or "")).strip()[-2000:])
        lines = (r.stdout or "").strip().splitlines()
        try:
            return json.loads(lines[-1]) if lines else {}
        except ValueError:
            return {}


def campaign_json(camp: Path) -> Dict[str, Any]:
    return read_json(Path(camp) / ".ramulus" / "campaign.json", {}) or {}


def setup_state(camp: Path) -> Optional[str]:
    return (campaign_json(camp).get("setup") or {}).get("state")


def _as_dict(v: Any) -> Dict[str, Any]:
    if isinstance(v, dict):
        return v
    if isinstance(v, str) and v.strip().startswith("{"):
        try:
            return json.loads(v)
        except ValueError:
            pass
        try:
            import ast
            out = ast.literal_eval(v)
            return out if isinstance(out, dict) else {}
        except (ValueError, SyntaxError):
            return {}
    return {}


def jobs(camp: Path) -> List[Dict[str, Any]]:
    out = []
    for jf in sorted((Path(camp) / ".ramulus" / "jobs").glob("J*/job.json")):
        j = read_json(jf, None)
        if isinstance(j, dict) and j.get("job_id"):
            j["submission"] = _as_dict(j.get("submission"))
            out.append(j)
    return out


def job_map(camp: Path) -> Dict[str, Dict[str, Any]]:
    return {j["job_id"]: j for j in jobs(camp)}


def journal(camp: Path) -> List[Dict[str, Any]]:
    p = Path(camp) / ".ramulus" / "journal.jsonl"
    out = []
    try:
        with open(p, encoding="utf-8") as fh:
            for line in fh:
                line = line.strip()
                if line:
                    try:
                        out.append(json.loads(line))
                    except ValueError:
                        pass
    except OSError:
        pass
    return out


def exit_events(camp: Path, since: int = 0) -> List[Dict[str, Any]]:
    meta = job_map(camp)
    seen = set()
    out = []
    for i, e in enumerate(journal(camp)):
        if e.get("event") != "job_exited":
            continue
        jid = e.get("job_id")
        job = meta.get(jid, {})
        if job.get("kind") == "setup":
            continue
        stopped = e.get("actor") == "operator" and any(STOP_NOTE in str(n) for n in job.get("notes") or [])
        counted = jid not in seen and not stopped
        seen.add(jid)
        if i < since:
            continue
        out.append({"index": i, "job_id": jid, "actor": e.get("actor"), "outcome": e.get("outcome"),
                    "kind": job.get("kind"), "target": job.get("target"), "counted": counted,
                    "why_not": None if counted else ("stopped" if stopped else "duplicate")})
    return out


KIND_LABELS = {
    "setup": "setup",
    "selector": "route selection",
    "construction": "construction",
    "repair": "repair",
    "salvage": "salvage",
    "check": "check",
}


def fruitless_streaks(camp: Path, since: int = 0) -> List[Dict[str, Any]]:
    meta = job_map(camp)
    streaks: Dict[Tuple[str, str], Dict[str, Any]] = {}
    for e in exit_events(camp, since):
        if not e["counted"] or e.get("outcome") == CAPACITY_OUTCOME:
            continue
        key = (str(e.get("kind")), str(e.get("target")))
        job = meta.get(e.get("job_id"), {})
        if e.get("outcome") == "submitted" or job.get("submission"):
            streaks.pop(key, None)
            continue
        s = streaks.setdefault(key, {"kind": key[0], "target": key[1], "count": 0, "jobs": []})
        s["count"] += 1
        s["jobs"].append(e.get("job_id"))
    return list(streaks.values())


def research_exits(camp: Path, since: int = 0) -> int:
    return sum(1 for e in exit_events(camp, since) if e["counted"])


def not_counted_exits(camp: Path, since: int = 0) -> Dict[str, int]:
    out = {"stopped": 0, "duplicate": 0}
    for e in exit_events(camp, since):
        if not e["counted"]:
            out[e["why_not"]] += 1
    return out


def counted_kinds(camp: Path, since: int = 0) -> Dict[str, int]:
    out: Dict[str, int] = {}
    for e in exit_events(camp, since):
        if e["counted"]:
            out[str(e["kind"])] = out.get(str(e["kind"]), 0) + 1
    return out


def exit_outcomes(camp: Path, since: int = 0) -> Dict[str, int]:
    out: Dict[str, int] = {}
    for e in exit_events(camp, since):
        if e["counted"]:
            k = str(e.get("outcome") or "unknown")
            out[k] = out.get(k, 0) + 1
    return out


def launch_failures(camp: Path, since: int = 0) -> int:
    return sum(1 for e in exit_events(camp, since) if e["counted"] and e.get("outcome") in FATAL_OUTCOMES + (CAPACITY_OUTCOME,))


def last_event_at(camp: Path) -> Optional[str]:
    j = journal(camp)
    return j[-1].get("at") if j else None


def unprocessed(camp: Path) -> List[str]:
    return [j["job_id"] for j in jobs(camp) if j.get("kind") != "setup" and j.get("state") == "exited"
            and j.get("submission")]


def running_jobs(camp: Path) -> List[str]:
    return [j["job_id"] for j in jobs(camp) if j.get("state") == "running"]


def pid_alive(pid: Any) -> bool:
    if not isinstance(pid, int) or pid <= 0:
        return False
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    try:
        stat = Path(f"/proc/{pid}/stat").read_text()
        return stat.rsplit(")", 1)[1].split()[0] != "Z"
    except (OSError, IndexError):
        return True


def live_jobs(camp: Path) -> List[str]:
    return [j["job_id"] for j in jobs(camp)
            if j.get("state") == "running" and (pid_alive(j.get("runner_pid")) or pid_alive(j.get("codex_pid")))]


def blocked_jobs(camp: Path) -> List[Dict[str, Any]]:
    return [j for j in jobs(camp) if j.get("state") == "blocked"]


def is_closed(camp: Path) -> bool:
    return bool(campaign_json(camp).get("closed"))


def is_paused(camp: Path) -> bool:
    return bool(campaign_json(camp).get("paused"))


def pack_for_review(camp: Path) -> Optional[Dict[str, Any]]:
    camp = Path(camp)
    approved = camp / ".ramulus" / "pack" / "pack.json"
    cand = (campaign_json(camp).get("setup") or {}).get("candidate")
    path = None
    if approved.exists():
        path = approved
    elif cand:
        p = camp / ".ramulus" / "setup" / "candidates" / cand / "pack.json"
        if p.exists():
            path = p
    if not path:
        return None
    notes = path.parent / "NOTES.md"
    if not notes.exists() and cand:
        alt = camp / ".ramulus" / "setup" / "candidates" / cand / "NOTES.md"
        notes = alt if alt.exists() else notes
    try:
        pack = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    return {"path": str(path), "pack": pack, "notes": notes.read_text(encoding="utf-8") if notes.exists() else "",
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


def wait_quiet(seconds: float, stop=None, step: float = 0.5) -> bool:
    end = time.monotonic() + max(0.0, float(seconds))
    while True:
        if stop is not None and stop():
            return True
        left = end - time.monotonic()
        if left <= 0:
            return False
        time.sleep(min(step, left))
