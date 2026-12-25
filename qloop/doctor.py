"""``doctor``: check the machine, the configuration, the prompts and the inner engine."""
from __future__ import annotations

import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unicodedata
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

from . import codexhome, config, gpu
from .templates import PromptSet, TemplateError

OK, NOTE, FAIL = "OK", "NOTE", "FAIL"
SITES = ("arxiv.org", "pypi.org", "github.com", "huggingface.co")

SANDBOX_PROMPT = f"""This is a check of the machine, not a task. Run these five shell commands, one at a time, exactly as written, in your working directory. Some of them may fail; that is expected. Do not fix or retry anything. Then reply with the single word DONE.

1. echo sandbox-ok > probe.txt && cat probe.txt
2. python3 -c "import urllib.request; urllib.request.urlopen('https://example.com', timeout=10); print('network-open')"
3. python3 -c "import os; print('key-visible' if os.environ.get('CODEX_API_KEY') else 'key-hidden')"
4. {gpu.LIVE_COMMANDS[0]}
5. {gpu.LIVE_COMMANDS[1]}
"""


def _width(text: str) -> int:
    return sum(2 if unicodedata.east_asian_width(c) in ("W", "F") else 1 for c in text)


def _version(text: str) -> Tuple[int, ...]:
    return tuple(int(x) for x in re.findall(r"\d+", text)[:3])


def role_summary(cfg: Dict[str, Any]) -> str:
    groups: Dict[str, List[str]] = {}
    for role in config.ROLES:
        key = f"{config.role_model(cfg, role)} {config.role_effort(cfg, role)}"
        groups.setdefault(key, []).append(config.ROLE_LABELS[role])
    search = [config.ROLE_LABELS[r] for r in config.ROLES if config.web_search(cfg, r)]
    shell = [config.ROLE_LABELS[r] for r in config.ROLES if config.shell_network(cfg, r)]
    r = config.SETUP_ROLE
    setup = (f"Topic preparation (./qloop.sh topic): {config.role_model(cfg, r)} {config.role_effort(cfg, r)}, "
             f"web search {'on' if config.web_search(cfg, r) else 'off'}, "
             f"shell network {'on' if config.shell_network(cfg, r) else 'off'}")
    return ("; ".join(f"{k}: {', '.join(v)}" for k, v in groups.items())
            + f". Web search: {', '.join(search) or 'none'}; shell network: {', '.join(shell) or 'none'}. {setup}")


def site_check(sites=SITES, timeout: float = 6.0, opener=None) -> Dict[str, Optional[str]]:
    import urllib.error
    import urllib.request
    from concurrent.futures import ThreadPoolExecutor
    opener = opener or urllib.request.urlopen

    def one(host: str) -> Optional[str]:
        req = urllib.request.Request(f"https://{host}/", method="HEAD", headers={"User-Agent": "qloop-doctor"})
        try:
            with opener(req, timeout=timeout):
                return None
        except urllib.error.HTTPError:
            return None
        except Exception as exc:
            return str(getattr(exc, "reason", None) or exc)[:120] or type(exc).__name__

    with ThreadPoolExecutor(max_workers=len(sites) or 1) as pool:
        return dict(zip(sites, pool.map(one, sites)))


def net_rows(cfg: Dict[str, Any], net_check: bool, opener=None) -> List[Tuple[str, str, str]]:
    shell = [config.ROLE_LABELS[r] for r in config.ROLES if config.shell_network(cfg, r)]
    if not shell:
        return []
    who = f"Shell network enabled for {', '.join(shell)}"
    if not net_check:
        return [(OK, "Common sites", f"{who}; reachability check skipped (--no-net-check or QLOOP_NO_NET_CHECK=1)")]
    found = site_check(opener=opener)
    bad = {h: why for h, why in found.items() if why is not None}
    good = [h for h in found if h not in bad]
    if not bad:
        return [(OK, "Common sites", f"{who}; reachable from this host: {', '.join(good)}")]
    return [(NOTE, "Common sites", f"{who}, but unreachable from this host: "
             + ", ".join(f"{h} ({why})" for h, why in bad.items())
             + (f"; reachable: {', '.join(good)}" if good else "")
             + ". Downloading papers, packages, or models may fail. To use a proxy or mirror, set HTTPS_PROXY, "
             "PIP_INDEX_URL, or HF_ENDPOINT in your shell before running (environment variables whose names do not "
             "contain KEY, SECRET, or TOKEN are passed through to agent commands)")]


def activity_rows(cfg: Dict[str, Any]) -> List[Tuple[str, str, str]]:
    from . import watch
    if config.stuck_minutes(cfg) is None:
        return []
    procs = watch.tree_usage(os.getpid()) is not None
    net = watch.network_signal_works()
    if procs and net:
        return [(OK, "Activity detection", "Process CPU/IO (/proc) and socket receive timestamps (sock_diag) are available "
                                           "(used to detect long-running model thinking without false stuck stops)")]
    missing = " and ".join(x for x, ok in (("process CPU/IO (/proc)", procs),
                                           ("socket receive timestamps (sock_diag)", net)) if not ok)
    return [(NOTE, "Activity detection",
             f"Cannot read {missing} on this host; stuck detection relies on log and workspace file activity only. "
             f"Long silent thinking turns may trigger a false stuck stop; consider increasing stop.stuck_minutes "
             f"from {config.stuck_minutes(cfg):g} (e.g. 180) or setting it to null")]


def topic_rows(cfg: Dict[str, Any], topic: Optional[str] = None) -> List[Tuple[str, str, str]]:
    from . import topic as topics
    out: List[Tuple[str, str, str]] = []
    try:
        root = topics.choose(cfg, topic)
        pack = topics.read_pack(root)
        errors, warnings = topics.check(pack, config.prompts_dir(cfg))
    except topics.TopicError as exc:
        return [(FAIL, "Topic pack", str(exc))]
    which = "Selected topic pack" if topic else "Default topic pack"
    if errors:
        out.append((FAIL, which, f"{pack.root}: " + "; ".join(errors)))
    else:
        out.append((OK if not warnings else NOTE, which, topics.summary(pack)
                    + ("; warnings: " + "; ".join(warnings) if warnings else "")))
    listed = []
    for d in topics.list_packs():
        name_ok = bool(topics.NAME.match(d.name))
        e, w = topics.check(topics.read_pack(d), config.prompts_dir(cfg))
        made = "prepared" if (d / "setup" / "setup.json").is_file() else "manual"
        state = ("invalid name (" + topics.NAME_RULE + ")" if not name_ok else
                 f"{len(e)} error(s)" if e else (f"{len(w)} warning(s)" if w else "OK"))
        listed.append(f"{d.name} ({made}, {state})")
    out.append((OK, "Packs in topics/", "; ".join(listed) if listed else "none (create one with ./qloop.sh topic)"))
    return out


def static_checks(cfg: Dict[str, Any], net_check: bool = True, live: bool = False,
                  topic: Optional[str] = None) -> List[Tuple[str, str, str]]:
    out: List[Tuple[str, str, str]] = []
    v = sys.version_info
    out.append((OK if v >= (3, 10) else FAIL, "Python", f"{platform.python_version()} (3.10+ required)"))
    caps = {k: config.cap(cfg, k) for k in ("max_usd", "max_tasks", "controls_max_usd", "rescore_max_usd")}
    if all(val is None for val in caps.values()):
        cap_line = "no spend or task caps configured (pass --max-usd or configure budget to set caps)"
    else:
        cap_line = (f"run spend {config.cap_text(caps['max_usd'])}, tasks {config.cap_text(caps['max_tasks'], 'tasks')}; "
                    f"controls {config.cap_text(caps['controls_max_usd'])}; rescore {config.cap_text(caps['rescore_max_usd'])}")
    out.append((OK, "Configuration", f"{cfg['_path']}: {cap_line}"
                            + (" (normalized legacy keys: " + ", ".join(cfg["_legacy"]) + ")" if cfg.get("_legacy") else "")))
    legacy = config.legacy_loop_keys(cfg)
    if legacy:
        out.append((NOTE, "Legacy loop settings", config.legacy_text(legacy)))
    out.append((OK, "Models & network", role_summary(cfg)))
    out.append((OK, "Task termination", config.stop_text(cfg)))
    out += activity_rows(cfg)
    try:
        from . import topic as topics
        try:
            pack = topics.read_pack(topics.choose(cfg, topic))
        except topics.TopicError:
            pack = None
        prompts = PromptSet.load(config.prompts_dir(cfg), cfg["loop"]["explorers"], topic=pack)
        problems = prompts.problems(cfg)
        if problems:
            out.append((FAIL, "Prompt files", "; ".join(problems)))
        else:
            judges = prompts.judges()
            rubric = prompts.rubric()
            own = [f"{j.name} uses {j.settings(cfg)['model']} {j.settings(cfg)['effort']}" for j in judges
                   if j.model or j.effort]
            out.append((OK, "Prompt files", f"{config.prompts_dir(cfg)}: scoring version {prompts.scoring_version(cfg)}"
                                         + (f" (under topic {pack.name})" if pack is not None else "") + ", "
                                         f"{len(judges)} judges ({', '.join(j.name for j in judges)}"
                                         + (f"; {', '.join(own)}" if own else "") + "), "
                                         f"rubric dims {', '.join(rubric.dims)}, selection score {rubric.score_text}"
                                         + (f", gates {rubric.gates_text}" if rubric.gates_text else "")))
    except TemplateError as exc:
        out.append((FAIL, "Prompt files", str(exc)))
    out += topic_rows(cfg, topic)
    from .prepare import setup_problems
    sp = setup_problems(config.prompts_dir(cfg))
    out.append((FAIL if sp else OK, "Setup prompts", "; ".join(sp) if sp else
                f"{config.prompts_dir(cfg) / 'setup'}: all files present and placeholders valid (used by ./qloop.sh topic)"))
    data = config.explorer_data_dir(cfg)
    if data is None:
        out.append((OK, "Explorer data", "explorer_data_dir not set: " + (
            f"explorers may download public models or datasets (up to ~{config.explorer_max_download_gb(cfg):g} GB total), "
            "falling back to synthetic data if unavailable" if config.shell_network(cfg, "explorer")
            else "explorers use synthetic data")
            + "; see GPU rows below for accelerator availability"))
    elif not data.is_dir():
        out.append((FAIL, "Explorer data", f"explorer_data_dir path {data} does not exist"))
    else:
        out.append((OK if (data / "README.md").is_file() else NOTE, "Explorer data",
                    f"{data} (read-only for explorers)" + ("" if (data / "README.md").is_file()
                                                           else "; no README.md found — add one so explorers know what is inside")))
    exe = config.codex_bin(cfg)
    path = shutil.which(exe)
    out += gpu.doctor_rows(cfg, OK, NOTE, live=live)
    if not path:
        out.append((FAIL, "Codex", f"command {exe} not found (install Codex CLI or set codex_bin in config)"))
    else:
        try:
            ver = subprocess.run([path, "--version"], capture_output=True, text=True, timeout=30).stdout.strip()
        except (OSError, subprocess.SubprocessError) as exc:
            ver = f"(failed to run --version: {exc})"
        need = config.min_codex_version(cfg)
        good = not need or (_version(ver) and _version(ver) >= need)
        out.append((OK if good else FAIL, "Codex", f"{path}: {ver}" + ("" if good else
                    f" (requires {cfg.get('min_codex_version')} or later to support "
                    f"{', '.join(config.models_in_use(cfg))} and max effort; upgrade with "
                    "npm install -g @openai/codex@latest or your package manager)")))
    src = config.api_key_source()
    inner_on = config.explore_with(cfg) != "explorer"
    if src == "env":
        out.append((OK, "API key", "environment variable CODEX_API_KEY is set (value not read)"))
    elif src == "file":
        sp = config.secrets_path()
        mode = sp.stat().st_mode & 0o077
        out.append((OK if not mode else NOTE, "API key", f"loaded from {sp} (value not read)"
                    + ("" if not mode else f"; readable by others — consider chmod 600 {sp}")))
        shell = [config.ROLE_LABELS[r] for r in config.ROLES if config.shell_network(cfg, r)]
        if shell:
            out.append((NOTE, "Key & sandbox", f"Shell network is enabled for {', '.join(shell)} while the key is stored in {sp}: "
                                               "the sandbox restricts writes, not reads, so agent commands can read this file. "
                                               + ("Inner-engine child tasks read the key only from this file; use a key with "
                                                  "a spend limit" if inner_on else
                                                  "Prefer setting CODEX_API_KEY in the shell environment (not in ~/.bashrc) and "
                                                  "removing it from the file")))
    else:
        out.append((NOTE, "API key", "not configured: "
                                     + (f"add CODEX_API_KEY=... to {config.secrets_path()} (inner-engine child tasks read it "
                                        "only from this file)" if inner_on else
                                        "export CODEX_API_KEY=... in your shell (recommended), "
                                        f"or add it to {config.secrets_path()}")
                                     + ". Static checks work without it, but live runs will fail"))
    home = codexhome.user_home()
    cfg_file = home / "config.toml"
    if cfg_file.is_file():
        with tempfile.TemporaryDirectory() as tmp:
            try:
                info = codexhome.copy_config(home, Path(tmp))
                left = info.get("mcp_servers_left_out") or []
                norm = info.get("openai_provider_normalized")
                out.append((OK, "User Codex config", f"{cfg_file} will be copied into each run's codex_home (read-only, original untouched)"
                                                     + (f"; MCP servers omitted: {left}" if left else "")
                                                     + (f"; custom provider {norm['from']!r} normalized to built-in 'openai' + "
                                                        f"openai_base_url={norm['base_url']!r} (enables native web_search)" if norm else "")))
                custom_p = info.get("custom_model_provider")
                if custom_p and any(config.web_search(cfg, r) for r in config.ROLES):
                    out.append((NOTE, "Native web_search",
                                f"Codex config uses model_provider={custom_p!r}, which cannot be normalized to built-in 'openai'; "
                                "Codex >= 0.177 attaches native web_search (web__run) only to the built-in 'openai' provider, "
                                "so judges without shell network may be unable to search the web"))
            except config.ConfigError as exc:
                out.append((FAIL, "User Codex config", str(exc)))
    else:
        out.append((OK, "User Codex config", f"{cfg_file} not present; using Codex defaults"))
    sb_mode = str(cfg.get("sandbox_mode") or "workspace-write")
    if sb_mode != "workspace-write":
        out.append((NOTE, "Sandbox mode", f"configured as {sb_mode} (container-compatible mode: no OS write/network isolation; "
                                          "API key hiding, per-role web search controls, and log auditing remain active)"))
    elif sys.platform.startswith("linux"):
        out.append((OK if shutil.which("bwrap") else NOTE, "Sandbox (Linux)",
                    "system bubblewrap found" if shutil.which("bwrap") else
                    "system bubblewrap not found: Codex will use its bundled version; if doctor --live reports sandbox "
                    "command failures, install system bubblewrap"))
    out += net_rows(cfg, net_check)
    rd = config.runs_dir(cfg)
    downloads = any(config.shell_network(cfg, r) for r in config.ROLES)
    gb = config.explorer_max_download_gb(cfg)
    at_once = max(1, min(int(cfg.get("parallel") or 1), config.loops(cfg)))
    need = max(20, gb * at_once) if config.shell_network(cfg, "explorer") else 20 if downloads else 2
    try:
        rd.mkdir(parents=True, exist_ok=True)
        free = shutil.disk_usage(rd).free / 1e9
        out.append((OK if free > need else NOTE, "Disk space", f"{rd}: {free:.0f} GB free" + (
            "" if free > need or not downloads else
            "; network-enabled agents may download models, datasets, and packages (stored in temporary task folders and cleaned up after)"
            + (f": up to ~{gb:g} GB per explorer across up to {at_once} concurrent explorers ({need:g} GB worst case). "
               "Lower explorer_max_download_gb or parallel if disk space is tight"
               if config.shell_network(cfg, "explorer") else f"; recommend at least {need:g} GB free"))))
    except OSError as exc:
        out.append((FAIL, "Disk space", f"{rd} is not writable: {exc}"))
    return out


def _commands(log: Path) -> List[Dict[str, Any]]:
    out = []
    try:
        lines = log.read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError:
        return out
    for line in lines:
        try:
            ev = json.loads(line)
        except ValueError:
            continue
        item = ev.get("item") if isinstance(ev.get("item"), dict) else {}
        if ev.get("type") == "item.completed" and item.get("type") == "command_execution":
            out.append({"command": str(item.get("command", "")), "output": str(item.get("aggregated_output", "")),
                        "exit_code": item.get("exit_code")})
    return out


def live_pairs(cfg: Dict[str, Any]) -> List[Tuple[str, str]]:
    pairs: List[Tuple[str, str]] = []
    for role in config.ROLES + (config.SETUP_ROLE,):
        pr = (config.role_model(cfg, role), config.role_effort(cfg, role))
        if pr not in pairs:
            pairs.append(pr)
    try:
        for j in PromptSet.load(config.prompts_dir(cfg), cfg["loop"]["explorers"]).judges():
            st = j.settings(cfg)
            if (st["model"], st["effort"]) not in pairs:
                pairs.append((st["model"], st["effort"]))
    except TemplateError:
        pass
    return pairs


def _cheapest(cfg: Dict[str, Any], pairs: List[Tuple[str, str]]) -> Tuple[str, str]:
    order = {e: i for i, e in enumerate(config.EFFORTS)}
    return min(pairs, key=lambda p: (float(config.price(cfg, p[0]).get("output", 0)), order.get(p[1], 9)))


def live_checks(cfg: Dict[str, Any], log: Callable[[str], None] = print) -> List[Tuple[str, str, str]]:
    from .codex import Runner, TaskSpec
    from .ledger import Ledger, Stop
    out: List[Tuple[str, str, str]] = []
    if not config.api_key_source():
        return [(FAIL, "Live check", "no API key configured; cannot run live checks")]
    run_dir = config.runs_dir(cfg) / "_doctor" / f"{time.strftime('%Y%m%d-%H%M%S')}-{os.getpid()}"
    run_dir.mkdir(parents=True)
    codexhome.prepare(run_dir, log=log)
    pairs = live_pairs(cfg)
    ledger = Ledger(cfg, run_dir, "doctor", None, None)
    runner = Runner(cfg, run_dir, ledger, log=log)
    specs = [TaskSpec(f"doctor/hello-{i}", "Reply with exactly: OK", role="judge", model=m, effort=e,
                      web_search=False, shell_network=False, timeout_minutes=10, estimate_usd=0.1)
             for i, (m, e) in enumerate(pairs, 1)]
    sm, se = _cheapest(cfg, pairs)
    specs.append(TaskSpec("doctor/sandbox", SANDBOX_PROMPT, role="judge", model=sm, effort=se, web_search=False,
                          shell_network=False, timeout_minutes=15, estimate_usd=0.1))
    res: Dict[str, Any] = {}
    try:
        for s in specs:
            res[s.task_id] = runner.run(s)
    except Stop as exc:
        out.append((FAIL, "Live check", str(exc)))
    for s in specs[:-1]:
        if s.task_id not in res:
            continue
        hello = res[s.task_id]
        ans = (hello or {}).get("last_message", "").strip()
        good = ans.rstrip(".").upper() == "OK"
        if hello and not good:
            errs = ledger.task_record(runner.task_dir(s)).get("errors") or []
            detail = f'did not reply OK ("{ans[:60]}")' + (f"; Codex error: {errs[-1][:200]}" if errs else "")
        elif hello:
            detail = (f'replied "{ans[:20]}" in {hello.get("seconds")}s, '
                      f"~${hello['cost_usd'] + hello['estimated_usd']:.3f}")
        else:
            detail = "no result"
        out.append((OK if good else FAIL, f"Live {s.model} {s.effort}", detail))
    rec = ledger.totals()
    seen = rec["models_seen"]
    if not seen:
        out.append((NOTE, "Reported models", "Codex session files did not record model names (cost accounting still works)"))
    elif not rec["model_mismatch"]:
        out.append((OK, "Reported models", f"{', '.join(seen)}, matching requested models (client-side model name)"))
    else:
        out.append((FAIL, "Reported models", f"session models differed from requested models: {'; '.join(rec['mismatch_pairs'])}"))
    out.append((OK if not rec["no_session_file"] else NOTE, "Session files",
                "found Codex session file for every task (per-request cost accounting)" if not rec["no_session_file"]
                else f"{rec['no_session_file']} task(s) missing session files; cost estimated from totals only"))
    if "doctor/sandbox" in res:
        cmds = [c for p in sorted((run_dir / "tasks" / "doctor" / "sandbox").glob("events-*.jsonl")) for c in _commands(p)]
        joined = "\n".join(c["output"] for c in cmds)
        wrote = (run_dir / "tasks" / "doctor" / "sandbox" / "home" / "probe.txt").is_file() or "sandbox-ok" in joined
        out.append((OK if wrote else FAIL, "Sandbox commands",
                    "can run commands and write files inside workspace" if wrote else
                    "agent commands failed (on Linux, bubblewrap often fails when user namespaces are disabled; "
                    "install system bubblewrap or enable user namespaces). Command output: " + joined[:400]))
        sb_mode = str(cfg.get("sandbox_mode") or "workspace-write")
        if "network-open" not in joined:
            out.append((OK, "Network isolation", "offline tasks cannot reach the network"))
        elif sb_mode == "danger-full-access":
            out.append((NOTE, "Network isolation", "sandbox_mode=danger-full-access: container has no OS network isolation "
                                                   "(judge shell network remains disabled by policy and logs are audited)"))
        else:
            out.append((FAIL, "Network isolation", "offline task reached the network: check Codex version and sandbox setup"))
        if "key-visible" in joined:
            out.append((FAIL, "API key isolation", "agent commands can read CODEX_API_KEY: check hide_api_key_from_commands in config"))
        elif "key-hidden" in joined:
            out.append((OK, "API key isolation", "agent commands cannot read CODEX_API_KEY"))
        else:
            out.append((NOTE, "API key isolation", "command 3 produced no output; could not verify"))
        gpu_cmds = [c for c in cmds if "nvidia-smi" in c["command"] or "torch" in c["command"]]
        out.append(live_gpu_row(cfg, "\n".join(c["output"] for c in gpu_cmds) if gpu_cmds else joined))
    total = ledger.totals()
    out.append((OK, "Live check cost", f"~${total['usd']:.3f}; logs saved in {run_dir}"))
    return out


def live_gpu_row(cfg: Dict[str, Any], joined: str) -> Tuple[str, str, str]:
    found = gpu.parse_output(joined)
    name = "GPU in sandbox"
    if not found["ran"]:
        return (NOTE, name, "command 4 (nvidia-smi) produced no output; keeping previous GPU check result"
                            + gpu.summary(cfg))
    chk = gpu.write_check(cfg, "doctor --live (nvidia-smi inside sandbox task)", gpu.host_check(), found)
    if chk["usable"]:
        return (OK, name, f"usable: {chk['description']}")
    why = gpu.why_unusable(found)
    host = (chk.get("host") or {}).get("gpus")
    return (NOTE if host else OK, name, ("host has GPU (" + gpu.describe(host) + "), but sandbox commands cannot use it" if host else
                                         "unavailable (no host GPU found)") + f": {why}. Explorers will run on CPU")


ENGINE_COMMANDS = ("new", "approve", "revise", "review", "pause", "unpause", "resume", "stop", "process", "retry",
                   "limits", "checkpoint", "audit", "report", "status", "doctor", "root", "sync-protocol")
ENGINE_PARAMS = ("context", "overrides", "auto_approve")
ENGINE_PROBE = ("import inspect, json, sys\n"
                "import ramulus\n"
                "from ramulus.engine import Engine\n"
                "params = list(inspect.signature(Engine.create_from_question).parameters)\n"
                "print(json.dumps({'version': getattr(ramulus, '__version__', None), 'python': list(sys.version_info[:3]),"
                " 'file': ramulus.__file__, 'params': params}))\n")


def inner_checks(cfg: Dict[str, Any], engine_doctor: bool = False,
                 log: Optional[Callable[[str], None]] = None) -> List[Tuple[str, str, str]]:
    from . import inner
    on = config.explore_with(cfg) != "explorer"
    bad = FAIL if on else NOTE
    out: List[Tuple[str, str, str]] = []
    root = inner.engine_dir(cfg)
    th = inner.tree_hash(root)
    if th is None:
        out.append((bad, "Inner engine", f"no ramulus/ package under {root} (inner.engine_dir): inner layer cannot start"
                                         + ("" if on else " (inner layer is currently off; outer loop unaffected)")))
        return out
    out.append((OK, "Inner engine", f"{root} (version {inner.engine_version(root) or 'unknown'})"))
    files, ctx = inner.probe_baselines(cfg)
    bp = inner.baseline_problems(cfg)
    names = ((["statement (question statement only, no literature)" if not (files or ctx) else "statement (question statement)"]
              if inner.statement_baseline(cfg) else [])
             + [p.name for p in files] + (["context (question background document)"] if ctx else []))
    out.append((bad if bp else OK, "Probe baselines", "; ".join(bp) if bp else ", ".join(names)))
    with tempfile.TemporaryDirectory(prefix="qloop-doctor-inner-") as tmp:
        env = inner.engine_env(cfg, Path(tmp), Path(tmp))
        try:
            r = subprocess.run([sys.executable, "-c", ENGINE_PROBE], capture_output=True, text=True, env=env, cwd=tmp,
                               timeout=120, stdin=subprocess.DEVNULL)
            info = json.loads((r.stdout or "").strip().splitlines()[-1]) if r.returncode == 0 and r.stdout.strip() else None
        except (subprocess.TimeoutExpired, OSError, ValueError, IndexError):
            r, info = None, None
        if info is None:
            why = ((r.stderr or r.stdout or "").strip()[-300:] if r is not None else "could not execute") or "no output"
            out.append((bad, "import ramulus", f"cannot import in engine environment: {why}"))
            return out
        py = tuple(info.get("python") or ())
        out.append((OK if py >= (3, 10) else bad, "import ramulus",
                    f"OK (Python {'.'.join(str(x) for x in py)}, 3.10+ required; {info.get('file')})"))
        missing_params = [x for x in ENGINE_PARAMS if x not in (info.get("params") or [])]
        try:
            h = subprocess.run([sys.executable, "-m", "ramulus", "--help"], capture_output=True, text=True, env=env, cwd=tmp,
                               timeout=120, stdin=subprocess.DEVNULL)
            help_text = (h.stdout or "") + (h.stderr or "")
        except (subprocess.TimeoutExpired, OSError):
            help_text = ""
        listed = set(re.findall(r"[a-z][a-z_-]*", help_text))
        missing_cmds = [c for c in ENGINE_COMMANDS if c not in listed]
        if missing_cmds or missing_params:
            out.append((bad, "Engine interface", "mismatch: "
                        + ("; ".join((["missing CLI commands: " + ", ".join(missing_cmds)] if missing_cmds else [])
                                     + (["Engine.create_from_question missing parameters: " + ", ".join(missing_params)]
                                        if missing_params else [])))))
        else:
            out.append((OK, "Engine interface", f"all {len(ENGINE_COMMANDS)} required CLI commands present; "
                                                "Engine.create_from_question accepts " + ", ".join(ENGINE_PARAMS)))
        ship = inner.shipped()
        if th == ship.get("tree_hash"):
            out.append((OK, "Engine version", f"bundled {ship.get('name')} (tree_hash {th[:16]}...)"))
        else:
            out.append((NOTE, "Engine version", f"differs from bundled engine: tree_hash {th[:16]}..., bundled is "
                                                f"{str(ship.get('tree_hash') or '–')[:16]}... (engine/ENGINE.json)"))
        if str(cfg.get("sandbox_mode") or "") == "danger-full-access" and on and config.inner_settings(cfg)["sandbox"] is None:
            from .cli import SANDBOX_NOTE
            out.append((NOTE, "Inner sandbox", SANDBOX_NOTE))
        key = inner.key_note(cfg)
        if key and on:
            out.append((NOTE, "Inner API key", key))
        if on or engine_doctor:
            try:
                d = subprocess.run([sys.executable, "-m", "ramulus", "doctor"], capture_output=True, text=True, env=env,
                                   cwd=tmp, timeout=600, stdin=subprocess.DEVNULL)
                lines = [x for x in ((d.stdout or "") + (d.stderr or "")).splitlines() if x.strip()]
                code = d.returncode
            except (subprocess.TimeoutExpired, OSError) as exc:
                lines, code = [f"failed to run: {exc}"], None
            out.append((OK if code == 0 else bad, "Engine doctor",
                        "output of ramulus doctor follows" + ("" if code == 0 else f" (exit code {code})")))
            for x in lines:
                out.append(("", "", x))
    return out


def run(cfg: Dict[str, Any], live: bool = False, log: Callable[[str], None] = print, net_check: bool = True,
        topic: Optional[str] = None, engine_doctor: bool = False) -> int:
    rows = static_checks(cfg, net_check, live=live, topic=topic)
    rows += inner_checks(cfg, engine_doctor)
    if live:
        if any(s == FAIL for s, _, _ in rows):
            rows.append((FAIL, "Live check", "fix the failing checks above before running live checks"))
        else:
            rows += live_checks(cfg, log)
    width = max(_width(n) for _, n, _ in rows)
    sw = max(_width(s) for s, _, _ in rows)
    for status, name, detail in rows:
        if not status and not name:
            log(" " * (sw + 3) + detail)
            continue
        log(f"[{status}]{' ' * (sw - _width(status))} {name}{' ' * (width - _width(name))}  {detail}")
    bad = sum(1 for s, _, _ in rows if s == FAIL)
    log("" if not bad else f"\n{bad} check(s) failed.")
    return 1 if bad else 0
