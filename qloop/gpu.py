"""Check whether the commands of the explorers can use a GPU."""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

from . import config
from .util import now_iso, read_json, write_json

CHECK_FILE = "gpu_check.json"
SMI_ARGS = "--query-gpu=name,memory.total --format=csv,noheader"
START = "qloop-sandbox-start"
SMI_EXIT = "qloop-nvidia-smi-exit="
TORCH = "qloop-torch-cuda"
SCRIPT = (f"echo {START}; \"${{QLOOP_NVIDIA_SMI:-nvidia-smi}}\" {SMI_ARGS} 2>&1; echo \"{SMI_EXIT}$?\"; "
          f"python3 -c \"import torch; print('{TORCH}', torch.cuda.is_available())\" 2>&1 | tail -n 1")
LIVE_COMMANDS = (f'nvidia-smi {SMI_ARGS}; echo "{SMI_EXIT}$?"',
                 f"python3 -c \"import torch; print('{TORCH}', torch.cuda.is_available())\"")
_MEM = re.compile(r"^\d+(?:\.\d+)?\s*(?:MiB|GiB|MB|GB)$", re.I)


def smi() -> str:
    return os.environ.get("QLOOP_NVIDIA_SMI") or "nvidia-smi"


def parse_gpus(text: str) -> List[str]:
    out = []
    for line in (text or "").splitlines():
        parts = [p.strip() for p in line.strip().split(",")]
        if len(parts) == 2 and parts[0] and _MEM.match(parts[1]):
            out.append(f"{parts[0]}, {parts[1]}")
    return out


def parse_output(text: str) -> Dict[str, Any]:
    text = text or ""
    m = re.search(re.escape(SMI_EXIT) + r"(\d+)", text)
    t = re.search(re.escape(TORCH) + r"\s+(True|False)", text)
    gpus = parse_gpus(text)
    before = text[:m.start()] if m else text
    if START in before:
        before = before.split(START, 1)[1]
    smi_lines = [ln.strip() for ln in before.splitlines() if ln.strip()]
    return {"ran": START in text or m is not None, "gpus": gpus, "smi_exit": int(m.group(1)) if m else None,
            "smi_output": "\n".join(smi_lines[-5:])[:400], "torch_cuda": None if not t else t.group(1) == "True",
            "output": text.strip()[-800:]}


def usable(sandbox: Optional[Dict[str, Any]]) -> bool:
    return bool(sandbox and sandbox.get("ran") and sandbox.get("gpus") and sandbox.get("torch_cuda") is not False)


def describe(gpus: List[str]) -> str:
    if not gpus:
        return ""
    if len(set(gpus)) == 1:
        return gpus[0] if len(gpus) == 1 else f"{len(gpus)} x {gpus[0]} each"
    return "; ".join(gpus)


def host_check(timeout: float = 30) -> Dict[str, Any]:
    exe = smi()
    if not (os.path.sep in exe and os.path.exists(exe)) and not shutil.which(exe):
        return {"gpus": [], "error": "nvidia-smi not found"}
    try:
        p = subprocess.run([exe, *SMI_ARGS.split()], capture_output=True, text=True, timeout=timeout)
    except (OSError, subprocess.SubprocessError) as exc:
        return {"gpus": [], "error": str(exc)[:200]}
    gpus = parse_gpus(p.stdout)
    err = "" if gpus else ((p.stderr or p.stdout).strip().splitlines() or [f"exit code {p.returncode}"])[0][:200]
    return {"gpus": gpus, "error": err}


def sandbox_command(cfg: Dict[str, Any], home: Path) -> List[str]:
    from .codex import policy
    flags = policy(home, False, config.shell_network(cfg, "explorer"), bool(cfg.get("block_slash_tmp", True)),
                   bool(cfg.get("hide_api_key_from_commands", True)),
                   str(cfg.get("sandbox_mode") or "workspace-write"))
    args: List[str] = []
    i = 0
    while i < len(flags):
        if flags[i] == "-c":
            args += flags[i:i + 2]
            i += 2
        else:
            i += 1
    return [config.codex_bin(cfg), *args, "sandbox", "--", "sh", "-c", SCRIPT]


def sandbox_check(cfg: Dict[str, Any], timeout: float = 180) -> Dict[str, Any]:
    from . import codexhome
    exe = config.codex_bin(cfg)
    if not shutil.which(exe) and not os.path.exists(exe):
        return {"ran": False, "gpus": [], "error": f"command not found: {exe}"}
    base = config.runs_dir(cfg) / "_doctor"
    base.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix=f"gpu-{time.strftime('%Y%m%d-%H%M%S')}-", dir=base))
    home = work / "home"
    home.mkdir()
    try:
        codexhome.prepare(work, log=lambda _msg: None)
        env = os.environ.copy()
        env.update(config.codex_env_additions())
        env["CODEX_HOME"] = str(work / "codex_home")
        env["TMPDIR"] = str(home)
        try:
            p = subprocess.run(sandbox_command(cfg, home), cwd=home, env=env, capture_output=True, text=True,
                               timeout=timeout, stdin=subprocess.DEVNULL)
            text = (p.stdout or "") + (p.stderr or "")
        except (OSError, subprocess.SubprocessError) as exc:
            return {"ran": False, "gpus": [], "error": str(exc)[:300]}
        res = parse_output(text)
        if not res["ran"]:
            res["error"] = (text.strip().splitlines() or [f"exit code {p.returncode}"])[-1][:300]
        return res
    except config.ConfigError as exc:
        return {"ran": False, "gpus": [], "error": str(exc)[:300]}
    finally:
        shutil.rmtree(work, ignore_errors=True)


def check_path(cfg: Dict[str, Any]) -> Path:
    return config.runs_dir(cfg) / CHECK_FILE


def read_check(cfg: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    return read_json(check_path(cfg))


def write_check(cfg: Dict[str, Any], how: str, host: Optional[Dict[str, Any]], sandbox: Dict[str, Any]) -> Dict[str, Any]:
    data = {"checked_at": now_iso(), "how": how, "host": host, "sandbox": sandbox, "usable": usable(sandbox),
            "description": describe(sandbox.get("gpus") or []) if usable(sandbox) else ""}
    write_json(check_path(cfg), data)
    return data


def settled(chk: Optional[Dict[str, Any]]) -> bool:
    return bool(chk) and bool((chk.get("sandbox") or {}).get("ran") or not (chk.get("host") or {}).get("gpus"))


def state(cfg: Dict[str, Any]) -> Dict[str, Any]:
    choice = cfg.get("explorer_gpu", "auto")
    chk = read_check(cfg)
    if not settled(chk):
        chk = None
    if choice is False:
        return {"usable": False, "description": "", "source": "config", "checked": chk is not None}
    if choice is True:
        desc = (chk or {}).get("description") or describe(((chk or {}).get("host") or {}).get("gpus") or [])
        return {"usable": True, "description": desc, "source": "config", "checked": chk is not None}
    if not chk:
        return {"usable": False, "description": "", "source": "check", "checked": False}
    return {"usable": bool(chk.get("usable")), "description": chk.get("description") or "", "source": "check",
            "checked": True, "checked_at": chk.get("checked_at"), "how": chk.get("how")}


def unchecked_note(cfg: Dict[str, Any]) -> Optional[str]:
    if cfg.get("explorer_gpu", "auto") == "auto" and not settled(read_check(cfg)):
        return ("Sandbox GPU access has not been checked yet; assuming unavailable (explorers will run on CPU only). "
                "Run ./qloop.sh doctor to check (it runs nvidia-smi inside Codex's sandbox; if this Codex version "
                "cannot do that, run ./qloop.sh doctor --live).")
    return None


def summary(cfg: Dict[str, Any]) -> str:
    st = state(cfg)
    if st["source"] == "config":
        what = "GPU " + ("enabled" if st["usable"] else "disabled") + " via explorer_gpu config"
    elif not st["checked"]:
        what = "unchecked, assuming unavailable"
    else:
        what = ("GPU usable" + (f" ({st['description']})" if st["description"] else "")) if st["usable"] else "GPU unavailable"
    return f" (currently: {what})"


def _paren(desc: str) -> str:
    return f" ({desc})" if desc else ""


def compute_note(cfg: Dict[str, Any]) -> str:
    st = state(cfg)
    first = (f"The agent's commands can use a GPU on that machine{_paren(st['description'])}, so the experiment may use it."
             if st["usable"] else
             "The agent's commands cannot use a GPU on that machine, so the experiment must run on the CPU.")
    if config.shell_network(cfg, "explorer"):
        second = ("If it uses a public model or dataset, name one that anyone can download without an account and "
                  f"that is at most about {config.explorer_max_download_gb(cfg):g} GB.")
    else:
        second = ("The agent's commands cannot reach the network, so the experiment must use synthetic data that the "
                  "statement specifies completely.")
    return first + " " + second


def explorer_gpu_clause(cfg: Dict[str, Any]) -> str:
    st = state(cfg)
    if st["usable"]:
        return "use the GPU where it helps (your commands can use one" + (f": {st['description']})" if st["description"] else ")")
    return "run on the CPU (your commands cannot use a GPU on this machine)"


def explorer_gpu_sentence(cfg: Dict[str, Any]) -> str:
    st = state(cfg)
    return f"Your commands can use a GPU on this machine{_paren(st['description'])}." if st["usable"] else ""


def why_unusable(sandbox: Dict[str, Any]) -> str:
    if sandbox.get("gpus") and sandbox.get("torch_cuda") is False:
        return "nvidia-smi sees the GPU, but PyTorch reports CUDA unavailable"
    first = (sandbox.get("smi_output") or "").strip().splitlines()
    return "nvidia-smi output in sandbox: " + (first[0][:160] if first else "no output")


def doctor_rows(cfg: Dict[str, Any], OK: str, NOTE: str, run_sandbox: bool = True, live: bool = False) -> List[tuple]:
    choice = cfg.get("explorer_gpu", "auto")
    host = host_check()
    rows: List[tuple] = []
    tried = ""
    if not host["gpus"]:
        write_check(cfg, "doctor (no GPU found on host)", host, {"ran": False, "gpus": [], "skipped": "no GPU found on host"})
        rows.append((OK, "GPU", f"No GPU found on host ({host['error']}); explorers will run on CPU"))
    else:
        rows.append((OK, "GPU (host)", describe(host["gpus"])))
        if run_sandbox:
            sandbox = sandbox_check(cfg)
            if sandbox.get("ran"):
                write_check(cfg, "doctor (ran nvidia-smi in Codex sandbox without model calls)", host, sandbox)
            else:
                tried = sandbox.get("error") or ""
        chk = read_check(cfg)
        if not chk or not (chk.get("sandbox") or {}).get("ran"):
            rows.append((OK if live else NOTE, "GPU (sandbox)",
                         "Host has a GPU, but could not check inside Codex's sandbox without a model call"
                         + (f" ({tried[:160]})" if tried else "")
                         + ("; the live check below will test inside a sandbox task" if live else
                            ". Run ./qloop.sh doctor --live to check; until checked, explorers will run on CPU only")))
        elif chk.get("usable"):
            rows.append((OK, "GPU (sandbox)", f"Sandboxed commands can use GPU: {chk.get('description')} "
                                              f"({chk.get('checked_at')}, {chk.get('how')})"))
        else:
            detail = why_unusable(chk.get("sandbox") or {})
            rows.append((NOTE, "GPU (sandbox)", f"Host has a GPU, but sandboxed commands cannot use it ({detail}); "
                                                f"explorers will run on CPU only ({chk.get('checked_at')}, {chk.get('how')})"))
    usable_now = bool((read_check(cfg) or {}).get("usable"))
    if choice is True:
        rows.append((OK if usable_now else NOTE, "GPU config", "explorer_gpu is true: prompts state commands can use a GPU"
                     + ("" if usable_now else ", though checks have not confirmed sandbox GPU access")))
    elif choice is False:
        rows.append((OK, "GPU config", "explorer_gpu is false: prompts state commands cannot use a GPU; explorers will run on CPU only"))
    return rows
