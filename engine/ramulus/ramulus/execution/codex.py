"""Codex command lines for children and the root."""

from __future__ import annotations

import json
import os
import shutil
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional

from ..core.jobs import Job

DISABLED_FEATURES = ("multi_agent", "multi_agent_v2")
NETWORK_ENV_VARS = ("HTTPS_PROXY", "HTTP_PROXY", "NO_PROXY", "https_proxy", "http_proxy", "no_proxy",
                    "SSL_CERT_FILE", "SSL_CERT_DIR")
PROJECT_DOC_MAX_BYTES = 262144
PACKAGE_ROOT = Path(__file__).resolve().parents[2]


def toml_string(value: str) -> str:
    return json.dumps(value, ensure_ascii=True)


def toml_array(values: List[str]) -> str:
    return "[" + ",".join(json.dumps(v) for v in values) + "]"


def toml_inline_table(values: Dict[str, str]) -> str:
    return "{" + ",".join(f"{k}={json.dumps(v)}" for k, v in values.items()) + "}"


def resolve_bin(config: Dict[str, Any]) -> str:
    configured = os.environ.get("RAMULUS_CODEX_BIN") or config["codex"].get("bin") or "codex"
    if os.path.dirname(configured):
        return str(Path(configured).expanduser().resolve())
    found = shutil.which(configured)
    return found or configured


def mcp_args(role: str, workspace: Path, *, job: Optional[Job] = None,
             tool_timeout: int = 86400) -> List[str]:
    env = {"RAMULUS_ROLE": role, "RAMULUS_WORKSPACE": str(workspace),
           "PYTHONPATH": str(PACKAGE_ROOT), "PYTHONDONTWRITEBYTECODE": "1"}
    if job is not None:
        env.update({"RAMULUS_JOB": job.job_id, "RAMULUS_JOB_TOKEN": job.token})
    prefix = "mcp_servers.ramulus"
    return [
        "-c", f"{prefix}.command={toml_string(sys.executable)}",
        "-c", f"{prefix}.args={toml_array(['-m', 'ramulus.gateway'])}",
        "-c", f"{prefix}.env={toml_inline_table(env)}",
        "-c", f"{prefix}.env_vars={toml_array(list(NETWORK_ENV_VARS))}",
        "-c", f'{prefix}.default_tools_approval_mode="approve"',
        "-c", f"{prefix}.tool_timeout_sec={int(tool_timeout)}",
        "-c", f"{prefix}.startup_timeout_sec=120",
    ]


def model_args(model: Optional[str], effort: Optional[str]) -> List[str]:
    args: List[str] = []
    if model:
        args += ["-m", model]
    if effort:
        args += ["-c", f"model_reasoning_effort={toml_string(effort)}"]
    return args


def policy_args(sandbox: str, writable: List[str], network: bool, web_search: Optional[str],
                extra: List[str]) -> List[str]:
    args = ["-c", 'approval_policy="never"', "-c", f"sandbox_mode={toml_string(sandbox)}"]
    if sandbox == "workspace-write":
        args += ["-c", f"sandbox_workspace_write.writable_roots={toml_array(writable)}",
                 "-c", f"sandbox_workspace_write.network_access={'true' if network else 'false'}"]
    if web_search:
        args += ["-c", f"web_search={toml_string(web_search)}"]
    args += ["-c", "project_root_markers=[]", "-c", f"project_doc_max_bytes={PROJECT_DOC_MAX_BYTES}"]
    for feature in DISABLED_FEATURES:
        args += ["--disable", feature]
    for item in extra:
        args += ["-c", item]
    return args


def child_command(config: Dict[str, Any], workspace: Path, job: Job, home: Path, prompt: str,
                  last_message: Path, *, resume_session: Optional[str] = None) -> List[str]:
    codex_cfg = config["codex"]
    writable = [str((workspace / rel).resolve()) for rel in job.writable]
    common = [
        "--skip-git-repo-check", "--json", "-o", str(last_message),
        *policy_args(codex_cfg["child_sandbox"], writable, bool(codex_cfg.get("child_network_access")),
                     codex_cfg.get("web_search"), list(codex_cfg.get("extra_config") or [])),
        *mcp_args(job.role, workspace, job=job),
        *model_args(job.model, job.effort),
    ]
    binary = resolve_bin(config)
    if resume_session:
        return [binary, "exec", "resume", *common, resume_session, prompt]
    return [binary, "exec", "-C", str(home), *common, prompt]


def root_command(config: Dict[str, Any], workspace: Path, *, prompt: Optional[str],
                 headless: bool, last_message: Optional[Path] = None,
                 developer_instructions: Optional[str] = None) -> List[str]:
    codex_cfg = config["codex"]
    binary = resolve_bin(config)
    common = [
        *policy_args(codex_cfg["root_sandbox"], [], False, codex_cfg.get("web_search"),
                     list(codex_cfg.get("extra_config") or [])),
        *mcp_args("root", workspace),
        *model_args(codex_cfg["models"].get("root"), codex_cfg["efforts"].get("root")),
    ]
    if developer_instructions:
        common += ["-c", f"developer_instructions={toml_string(developer_instructions)}"]
    if headless:
        cmd = [binary, "exec", "-C", str(workspace), "--skip-git-repo-check", "--json", *common]
        if last_message:
            cmd += ["-o", str(last_message)]
        return cmd + ([prompt] if prompt else [])
    return [binary, "-C", str(workspace), *common] + ([prompt] if prompt else [])


def root_resume_command(config: Dict[str, Any], workspace: Path, session: str, prompt: str,
                        last_message: Optional[Path] = None,
                        developer_instructions: Optional[str] = None) -> List[str]:
    codex_cfg = config["codex"]
    cmd = [resolve_bin(config), "exec", "resume", "--skip-git-repo-check", "--json",
           *policy_args(codex_cfg["root_sandbox"], [], False, codex_cfg.get("web_search"),
                        list(codex_cfg.get("extra_config") or [])),
           *mcp_args("root", workspace),
           *model_args(codex_cfg["models"].get("root"), codex_cfg["efforts"].get("root"))]
    if developer_instructions:
        cmd += ["-c", f"developer_instructions={toml_string(developer_instructions)}"]
    if last_message:
        cmd += ["-o", str(last_message)]
    return cmd + [session, prompt]


def subprocess_env(config: Dict[str, Any]) -> Dict[str, str]:
    env = os.environ.copy()
    binary = resolve_bin(config)
    if os.path.dirname(binary):
        directory = os.path.dirname(binary)
        if directory not in env.get("PATH", "").split(os.pathsep):
            env["PATH"] = directory + os.pathsep + env.get("PATH", "")
    env.pop("RAMULUS_JOB_TOKEN", None)
    return env
