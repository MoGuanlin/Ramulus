"""Run the workspace's own structural validator, ``exploration_tree/verify_tree.py``."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType
from typing import Dict, List, Tuple

from .workspace import Workspace

_CACHE: Dict[Tuple[str, float, int], ModuleType] = {}


def load_validator(ws: Workspace) -> ModuleType:
    path = ws.verify_tree
    stat = path.stat()
    key = (str(path), stat.st_mtime, stat.st_size)
    module = _CACHE.get(key)
    if module is None:
        name = f"_ramulus_verify_tree_{abs(hash(key))}"
        spec = importlib.util.spec_from_file_location(name, path)
        if spec is None or spec.loader is None:
            raise ImportError(f"cannot load validator {path}")
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
        _CACHE[key] = module
    return module


def run_validator(ws: Workspace, initializing: bool = False, *, open_allowance: int = 0) -> List[str]:
    module = load_validator(ws)
    cap = getattr(module, "MAX_OPEN_NODES", None)
    if open_allowance and cap is not None:
        module.MAX_OPEN_NODES = cap + open_allowance
    try:
        _, _, errors = module.validate(ws.root, initializing)
    finally:
        if open_allowance and cap is not None:
            module.MAX_OPEN_NODES = cap
    return list(errors)


def render_tree(ws: Workspace) -> str:
    module = load_validator(ws)
    nodes, children, _ = module.validate(ws.root, True)
    return module.render_tree(nodes, children)


def run_validator_subprocess(ws: Workspace, initializing: bool = False) -> Tuple[int, str]:
    import subprocess

    command = [sys.executable, "-B", str(ws.verify_tree)]
    if initializing:
        command.append("--initializing")
    proc = subprocess.run(command, cwd=str(ws.root), capture_output=True, text=True)
    return proc.returncode, (proc.stdout + proc.stderr).strip()


def validator_path(ws: Workspace) -> Path:
    return ws.verify_tree
