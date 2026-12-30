"""File transactions: snapshot every file a transition touches, roll back on failure."""

from __future__ import annotations

import os
import shutil
import stat
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from ..core.util import atomic_write_bytes, atomic_write_text, write_json


class Transaction:
    def __init__(self) -> None:
        self._snapshots: Dict[Path, Optional[Tuple[bytes, int]]] = {}
        self._created_dirs: List[Path] = []
        self.touched: List[Path] = []

    def _snapshot(self, path: Path) -> None:
        path = Path(path)
        if path in self._snapshots:
            return
        self._snapshots[path] = (path.read_bytes(), stat.S_IMODE(path.stat().st_mode)) if path.is_file() else None
        self.touched.append(path)

    def keep(self, path: Path) -> None:
        self._snapshot(path)

    def mkdir(self, path: Path) -> None:
        path = Path(path)
        missing = []
        current = path
        while not current.exists():
            missing.append(current)
            current = current.parent
        path.mkdir(parents=True, exist_ok=True)
        self._created_dirs.extend(reversed(missing))

    def write_text(self, path: Path, text: str) -> None:
        self._snapshot(path)
        Path(path).parent.mkdir(parents=True, exist_ok=True)
        atomic_write_text(path, text)

    def write_bytes(self, path: Path, data: bytes) -> None:
        self._snapshot(path)
        Path(path).parent.mkdir(parents=True, exist_ok=True)
        atomic_write_bytes(path, data)

    def write_json(self, path: Path, data) -> None:
        self._snapshot(path)
        write_json(path, data)

    def rollback(self) -> None:
        for path, saved in reversed(list(self._snapshots.items())):
            if saved is None:
                try:
                    os.chmod(path, 0o644)
                    os.unlink(path)
                except FileNotFoundError:
                    pass
            else:
                atomic_write_bytes(path, saved[0])
                os.chmod(path, saved[1])
        for directory in reversed(self._created_dirs):
            try:
                if directory.is_dir() and not any(directory.iterdir()):
                    directory.rmdir()
            except OSError:
                pass
        self._snapshots.clear()

    def remove_tree_if_created(self, path: Path) -> None:
        if path in self._created_dirs and path.is_dir():
            shutil.rmtree(path, ignore_errors=True)
