"""The campaign lock: every engine transition holds it."""

from __future__ import annotations

import fcntl
import os
import threading
from contextlib import contextmanager
from pathlib import Path
from typing import Dict, Iterator

_local = threading.local()


def _depths() -> Dict[str, int]:
    if not hasattr(_local, "depths"):
        _local.depths = {}
        _local.handles = {}
    return _local.depths


@contextmanager
def campaign_lock(lock_path: Path) -> Iterator[None]:
    key = str(Path(lock_path).resolve())
    depths = _depths()
    if depths.get(key, 0) > 0:
        depths[key] += 1
        try:
            yield
        finally:
            depths[key] -= 1
        return
    Path(lock_path).parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(key, os.O_RDWR | os.O_CREAT, 0o644)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        depths[key] = 1
        try:
            yield
        finally:
            depths[key] = 0
            fcntl.flock(fd, fcntl.LOCK_UN)
    finally:
        os.close(fd)
