"""Run a command in its own process group, so that the whole group can be stopped."""
from __future__ import annotations

import ctypes
import fcntl
import os
import signal
import subprocess
import sys
import time
from typing import Optional

PR_SET_PDEATHSIG = 1
LOCK_WAIT = 10.0


def _take_lock(path: Optional[str], wait: float = LOCK_WAIT) -> Optional[int]:
    if not path:
        return None
    try:
        fd = os.open(path, os.O_RDWR | os.O_CREAT, 0o644)
    except OSError:
        return None
    t0 = time.time()
    while True:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return fd
        except BlockingIOError:
            if time.time() - t0 > wait:
                break
            time.sleep(0.05)
        except OSError:
            break
    os.close(fd)
    return None


def _release(fd: Optional[int]) -> None:
    if fd is not None:
        try:
            fcntl.flock(fd, fcntl.LOCK_UN)
        finally:
            os.close(fd)


def _parent_death_signal() -> None:
    try:
        libc = ctypes.CDLL("libc.so.6", use_errno=True)
        libc.prctl(PR_SET_PDEATHSIG, signal.SIGTERM)
    except (OSError, AttributeError):
        pass


def main(argv=None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    lock = None
    if len(argv) >= 2 and argv[0] == "--lock":
        lock, argv = argv[1], argv[2:]
    if argv and argv[0] == "--":
        argv = argv[1:]
    if not argv:
        print("usage: python -m qloop.procwrap [--lock PATH] -- CMD ...", file=sys.stderr)
        return 2
    parent = os.getppid()
    _parent_death_signal()
    if os.getppid() != parent:
        return 3
    try:
        child = subprocess.Popen(argv, start_new_session=True)
    except OSError as exc:
        print(f"qloop.procwrap: cannot start {argv[0]}: {exc}", file=sys.stderr)
        return 127
    requested = {"signum": 0}

    def stop(signum, frame):
        requested["signum"] = requested["signum"] or signum

    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(s, stop)
    deadline = None
    held = None
    try:
        while True:
            try:
                code = child.wait(timeout=0.2)
                break
            except subprocess.TimeoutExpired:
                pass
            if requested["signum"] and deadline is None:
                held = _take_lock(lock)
                _killpg(child.pid, signal.SIGTERM)
                deadline = time.time() + 15
            elif deadline is not None and time.time() > deadline:
                _killpg(child.pid, signal.SIGKILL)
        _killpg(child.pid, signal.SIGKILL if requested["signum"] else signal.SIGTERM)
    finally:
        _release(held)
    return 128 + requested["signum"] if requested["signum"] else code


def _killpg(pgid: int, sig: int) -> None:
    try:
        os.killpg(pgid, sig)
    except (ProcessLookupError, PermissionError):
        pass


if __name__ == "__main__":
    sys.exit(main())
