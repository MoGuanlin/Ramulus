"""The rules that end a running task before it finishes."""
from __future__ import annotations

import json
import os
import socket
import struct
import subprocess
import time
from pathlib import Path
from typing import Callable, Dict, List, Optional, Set, Tuple

WALK_LIMIT = 5000
IO_ACTIVE_BYTES = 4096
POLL_SECONDS = 15.0
STOP_FILE = "STOP"


def _proc_table() -> Dict[int, Tuple[int, int]]:
    table: Dict[int, Tuple[int, int]] = {}
    for name in os.listdir("/proc"):
        if not name.isdigit():
            continue
        try:
            with open(f"/proc/{name}/stat", "rb") as fh:
                raw = fh.read()
            rest = raw[raw.rindex(b")") + 2:].split()
            table[int(name)] = (int(rest[1]), sum(int(x) for x in rest[11:15]))
        except (OSError, ValueError, IndexError):
            continue
    return table


def _io_bytes(pid: int) -> int:
    try:
        with open(f"/proc/{pid}/io", "rb") as fh:
            fields = dict(line.split(b":", 1) for line in fh.read().splitlines() if b":" in line)
        return int(fields.get(b"rchar", b"0")) + int(fields.get(b"wchar", b"0"))
    except (OSError, ValueError):
        return 0


def tree_pids(pid: int, table: Optional[Dict[int, Tuple[int, int]]] = None,
              prune: Optional[Callable[[int], bool]] = None) -> List[int]:
    if table is None:
        if not os.path.isdir("/proc"):
            return []
        try:
            table = _proc_table()
        except OSError:
            return []
    children: Dict[int, List[int]] = {}
    for p, (pp, _) in table.items():
        children.setdefault(pp, []).append(p)
    out, stack, seen = [], [pid], set()
    while stack:
        p = stack.pop()
        if p in seen or p not in table:
            continue
        seen.add(p)
        if prune is not None and p != pid and prune(p):
            continue
        out.append(p)
        stack.extend(children.get(p, []))
    return out


def tree_usage(pid: int, include_root: bool = True) -> Optional[Tuple[float, int]]:
    if not os.path.isdir("/proc"):
        return None
    try:
        table = _proc_table()
        ticks = os.sysconf("SC_CLK_TCK")
    except (OSError, ValueError):
        return None
    if pid not in table:
        return None
    cpu, io = 0, 0
    for p in tree_pids(pid, table):
        if p == pid and not include_root:
            continue
        cpu += table[p][1]
        io += _io_bytes(p)
    return cpu / float(ticks), io


def tree_cpu_seconds(pid: int) -> Optional[float]:
    u = tree_usage(pid)
    return None if u is None else u[0]


def socket_inodes(pids: List[int]) -> Set[int]:
    out: Set[int] = set()
    for p in pids:
        try:
            names = os.listdir(f"/proc/{p}/fd")
        except OSError:
            continue
        for fd in names:
            try:
                link = os.readlink(f"/proc/{p}/fd/{fd}")
            except OSError:
                continue
            if link.startswith("socket:["):
                try:
                    out.add(int(link[8:-1]))
                except ValueError:
                    pass
    return out


_NETLINK_SOCK_DIAG = 4
_SOCK_DIAG_BY_FAMILY = 20
_NLMSG_ERROR, _NLMSG_DONE = 2, 3
_NLM_F_REQUEST, _NLM_F_DUMP = 0x1, 0x300
_INET_DIAG_INFO = 2
_TCP_ESTABLISHED = 1
_LAST_DATA_RECV = 52


def tcp_last_receive() -> Optional[Dict[int, int]]:
    out: Dict[int, int] = {}
    try:
        s = socket.socket(socket.AF_NETLINK, socket.SOCK_RAW, _NETLINK_SOCK_DIAG)
    except (OSError, AttributeError):
        return None
    try:
        s.settimeout(2.0)
        s.bind((0, 0))
        for seq, family in enumerate((socket.AF_INET, socket.AF_INET6), start=1):
            req = struct.pack("=BBBBI", family, socket.IPPROTO_TCP, 1 << (_INET_DIAG_INFO - 1), 0,
                              1 << _TCP_ESTABLISHED) + b"\0" * 48
            s.sendto(struct.pack("=IHHII", 16 + len(req), _SOCK_DIAG_BY_FAMILY, _NLM_F_REQUEST | _NLM_F_DUMP,
                                 seq, 0) + req, (0, 0))
            done = False
            while not done:
                data = s.recv(1 << 16)
                if not data:
                    return None
                off = 0
                while off + 16 <= len(data):
                    length, kind = struct.unpack_from("=IH", data, off)
                    if length < 16 or off + length > len(data):
                        done = True
                        break
                    if kind == _NLMSG_DONE:
                        done = True
                        break
                    if kind == _NLMSG_ERROR:
                        return None
                    if kind == _SOCK_DIAG_BY_FAMILY and length >= 16 + 72:
                        msg = data[off + 16:off + length]
                        inode = struct.unpack_from("=I", msg, 68)[0]
                        a = 72
                        while a + 4 <= len(msg):
                            alen, atype = struct.unpack_from("=HH", msg, a)
                            if alen < 4:
                                break
                            if atype == _INET_DIAG_INFO and alen >= 4 + _LAST_DATA_RECV + 4:
                                out[inode] = struct.unpack_from("=I", msg, a + 4 + _LAST_DATA_RECV)[0]
                            a += (alen + 3) & ~3
                    off += (length + 3) & ~3
    except (OSError, struct.error):
        return None
    finally:
        s.close()
    return out


def network_signal_works() -> bool:
    return tcp_last_receive() is not None


def _size(p: Optional[Path]) -> int:
    try:
        return p.stat().st_size if p is not None else -1
    except OSError:
        return -1


def _folder(home: Path) -> Tuple[int, int, int]:
    n = size = newest = 0
    for root, dirs, files in os.walk(home):
        dirs.sort()
        for name in sorted(files) + dirs:
            n += 1
            try:
                st = os.lstat(os.path.join(root, name))
            except OSError:
                continue
            size += st.st_size
            newest = max(newest, st.st_mtime_ns)
            if n >= WALK_LIMIT:
                return n, size, newest
    return n, size, newest


class Activity:
    def __init__(self, pid: int, logs: List[Path], home: Path, sessions: Optional[Path] = None,
                 network: bool = True):
        self.pid, self.logs, self.home, self.sessions = pid, list(logs), Path(home), sessions
        self.network = network
        self.session_file: Optional[Path] = None
        self.last_check = time.monotonic()
        self.usage = tree_usage(pid, include_root=False)
        self.state = self._files()
        self.signs: List[str] = []

    def _find_session(self) -> None:
        if self.session_file is not None or self.sessions is None or not self.logs:
            return
        try:
            with open(self.logs[0], encoding="utf-8", errors="replace") as fh:
                head = fh.read(8192)
        except OSError:
            return
        for line in head.splitlines():
            try:
                ev = json.loads(line)
            except ValueError:
                continue
            if isinstance(ev, dict) and ev.get("type") == "thread.started" and ev.get("thread_id"):
                found = sorted(self.sessions.rglob(f"rollout-*{ev['thread_id']}*.jsonl*")) \
                    if self.sessions.is_dir() else []
                self.session_file = found[0] if found else None
                return

    def _files(self) -> Tuple:
        self._find_session()
        return tuple(_size(p) for p in self.logs) + (_size(self.session_file),) + _folder(self.home)

    def _received(self, interval: float) -> bool:
        if not self.network:
            return False
        last = tcp_last_receive()
        if not last:
            return False
        mine = socket_inodes(tree_pids(self.pid))
        ages = [last[i] for i in mine if i in last]
        return bool(ages) and min(ages) <= interval * 1000 + 1000

    def changed(self) -> bool:
        now = time.monotonic()
        interval, self.last_check = now - self.last_check, now
        signs = []
        state = self._files()
        if state != self.state:
            signs.append("files")
        self.state = state
        usage = tree_usage(self.pid, include_root=False)
        if usage is not None and self.usage is not None:
            if usage[0] - self.usage[0] >= min(1.0, 0.2 * interval):
                signs.append("cpu")
            if usage[1] - self.usage[1] >= IO_ACTIVE_BYTES:
                signs.append("io")
        if usage is not None:
            self.usage = usage
        if not signs and self._received(interval):
            signs.append("network")
        self.signs = signs
        return bool(signs)


ENGINE_INTERNAL = (b"ramulus.gateway", b"ramulus.execution.runner")


def engine_internal(pid: int) -> bool:
    try:
        with open(f"/proc/{pid}/cmdline", "rb") as fh:
            cmd = fh.read()
    except OSError:
        return False
    return any(m in cmd for m in ENGINE_INTERNAL)


def group_usage(roots: List[Tuple[int, bool]],
                prune: Optional[Callable[[int], bool]] = None) -> Optional[Tuple[float, int, List[int]]]:
    if not os.path.isdir("/proc"):
        return None
    try:
        table = _proc_table()
        ticks = os.sysconf("SC_CLK_TCK")
    except (OSError, ValueError):
        return None
    seen: Set[int] = set()
    cpu = io = 0
    for pid, include_root in roots:
        for p in tree_pids(pid, table, prune):
            if p in seen or (p == pid and not include_root):
                continue
            seen.add(p)
            cpu += table[p][1]
            io += _io_bytes(p)
    return cpu / float(ticks), io, sorted(seen)


def _path_state(p: Path) -> Tuple:
    try:
        if p.is_dir():
            return (str(p),) + _folder(p)
        st = p.stat()
        return (str(p), st.st_size, st.st_mtime_ns)
    except OSError:
        return (str(p), -1)


class GroupActivity:
    def __init__(self, roots: Callable[[], List[Tuple[int, bool]]], paths: Callable[[], List[Path]],
                 network: bool = True, prune: Optional[Callable[[int], bool]] = None):
        self.roots_fn, self.paths_fn, self.network, self.prune = roots, paths, network, prune
        self.last_check = time.monotonic()
        self.signs: List[str] = []
        self.usage = self._usage()
        self.state = self._files()

    def _roots(self) -> List[Tuple[int, bool]]:
        try:
            return [(int(p), bool(r)) for p, r in self.roots_fn() if isinstance(p, int) and p > 0]
        except Exception:  # noqa: BLE001
            return []

    def _usage(self):
        return group_usage(self._roots(), self.prune)

    def _files(self) -> Tuple:
        try:
            paths = sorted({str(p) for p in self.paths_fn()})
        except Exception:  # noqa: BLE001
            paths = []
        return tuple(_path_state(Path(p)) for p in paths)

    def _received(self, interval: float, pids: List[int]) -> bool:
        if not self.network or not pids:
            return False
        last = tcp_last_receive()
        if not last:
            return False
        ages = [last[i] for i in socket_inodes(pids) if i in last]
        return bool(ages) and min(ages) <= interval * 1000 + 1000

    def changed(self) -> bool:
        now = time.monotonic()
        interval, self.last_check = now - self.last_check, now
        signs = []
        state = self._files()
        if state != self.state:
            signs.append("files")
        self.state = state
        usage = self._usage()
        if usage is not None and self.usage is not None:
            if usage[2] != self.usage[2]:
                signs.append("processes")
            if usage[0] - self.usage[0] >= min(1.0, 0.2 * interval):
                signs.append("cpu")
            if usage[1] - self.usage[1] >= IO_ACTIVE_BYTES:
                signs.append("io")
        if usage is not None:
            self.usage = usage
        if not signs and usage is not None and self._received(interval, usage[2]):
            signs.append("network")
        self.signs = signs
        return bool(signs)


def watch(proc: subprocess.Popen, hard_s: Optional[float], stuck_s: Optional[float],
          activity: Optional[Activity] = None, poll: Optional[float] = None,
          on_poll: Optional[Callable[[float, float], None]] = None,
          requested: Optional[Callable[[], bool]] = None) -> Tuple[Optional[int], Optional[str]]:
    start = time.monotonic()
    if activity is None and on_poll is None and requested is None:
        try:
            return proc.wait(timeout=hard_s), None
        except subprocess.TimeoutExpired:
            return None, "hard_limit"
    poll = poll or (min(POLL_SECONDS, max(0.5, stuck_s / 10.0)) if stuck_s is not None else POLL_SECONDS)
    last = start
    while True:
        now = time.monotonic()
        wait_for = poll if hard_s is None else max(0.0, min(poll, start + hard_s - now))
        try:
            return proc.wait(timeout=wait_for), None
        except subprocess.TimeoutExpired:
            pass
        now = time.monotonic()
        if hard_s is not None and now - start >= hard_s:
            return None, "hard_limit"
        if requested is not None and requested():
            return None, "by_hand"
        if activity is not None and activity.changed():
            last = now
        if on_poll is not None:
            on_poll(now - start, now - last)
        if stuck_s is not None and now - last >= stuck_s:
            return None, "stuck"
