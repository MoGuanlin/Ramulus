"""Small helpers: atomic JSON/text writes, hashes, timestamps, and text utilities."""
from __future__ import annotations

import hashlib
import json
import os
import re
import threading
import time
from pathlib import Path
from typing import Any, Iterable, List, Optional

_write_lock = threading.Lock()


def now_iso() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def read_json(path: Path | str, default: Any = None) -> Any:
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return default


def write_json(path: Path | str, obj: Any) -> None:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.{os.getpid()}.{threading.get_ident()}.tmp")
    tmp.write_text(json.dumps(obj, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def write_text(path: Path | str, text: str) -> None:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.{os.getpid()}.{threading.get_ident()}.tmp")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path)


def append_jsonl(path: Path | str, obj: Any) -> None:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with _write_lock, open(path, "a", encoding="utf-8") as fh:
        fh.write(json.dumps(obj, ensure_ascii=False) + "\n")


def read_jsonl(path: Path | str) -> List[Any]:
    out = []
    try:
        with open(path, encoding="utf-8") as fh:
            for line in fh:
                line = line.strip()
                if line:
                    try:
                        out.append(json.loads(line))
                    except ValueError:
                        continue
    except OSError:
        pass
    return out


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: Path | str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def norm_text(text: str) -> str:
    return re.sub(r"\s+", " ", (text or "").strip().lower())


def bullet_list(items: Iterable[str], empty: str = "- None.") -> str:
    lines = [f"- {str(x).strip()}" for x in items if str(x).strip()]
    return "\n".join(lines) if lines else empty


_BACKSLASH = re.compile(r'\\(?:[\\"/bfnrt]|u[0-9a-fA-F]{4})|\\')


def repair_backslashes(text: str) -> str:
    if "\\" not in text:
        return text
    return _BACKSLASH.sub(lambda m: m.group(0) if len(m.group(0)) > 1 else "\\\\", text)


def last_json(text: str) -> Optional[Any]:
    text = repair_backslashes(text or "")
    blocks = re.findall(r"```(?:json)?\s*(\{.*?\})\s*```", text, re.S)
    for b in reversed(blocks):
        try:
            return json.loads(b)
        except ValueError:
            continue
    dec = json.JSONDecoder()
    best, i = None, 0
    while True:
        i = text.find("{", i)
        if i < 0:
            return best
        try:
            obj, end = dec.raw_decode(text[i:])
        except ValueError:
            i += 1
            continue
        best, i = obj, i + end


def last_tag(text: str, tag: str, choices: Iterable[str]) -> Optional[str]:
    pat = re.compile(r"^[\s>*_`#-]*" + tag + r"[\s*_`]*:[\s*_`]*(" + "|".join(choices) + r")\b", re.I | re.M)
    hits = pat.findall(text or "")
    return hits[-1].upper() if hits else None


def fmt_score(x: Optional[float]) -> str:
    return "–" if x is None else f"{x:.1f}"
