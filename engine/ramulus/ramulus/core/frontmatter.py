"""Node-card front matter in the exact dialect ``verify_tree.py`` reads."""

from __future__ import annotations

import json
import re
from typing import Any, Dict, Iterable, List, Tuple

_SAFE_BARE = re.compile(r"^[A-Za-z0-9_./@+-][A-Za-z0-9_./@+:-]*$")
_RESERVED = {"null", "[]", "true", "false"}


class FrontMatterError(ValueError):
    pass


def _scalar_out(value: Any) -> str:
    if value is None:
        return "null"
    if value is True:
        return "true"
    if value is False:
        return "false"
    if isinstance(value, (int, float)):
        return json.dumps(str(value))
    if isinstance(value, str):
        if value and value not in _RESERVED and _SAFE_BARE.match(value):
            return value
        return json.dumps(value, ensure_ascii=False)
    raise FrontMatterError(f"unsupported scalar {value!r}")


def dump(meta: Dict[str, Any], order: Iterable[str]) -> str:
    keys: List[str] = list(order) + [k for k in meta if k not in set(order)]
    out: List[str] = []
    for key in keys:
        if key not in meta:
            continue
        if not re.fullmatch(r"[a-z_]+", key):
            raise FrontMatterError(f"invalid key {key!r}")
        value = meta[key]
        if isinstance(value, list):
            if not value:
                out.append(f"{key}: []")
                continue
            out.append(f"{key}:")
            for item in value:
                if isinstance(item, dict):
                    first = True
                    for sub_key, sub_value in item.items():
                        if not re.fullmatch(r"[a-z_]+", sub_key):
                            raise FrontMatterError(f"invalid key {sub_key!r}")
                        prefix = "  - " if first else "    "
                        rendered = json.dumps(sub_value, ensure_ascii=False) if isinstance(sub_value, str) else _scalar_out(sub_value)
                        out.append(f"{prefix}{sub_key}: {rendered}")
                        first = False
                else:
                    rendered = json.dumps(item, ensure_ascii=False) if isinstance(item, str) else _scalar_out(item)
                    out.append(f"  - {rendered}")
        else:
            out.append(f"{key}: {_scalar_out(value)}")
    return "\n".join(out)


def _scalar_in(value: str) -> Any:
    if value in _RESERVED or value.startswith('"'):
        return json.loads(value)
    if value.startswith("'") and value.endswith("'"):
        return value[1:-1].replace("''", "'")
    return value


def load(raw: str) -> Dict[str, Any]:
    if raw.lstrip().startswith("{"):
        return json.loads(raw)
    result: Dict[str, Any] = {}
    current = None
    item = None
    for line in raw.splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        match = re.fullmatch(r"([a-z_]+):(?: (.*))?", line)
        if match:
            key, value = match.groups()
            if key in result:
                raise FrontMatterError(f"duplicate metadata key: {key}")
            result[key] = [] if value is None else _scalar_in(value)
            current, item = result[key], None
            continue
        if line.startswith("  - ") and isinstance(current, list):
            value = line[4:]
            sub = re.fullmatch(r"([a-z_]+): (.*)", value)
            item = {sub[1]: _scalar_in(sub[2])} if sub else _scalar_in(value)
            current.append(item)
            continue
        sub = re.fullmatch(r"    ([a-z_]+): (.*)", line)
        if sub and isinstance(item, dict):
            item[sub[1]] = _scalar_in(sub[2])
            continue
        raise FrontMatterError(f"unsupported metadata line: {line}")
    return result


def split(text: str) -> Tuple[str, str]:
    match = re.match(r"\A---\n(.*?)\n---\n(.*)\Z", text, re.S)
    if not match:
        raise FrontMatterError("missing front matter")
    return match[1], match[2]


def compose(meta: Dict[str, Any], order: Iterable[str], body: str) -> str:
    return f"---\n{dump(meta, order)}\n---\n{body}"
