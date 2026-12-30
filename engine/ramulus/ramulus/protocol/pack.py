"""Problem packs: everything that is specific to one research problem."""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional

from . import derive

_REQUIRED_KEYS = ("title", "closure_statements", "baseline")
_IDENT = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:+-]{0,119}")


class PackError(ValueError):
    pass


@dataclass(frozen=True)
class BoundSpec:
    name: str
    kind: str
    better: str
    comparison: str
    description: str
    initial: str
    initial_statement: str
    initial_evidence: str

    def improves(self, new: str, old: str) -> Optional[bool]:
        if self.comparison != "fraction":
            return None
        try:
            a, b = Fraction(new), Fraction(old)
        except (ValueError, ZeroDivisionError) as exc:
            raise PackError(f"bound {self.name}: values must be fractions ({exc})") from exc
        return a > b if self.better == "higher" else a < b


@dataclass(frozen=True)
class Pack:
    root: Path
    data: Dict[str, Any] = field(repr=False)

    @property
    def pack_id(self) -> str:
        return self.data["pack_id"]

    @property
    def title(self) -> str:
        return self.data["title"]

    @property
    def closure_claim_key(self) -> str:
        return self.data["closure_claim_key"]

    @property
    def directions(self) -> List[str]:
        return [item["label"] for item in self.data["research_directions"]]

    @property
    def root_direction(self) -> str:
        return self.data["root_direction"]

    @property
    def closure_statements(self) -> List[Dict[str, str]]:
        return list(self.data["closure_statements"])

    @property
    def bounds(self) -> List[BoundSpec]:
        return [BoundSpec(**{k: b[k] for k in BoundSpec.__dataclass_fields__}) for b in self.data["bounds"]]

    def bound(self, name: str) -> BoundSpec:
        for spec in self.bounds:
            if spec.name == name:
                return spec
        raise PackError(f"unknown bound {name!r}; pack defines {[b.name for b in self.bounds]}")

    @property
    def baseline(self) -> List[Dict[str, str]]:
        return list(self.data["baseline"])

    @property
    def references_index(self) -> str:
        return self.data["references_index"]

    @property
    def context_dir(self) -> str:
        return self.data["context_dir"]

    @property
    def known_implications(self) -> List[str]:
        return list(self.data.get("known_implications", []))

    def slot(self, name: str) -> str:
        slots = self.slots()
        if name not in slots:
            raise PackError(f"pack {self.pack_id} has no slot {name!r}")
        return slots[name]

    def slot_files(self) -> Dict[str, str]:
        return {
            path.stem: path.read_text(encoding="utf-8")
            for path in sorted((self.root / "slots").glob("*.md"))
        }

    def slot_sources(self) -> Dict[str, str]:
        files = self.slot_files()
        sources = {name: "default" for name in derive.default_slots()}
        sources.update({name: "derived" for name in derive.derived_slots(self.data, set(files))})
        sources.update({name: "pack" for name in files})
        return sources

    def slots(self) -> Dict[str, str]:
        files = self.slot_files()
        values = derive.default_slots()
        values.update(derive.derived_slots(self.data, set(files)))
        values.update(files)
        return values

    def materialize(self, dest: Path | str) -> "Pack":
        dest = Path(dest)
        (dest / "slots").mkdir(parents=True, exist_ok=False)
        data = {k: v for k, v in self.data.items() if k != "golden_campaign_slots"}
        (dest / "pack.json").write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        for name, text in self.slots().items():
            (dest / "slots" / f"{name}.md").write_text(text, encoding="utf-8")
        return load_pack(dest)

    def golden_campaign_slots(self) -> Dict[str, str]:
        name = self.data.get("golden_campaign_slots")
        if not name:
            raise PackError(f"pack {self.pack_id} has no golden campaign slots")
        return json.loads((self.root / name).read_text(encoding="utf-8"))


def normalize(data: Dict[str, Any]) -> Dict[str, Any]:
    if not isinstance(data, dict):
        raise PackError("pack.json must be a JSON object")
    missing = [key for key in _REQUIRED_KEYS if key not in data]
    if missing:
        raise PackError(f"pack.json lacks {missing}")
    data = json.loads(json.dumps(data))
    if not isinstance(data["title"], str) or not data["title"].strip():
        raise PackError("title must be a non-empty string")
    statements = data["closure_statements"]
    if not isinstance(statements, list) or not statements:
        raise PackError("closure_statements must not be empty")
    for item in statements:
        if not isinstance(item, dict) or not _IDENT.fullmatch(str(item.get("id", ""))) \
                or not str(item.get("summary", "")).strip():
            raise PackError("each closure statement needs an identifier id and a summary")
    if len({item["id"] for item in statements}) != len(statements):
        raise PackError("closure statement ids must be unique")
    if not isinstance(data["baseline"], list) or not data["baseline"]:
        raise PackError("baseline must list at least one paper")
    for item in data["baseline"]:
        if not isinstance(item, dict) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,199}", str(item.get("key", ""))) \
                or not str(item.get("summary", "")).strip():
            raise PackError("each baseline paper needs a key (letters, digits, _ . -) and a summary")
        item.setdefault("dir", f"references/baseline/{item['key']}")
    if len({item["key"] for item in data["baseline"]}) != len(data["baseline"]):
        raise PackError("baseline keys must be unique")
    data.setdefault("pack_id", derive.slug(data["title"]))
    data.setdefault("closure_claim_key", "problem_resolution")
    data.setdefault("research_directions", [dict(x) for x in derive.DEFAULT_DIRECTIONS])
    labels = [item.get("label") for item in data["research_directions"]]
    if not labels or len(set(labels)) != len(labels) \
            or not all(isinstance(x, str) and re.fullmatch(r"[A-Z][A-Z0-9_]*", x) for x in labels):
        raise PackError("research_directions must have unique upper-case labels")
    data.setdefault("root_direction", "SHARED" if "SHARED" in labels else labels[-1])
    if data["root_direction"] not in labels:
        raise PackError("root_direction must be one of the research directions")
    data.setdefault("bounds", [])
    for b in data["bounds"]:
        absent = [k for k in ("name", "better", "initial", "initial_statement", "initial_evidence") if k not in b]
        if absent:
            raise PackError(f"bound {b.get('name')}: lacks {absent}")
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,19}", str(b["name"])):
            raise PackError(f"bound {b['name']}: the name must be a short identifier")
        b.setdefault("kind", "upper" if b["better"] == "lower" else "lower")
        b.setdefault("comparison", "fraction")
        b.setdefault("description", "")
        if b["better"] not in {"higher", "lower"} or b["comparison"] not in {"fraction", "none"}:
            raise PackError(f"bound {b['name']}: better must be higher|lower, comparison fraction|none")
    names = [b["name"] for b in data["bounds"]]
    if len(set(names)) != len(names):
        raise PackError("bound names must be unique")
    data.setdefault("references_index", "references/README.md")
    data.setdefault("context_dir", "references/context")
    data.setdefault("known_implications", [])
    return data


def load_pack(path: Path | str) -> Pack:
    root = Path(path).resolve()
    manifest = root / "pack.json"
    if not manifest.is_file():
        raise PackError(f"not a problem pack (no pack.json): {root}")
    try:
        raw = json.loads(manifest.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise PackError(f"pack.json is not valid JSON: {exc}") from exc
    pack = Pack(root=root, data=normalize(raw))
    problems = consistency_problems(pack)
    if problems:
        raise PackError(f"pack {pack.pack_id} is inconsistent: " + "; ".join(problems))
    return pack


def consistency_problems(pack: Pack) -> List[str]:
    import ast

    from .render import ENGINE_SLOTS, PROTOCOL_FILES, template_slots

    problems: List[str] = []
    slots = pack.slots()
    needed = set()
    for template in PROTOCOL_FILES.values():
        needed |= {s for s in template_slots(template)
                   if not s.startswith("sys_") and s not in ENGINE_SLOTS}
    missing = sorted(needed - set(slots))
    if missing:
        hint = " (pack.json needs an objective)" if "objective_and_closure" in missing else ""
        problems.append(f"missing slots {missing}{hint}")
    for name, text in slots.items():
        if "{{slot:" in text:
            problems.append(f"slot {name} contains a template placeholder")
    if not _IDENT.fullmatch(pack.closure_claim_key):
        problems.append("closure_claim_key must be a short identifier")
    if "closure_claim_key" in slots and slots["closure_claim_key"].strip() != pack.closure_claim_key:
        problems.append("slots/closure_claim_key.md must equal pack.json closure_claim_key")
    if "root_direction" in slots and slots["root_direction"].strip() != pack.root_direction:
        problems.append("slots/root_direction.md must equal pack.json root_direction")
    labels = set(pack.directions)
    if "validator_direction_set" in slots:
        try:
            value = ast.literal_eval(slots["validator_direction_set"].strip())
        except (ValueError, SyntaxError):
            value = None
        if value != labels:
            problems.append("slots/validator_direction_set.md must be a Python set literal of the direction labels")
    if "direction_enum_bar" in slots and set(slots["direction_enum_bar"].strip().split(" | ")) != labels:
        problems.append("slots/direction_enum_bar.md must list the direction labels separated by ' | '")
    for item in pack.baseline:
        if not str(item.get("dir", "")).startswith("references/"):
            problems.append(f"baseline dir {item.get('dir')} must lie under references/")
    for spec in pack.bounds:
        if spec.initial_evidence.startswith("baseline:"):
            if spec.initial_evidence.split(":", 1)[1] not in {b.get("key") for b in pack.baseline}:
                problems.append(f"bound {spec.name}: unknown baseline key in initial_evidence")
    return problems
