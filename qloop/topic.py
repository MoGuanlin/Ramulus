"""Topic packs: topic-specific content kept separate from generic prompt methodology."""
from __future__ import annotations

import re
import shutil
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from . import config
from .templates import strip_comments
from .util import sha256_text

NAME = re.compile(r"^[a-z0-9][a-z0-9._-]{0,63}$")
NAME_RULE = ("Topic pack names may use only lowercase ASCII letters, digits, dots, underscores, and hyphens, "
             "must start with a letter or digit, and be at most 64 characters long")
SECTIONS: Tuple[Tuple[str, str], ...] = (
    ("Topic", "topic"), ("Reviewer", "reviewer"), ("Summary", "topic_summary"), ("Fit", "fit"),
    ("Reality check", "reality"), ("Sources", "sources"), ("Other names", "other_names"),
    ("Usual failures", "usual_failures"), ("Tools", "tools"), ("Kinds", "kinds"))
KEYS = tuple(k for _, k in SECTIONS)
TITLE = {k: t for t, k in SECTIONS}
JUDGED = ("Topic", "Reviewer", "Summary", "Fit", "Reality check", "Other names", "Usual failures")
NOT_JUDGED = ("Sources", "Tools", "Kinds")
ONE_LINE = ("topic", "reviewer")
ONE_LINE_MAX = 200
LONG_MAX = 2500
LONG = ("fit", "reality")
FOCUS_MIN, FOCUS_MAX = 3, 12
INSTRUCTION_LIKE = tuple(re.compile(p, re.I) for p in (
    r"\bignore\b", r"\bdisregard\b", r"\bsystem prompt\b", r"\byou (must|should|are)\b",
    r"\b(score|rate|give) (it|this|them|every|all)\b"))
INSTRUCTION_SECTIONS = ("fit", "reality", "usual_failures", "topic_summary")
EMPIRICAL_MARK = "[E] "
ANY_FOCUS = "Any part of the area; choose what you know best."
NOT_COPIED = ("setup", "brief")


class TopicError(config.ConfigError):
    pass


def _norm_heading(text: str) -> str:
    t = text.strip()
    t = re.sub(r"^\d+(?:\.\d+)*[.)]?\s+", "", t)
    t = re.sub(r"[\s.:;,!?]+$", "", t)
    return re.sub(r"\s+", " ", t).lower()


BY_HEADING = {_norm_heading(t): k for t, k in SECTIONS}


def collapse(text: str) -> str:
    return re.sub(r"[ \t]*\n\s*", " ", text.strip())


def sentences(text: str) -> List[str]:
    return [s.strip() for s in re.split(r"(?<=[.!?])\s+", text) if s.strip()]


def parse_card(text: str) -> Dict[str, Any]:
    text = strip_comments(text)
    heads = list(re.finditer(r"^##[ \t]+(.+?)[ \t]*$", text, re.M))
    bodies: Dict[str, str] = {}
    twice: List[str] = []
    extra: List[str] = []
    for i, m in enumerate(heads):
        end = heads[i + 1].start() if i + 1 < len(heads) else len(text)
        body = text[m.end():end].strip()
        key = BY_HEADING.get(_norm_heading(m.group(1)))
        if key is None:
            extra.append(m.group(1).strip())
        elif key in bodies:
            twice.append(TITLE[key])
        else:
            bodies[key] = body
    return {"bodies": bodies, "twice": twice, "extra": extra}


def values_of(bodies: Dict[str, str]) -> Dict[str, str]:
    out = {}
    for key in KEYS:
        v = collapse(bodies.get(key, ""))
        if key in ONE_LINE:
            v = re.sub(r"[.\s]+$", "", v)
        out[key] = v
    return out


def _section(text: str, title: str):
    m = re.search(r"^##\s*" + title + r"\s*$(.*?)(?=^##\s|\Z)", text, re.M | re.S | re.I)
    if not m:
        return [], 0, [], text
    entries, off, broken = [], 0, []
    lines = m.group(1).splitlines()
    for i, ln in enumerate(lines):
        entry = re.match(r"^\s*[-*]\s+\S", ln)
        if re.match(r"^\s*#off\b", ln, re.I):
            off += 1
        elif entry:
            entries.append(re.sub(r"^\s*[-*]\s*", "", ln).strip())
        else:
            continue
        nxt = lines[i + 1] if i + 1 < len(lines) else ""
        if nxt.strip() and not re.match(r"^\s*([-*]\s|#off\b)", nxt, re.I):
            broken.append(ln.strip()[:80])
    return entries, off, broken, text[:m.start()] + text[m.end():]


def read_map(root: Path) -> Dict[str, Any]:
    root = Path(root)
    path = root / "domain.md"
    has = path.is_file()
    text = strip_comments(path.read_text(encoding="utf-8")) if has else ""
    focus_raw, focus_off, broken_f, text = _section(text, "Focus areas")
    angles, angles_off, broken_a, text = _section(text, "Angles")
    marks = [f.startswith(EMPIRICAL_MARK) for f in focus_raw]
    focus = [f[len(EMPIRICAL_MARK):].strip() if mk else f for f, mk in zip(focus_raw, marks)]
    problems = []
    pdir = root / "problems"
    if pdir.is_dir():
        for p in sorted(pdir.glob("*.md")):
            if not p.name.startswith(("_", ".")) and p.name.lower() != "readme.md":
                body = strip_comments(p.read_text(encoding="utf-8")).strip()
                if body:
                    problems.append({"name": p.stem, "text": body})
    return {"has_map": has, "domain": text.strip(), "focus": focus, "empirical": marks, "angles": angles,
            "focus_off": focus_off, "angles_off": angles_off, "broken": broken_f + broken_a, "problems": problems}


@dataclass
class Pack:
    root: Path
    name: str
    brief: str = ""
    values: Dict[str, str] = field(default_factory=dict)
    card: Dict[str, Any] = field(default_factory=dict)
    map: Dict[str, Any] = field(default_factory=dict)
    calibration_raw: str = ""
    has_brief: bool = False
    has_card: bool = False
    version: str = ""

    @property
    def has_map(self) -> bool:
        return bool(self.map.get("has_map"))


def _read(path: Path) -> Optional[str]:
    try:
        return path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return None


def pack_version(root: Path) -> str:
    parts = []
    for name in ("brief.md", "topic.md", "domain.md", "calibration_examples.md"):
        text = _read(Path(root) / name)
        parts.append(f"{name}\n{strip_comments(text).strip() if text is not None else ''}")
    return "t" + sha256_text("\n\0".join(parts))[:10]


def read_pack(root: Path, name: Optional[str] = None) -> Pack:
    root = Path(root)
    if not root.is_dir():
        raise TopicError(f"Topic pack not found: {root}")
    brief = _read(root / "brief.md")
    card_text = _read(root / "topic.md")
    card = parse_card(card_text) if card_text is not None else {"bodies": {}, "twice": [], "extra": []}
    cal = _read(root / "calibration_examples.md")
    return Pack(root=root, name=name or root.name, brief=strip_comments(brief or "").strip(),
                values=values_of(card["bodies"]), card=card, map=read_map(root),
                calibration_raw=cal or "", has_brief=brief is not None, has_card=card_text is not None,
                version=pack_version(root))


def control_types(prompts_dir: Optional[Path]) -> Dict[int, str]:
    if prompts_dir is None:
        return {}
    text = _read(Path(prompts_dir) / "setup" / "control_types.md")
    out: Dict[int, str] = {}
    for line in strip_comments(text or "").splitlines():
        m = re.match(r"^\s*(\d+)\s*,.*?\bexpect:\s*(.+?)\s*$", line)
        if m:
            out[int(m.group(1))] = m.group(2)
    return out


def _same_expect(a: str, b: str) -> bool:
    return re.sub(r"\s+", " ", a or "").strip().lower() == re.sub(r"\s+", " ", b or "").strip().lower()


def check(pack: Pack, prompts_dir: Optional[Path] = None) -> Tuple[List[str], List[str]]:
    from .controls import read_controls
    errors: List[str] = []
    warnings: List[str] = []
    root = pack.root
    if not pack.has_brief:
        errors.append(f"{root}/brief.md is missing: a topic pack requires a topic brief")
    elif not pack.brief:
        errors.append(f"{root}/brief.md is empty after removing comments: write the topic brief")
    if not pack.has_card:
        errors.append(f"{root}/topic.md is missing: a topic pack requires a topic card with 10 sections (see topics/README.md)")
    else:
        bodies = pack.card["bodies"]
        for title, key in SECTIONS:
            if key not in bodies:
                errors.append(f'topic.md is missing section "## {title}"')
            elif not pack.values.get(key):
                errors.append(f'topic.md section "## {title}" is empty')
        for title in pack.card["twice"]:
            errors.append(f'topic.md section "## {title}" appears more than once')
        for h in pack.card["extra"]:
            warnings.append(f'topic.md has an unrecognized heading "## {h}" (its contents will be ignored)')
        for key in ONE_LINE:
            raw = bodies.get(key, "")
            if len(pack.values.get(key, "")) > ONE_LINE_MAX or "\n" in raw.strip():
                warnings.append(f'topic.md section "## {TITLE[key]}" should be a single line of at most '
                                f"{ONE_LINE_MAX} characters (it is embedded inside template sentences), "
                                f"currently {len(pack.values.get(key, ''))} characters"
                                + (" across multiple lines" if "\n" in raw.strip() else ""))
        for key in LONG:
            n = len(pack.values.get(key, ""))
            if n > LONG_MAX:
                warnings.append(f'topic.md section "## {TITLE[key]}" is {n} characters long, exceeding {LONG_MAX} '
                                "(judges read it on every call; overly long text dilutes the rest of the rubric)")
        for key in INSTRUCTION_SECTIONS:
            for sent in sentences(pack.values.get(key, "")):
                if any(rx.search(sent) for rx in INSTRUCTION_LIKE):
                    warnings.append(f'topic.md section "## {TITLE[key]}" contains a sentence that looks like an '
                                    f'instruction to judges; please review: "{sent}"')
    texts = [("brief.md", pack.brief)] + [(f'topic.md section "## {TITLE[k]}"', v) for k, v in pack.values.items()]
    dom = _read(root / "domain.md")
    if dom is not None:
        texts.append(("domain.md", strip_comments(dom)))
    if pack.calibration_raw:
        texts.append(("calibration_examples.md", strip_comments(pack.calibration_raw)))
    for p in pack.map.get("problems") or []:
        texts.append((f"problems/{p['name']}.md", p["text"]))
    for where, text in texts:
        if "{{" in text or "}}" in text:
            errors.append(f'{where} (after removing comments) contains "{{{{" or "}}}}": topic pack text is inserted '
                          "verbatim into prompts and must not contain placeholder syntax (HTML comments are allowed)")
    if pack.has_map:
        m = pack.map
        if not m["domain"] and not m["focus"]:
            errors.append('domain.md has neither body text nor enabled focus areas after removing "## Focus areas" '
                          'and "## Angles": either write a domain map or remove the file (without a map, all loops run free)')
        n = len(m["focus"])
        if (m["domain"] or m["focus"]) and not FOCUS_MIN <= n <= FOCUS_MAX:
            warnings.append(f"domain.md has {n} enabled focus area(s) (recommended: {FOCUS_MIN} to {FOCUS_MAX})")
        for line in m["broken"]:
            warnings.append(f'domain.md focus area or angle entries should be on a single line; '
                            f'this entry continues on the next line: "{line}"')
    controls_dir = root / "controls"
    if controls_dir.is_dir():
        fixed = control_types(prompts_dir)
        for c in read_controls(controls_dir):
            if c["problems"]:
                warnings.append(f"Control controls/{c['file']} has problems: {'; '.join(c['problems'])}")
            want = fixed.get(c["number"]) if c["number"] is not None else None
            if want is not None and not _same_expect(c["expect"], want):
                warnings.append(f"Control controls/{c['file']} expect ({c['expect']}) differs from the standard "
                                f"type {c['number']:02d} expectation ({want}) (confirm if intentional for a custom control)")
    return errors, warnings


def load(root: Path, prompts_dir: Optional[Path] = None, name: Optional[str] = None) -> Tuple[Pack, List[str]]:
    pack = read_pack(root, name)
    errors, warnings = check(pack, prompts_dir)
    if errors:
        raise TopicError(f"Topic pack {pack.root} has errors:\n  - " + "\n  - ".join(errors))
    return pack, warnings


def resolve(text: str) -> Path:
    t = str(text).strip()
    root = config.topics_root()
    if NAME.match(t) and (root / t).is_dir():
        return root / t
    p = Path(t).expanduser()
    if p.is_dir():
        return p.resolve()
    if not p.is_absolute() and (config.PKG_ROOT / p).is_dir():
        return config.PKG_ROOT / p
    packs = list_packs()
    raise TopicError(f'Topic pack "{t}" not found: no folder with that name under {root}, and not a valid directory path'
                     + (f" (available packs: {', '.join(p.name for p in packs)})" if packs else ""))


def default_dir(cfg: Dict[str, Any]) -> Path:
    return config.topic_dir(cfg)


def choose(cfg: Dict[str, Any], text: Optional[str]) -> Path:
    return resolve(text) if text else default_dir(cfg)


def list_packs(root: Optional[Path] = None) -> List[Path]:
    root = Path(root) if root is not None else config.topics_root()
    if not root.is_dir():
        return []
    return sorted(p for p in root.iterdir() if p.is_dir() and not p.name.startswith(("_", ".")))


def copy_into(pack: Pack, dst: Path) -> None:
    src = Path(pack.root)

    def ignore(d, names):
        return [n for n in names if Path(d) == src and n in NOT_COPIED and (src / n).is_dir()]
    shutil.copytree(src, dst, ignore=ignore, dirs_exist_ok=True)


def summary(pack: Pack) -> str:
    m = pack.map
    if pack.has_map:
        off = m["focus_off"] + m["angles_off"]
        marked = [str(i) for i, e in enumerate(m["empirical"], 1) if e]
        mp = (f"map {len(m['domain'])} chars, {len(m['focus'])} focus areas"
              + (f" (#{', #'.join(marked)} marked [E])" if marked else "")
              + f", {len(m['angles'])} angles"
              + (f" ({off} disabled with #off)" if off else "")
              + f", {len(m['problems'])} seed problems")
    else:
        mp = "no map (domain.md); all loops run free"
    from .controls import read_controls
    nc = len(read_controls(pack.root / "controls"))
    cal = "with calibration examples" if strip_comments(pack.calibration_raw).strip() else "no calibration examples"
    return f"Topic pack {pack.name} ({pack.root}, version {pack.version}): {mp}, {nc} controls, {cal}"


def loop_plan(cfg: Dict[str, Any], pmap: Optional[Dict[str, Any]], n: int, imported: int = 0) -> List[Dict[str, Any]]:
    every = config.empirical_every(cfg)
    free_n = config.free_every(cfg)
    has_map = bool(pmap and pmap.get("has_map"))
    focus = list((pmap or {}).get("focus") or [])
    marks = list((pmap or {}).get("empirical") or [False] * len(focus))
    angles = list((pmap or {}).get("angles") or [])
    problems = list((pmap or {}).get("problems") or [])
    out, g = [], 0
    for k in range(1, n + 1):
        item: Dict[str, Any] = {"k": k, "focus": None, "direction": None, "angle": None, "seed": None,
                                "seed_text": None}
        if k <= imported:
            item.update(mode="imported", kind="imported")
        elif not has_map or (free_n and k % free_n == 0):
            item.update(mode="free", kind="free")
        else:
            g += 1
            fi = (g - 1) % len(focus) if focus else None
            seed = problems[(g - 1) % len(problems)] if problems else None
            if every == config.EMPIRICAL_MARKS:
                emp = bool(fi is not None and marks[fi])
            else:
                emp = every > 0 and k % every == 0
            item.update(mode="guided", kind="E" if emp else "theory", focus=focus[fi] if fi is not None else ANY_FOCUS,
                        direction=fi + 1 if fi is not None else None,
                        angle=angles[(g - 1) % len(angles)] if angles else None,
                        seed=seed["name"] if seed else None, seed_text=seed["text"] if seed else None)
        out.append(item)
    return out


def unvisited(plan: List[Dict[str, Any]], pmap: Optional[Dict[str, Any]]) -> List[int]:
    n = len((pmap or {}).get("focus") or [])
    seen = {p["direction"] for p in plan if p.get("direction")}
    return [i for i in range(1, n + 1) if i not in seen]


def guided_needed(cfg: Dict[str, Any], n_focus: int, imported: int = 0) -> int:
    k = imported
    while True:
        k += 1
        plan = loop_plan(cfg, {"has_map": True, "focus": ["x"] * n_focus, "empirical": [False] * n_focus}, k, imported)
        if sum(1 for p in plan if p["mode"] == "guided") >= n_focus or k > 10000:
            return k


def ranges_text(nums: List[int]) -> str:
    if not nums:
        return ""
    if len(nums) == 2:
        return f"{nums[0]} and {nums[1]}"
    if nums == list(range(nums[0], nums[-1] + 1)) and len(nums) > 2:
        return f"{nums[0]} to {nums[-1]}"
    return ", ".join(map(str, nums))


def run_pack(run_dir: Path) -> Optional[Pack]:
    d = Path(run_dir) / "topic"
    if not d.is_dir():
        return None
    meta_name = None
    try:
        import json
        meta_name = ((json.loads((Path(run_dir) / "run.json").read_text(encoding="utf-8")) or {}).get("topic") or {}).get("name")
    except (OSError, ValueError):
        pass
    return read_pack(d, meta_name)


def run_prompts(run_dir: Path, explorers: Optional[List[str]] = None):
    from .templates import PromptSet
    return PromptSet.load(Path(run_dir) / "prompts", explorers, topic=run_pack(run_dir))
