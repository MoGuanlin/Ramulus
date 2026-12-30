"""Rehearse a submission before it is accepted."""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Any, Dict, Iterable, List, Optional, Set, Tuple

from ..core.schema import NODE_BODY_WORDS
from ..core.validate import load_validator
from .errors import TransitionError

if TYPE_CHECKING:
    from .engine import Engine, TxContext

_REFERENCE = re.compile(r"verify_tree: (?P<node>\S+): (?P<kind>missing referenced file|missing referenced directory"
                        r"|reference leaves workspace|external Markdown reference in (?P<name>.+?)): (?P<value>.+)")
_CARD = re.compile(r"exploration_tree/nodes/(N\d{4})\.md")
_FRONT_MATTER = re.compile(r"\A---\n.*?\n---\n", re.S)
ACTIVE_DIRECTORIES = ("exploration_tree", "artifacts", "route_selection")
LINK_HINT = ("Outside code and mathematics, text of the form [label](target) is a Markdown link, and verify_tree.py "
             "requires its target to exist, resolved from the directory of the file that holds it (node cards are in "
             "exploration_tree/nodes/). Write mathematics in $...$, and name a workspace file by its path from the "
             "workspace root as plain text, such as artifacts/N0001/CONSTRUCTION.md.")


@dataclass
class Text:
    label: str
    text: str


def texts(value: Any, label: str = "", *, first: int = 0) -> List[Text]:
    if isinstance(value, str):
        return [Text(label, value)]
    if isinstance(value, dict):
        return [t for key, item in value.items() for t in texts(item, f"{label}.{key}" if label else str(key), first=first)]
    if isinstance(value, list):
        return [t for index, item in enumerate(value, first) for t in texts(item, f"{label}[{index}]", first=first)]
    return []


UNCHECKED_BODY = "The report body is not part of this check."


def selector_texts(contract: Any, body: Optional[str]) -> List[Text]:
    return texts(contract) + ([Text("report body", body)] if body is not None else [])


def construction_texts(summary: str, external_sources: Any) -> List[Text]:
    return [Text("summary", summary)] + texts(external_sources or [], "external_sources", first=1)


def check_texts(body: str, **fields: Any) -> List[Text]:
    return [Text("report body", body)] + texts(fields)


class Rehearsal:
    def _rehearse(self: "Engine", staged: "TxContext", job_id: str, submitted: List[Text]) -> List[str]:
        with self._scratch(rehearsal=True) as trial:
            job = self.job(job_id)
            errors: List[str] = []
            try:
                self._apply_result(trial, job)
                if job.kind == "selector":
                    for node_id in trial.data.get("nodes_created", []):
                        card = self.nodes()[node_id]
                        if card.get("selector_report_path") == job.submission["report_path"] \
                                and card.body_words() > NODE_BODY_WORDS:
                            errors.append(f"route {card.get('route_key')}: the node card would have "
                                          f"{card.body_words()} words; keep it below about {NODE_BODY_WORDS} by "
                                          "moving detail into the report body")
                self._finalize(trial)
            except TransitionError as exc:
                nodes = self.nodes()
                created = {n: nodes[n].get("route_key") for n in trial.data.get("nodes_created", []) if n in nodes}
                written = {self.ws.rel(path) for path in staged.tx.touched + trial.tx.touched}
                errors += locate(exc.errors, root=self.ws.root, module=load_validator(self.ws),
                                 submitted=submitted, written=written, created=created)
            return errors


class _References:
    def __init__(self, root: Path, module: Any, start: Iterable[str]):
        self.root = root.resolve()
        self.texts: Dict[str, str] = {}
        self.found: Dict[str, List[Tuple[str, str, Path]]] = {}
        followed = getattr(module, "ACTIVE_DIRECTORIES", ACTIVE_DIRECTORIES)
        queue = list(start)
        while queue:
            rel = queue.pop(0)
            path = self.root / rel
            if rel in self.texts or not path.is_file():
                continue
            text = self.texts[rel] = path.read_text(encoding="utf-8", errors="replace")
            refs: List[Tuple[str, str, Path]] = []
            for raw in module.markdown_link_targets(text[_body_start(rel, text):]):
                if "://" not in raw and not raw.startswith(("#", "mailto:")):
                    refs.append(("link", raw, (path.parent / raw.split("#")[0]).resolve()))
            for raw in module.artifact_references(text, self.root):
                refs.append(("path", raw, (self.root / raw).resolve()))
            self.found[rel] = refs
            for _, _, target in refs:
                if target.suffix == ".md" and target.is_relative_to(self.root) and target.is_file():
                    cited = target.relative_to(self.root).as_posix()
                    if cited.split("/")[0] in followed:
                        queue.append(cited)

    def hits(self, kind: str, value: str, name: Optional[str]) -> List[Tuple[str, str, str]]:
        out: List[Tuple[str, str, str]] = []
        for rel, refs in self.found.items():
            for how, raw, target in refs:
                if kind == "missing referenced file":
                    hit = raw == value if how == "path" else (
                        target.is_relative_to(self.root) and str(target.relative_to(self.root)) == value)
                elif kind == "reference leaves workspace":
                    hit = how == "path" and raw == value
                elif name is not None:
                    hit = how == "link" and raw == value and Path(rel).name == name
                else:
                    hit = how == "link" and raw == value
                if hit and (rel, how, raw) not in out:
                    out.append((rel, how, raw))
        return out

    def lines(self, rel: str, how: str, raw: str) -> List[int]:
        text = self.texts[rel]
        numbered = list(enumerate(text.splitlines(), 1))[_front_lines(rel, text) if how == "link" else 0:]
        return ([n for n, line in numbered if any(needle in line for needle in _needles(how, raw))]
                or [n for n, line in numbered if raw in line])


def locate(errors: Iterable[str], *, root: Path, module: Any, submitted: List[Text], written: Set[str],
           created: Dict[str, str]) -> List[str]:
    start = [rel for rel in sorted(written) if rel.endswith(".md")
             and (_CARD.fullmatch(rel) or rel.split("/")[0] in ACTIVE_DIRECTORIES[1:])]
    references = _References(root, module, start)
    out: List[str] = []
    linked = False
    for error in errors:
        match = _REFERENCE.fullmatch(error)
        found: List[str] = []
        for rel, how, raw in references.hits(match["kind"], match["value"], match["name"]) if match else []:
            linked = linked or how == "link"
            lines = references.lines(rel, how, raw)
            what = _explain(match["kind"], match["value"], how, raw)
            text = references.texts[rel]
            if rel in written:
                sources = _sources(submitted, how, raw, text)
                place = _place(rel, text, lines, created, with_line=not sources)
                found += ([f"{t.label}{f', line {n}' if n else ''} (written to {place}): {what} ({error})"
                           for t, n in sources] or [f"{place}: {what} ({error})"])
            else:
                citing = ", ".join(t.label for t in submitted if rel in t.text)
                found.append(f"{_place(rel, text, lines, created, with_line=True)}"
                             f"{f' (cited by {citing})' if citing else ''}: {what} ({error})")
        out += found or [f"processing this submission would fail: {error}{_naming(error, created)}"]
    out = list(dict.fromkeys(out))
    return out + [LINK_HINT] if linked else out


def _naming(error: str, created: Dict[str, str]) -> str:
    named = [f"{node} is the node card of route {key}" for node, key in created.items()
             if re.search(rf"\b{node}\b", error)]
    return f" ({'; '.join(named)})" if named else ""


def _body_start(rel: str, text: str) -> int:
    match = _FRONT_MATTER.match(text) if _CARD.fullmatch(rel) else None
    return match.end() if match else 0


def _front_lines(rel: str, text: str) -> int:
    return text[:_body_start(rel, text)].count("\n")


def _needles(how: str, raw: str) -> Tuple[str, ...]:
    return ("](" + raw, "](<" + raw) if how == "link" else (raw,)


def _sources(submitted: List[Text], how: str, raw: str, written: str) -> List[Tuple[Text, Optional[int]]]:
    out = []
    for item in submitted:
        lines = item.text.splitlines() or [item.text]
        for number, line in enumerate(lines, 1):
            line = line.strip()
            if any(needle in line for needle in _needles(how, raw)) and (
                    line in written or json.dumps(line, ensure_ascii=False)[1:-1] in written):
                out.append((item, number if len(lines) > 1 else None))
    return out


def _place(rel: str, text: str, lines: List[int], created: Dict[str, str], *, with_line: bool) -> str:
    card = _CARD.fullmatch(rel)
    if not card:
        return f"{rel}, line {', '.join(map(str, lines))}" if with_line and lines else rel
    name = f"the node card of route {created[card[1]]}" if card[1] in created else f"node card {card[1]}"
    if not lines or lines[0] <= _front_lines(rel, text):
        return f"{name}, front matter"
    heading = next((line for line in reversed(text.splitlines()[:lines[0]]) if line.startswith("#")), "")
    return f"{name}, section {heading.lstrip('#').strip()}"


def _explain(kind: str, value: str, how: str, raw: str) -> str:
    if how == "path":
        return f"{raw} {'leaves the workspace' if kind == 'reference leaves workspace' else 'does not exist'}"
    if kind == "missing referenced file":
        return f"the Markdown link target `{raw}` resolves to {value}, which does not exist"
    if kind == "missing referenced directory":
        return f"the Markdown link target `{raw}` names a directory that does not exist"
    return f"the Markdown link target `{raw}` leaves the workspace"
