"""Job homes: the directory each fresh child starts in."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import TYPE_CHECKING, Any, Dict, List, Optional, Sequence

from ..core.jobs import Job
from ..core.nodes import Node
from ..core.schema import REVIEW_FIELDS
from ..core.selection import Selection, has_review_contract, selection_for
from ..protocol.excerpt import Section, demote, in_code, nest, role_sections
from ..protocol.render import PROTOCOL_FILES

if TYPE_CHECKING:  # pragma: no cover
    from ..engine.engine import Engine
    from ..engine.tx import Transaction

PROHIBITION = (
    "You must not create, spawn, fork, or delegate to any agent, sub-agent, or descendant, by any "
    "tool or command (including starting another `codex` process). Only the root creates child "
    "agents. The runner stops a child that attempts this and records a violation."
)
LEDGER_ROLES = {
    "selector": ("route_selector",),
    "construction": ("constructor",),
    "repair": ("constructor", "repair"),
    "salvage": ("constructor", "repair"),
    "check": ("checker",),
}
REQUIRED_SECTIONS = {kind: ("1", "2", "7") for kind in ("construction", "repair", "salvage", "check")}
HOME_FILES = {"selector": ("RESEARCH_PROMPT.md", "route_selection/README.md"), "setup": ()}
CHILD_FILES = ("RESEARCH_PROMPT.md",)
_PLACE = re.compile(r"^(#{1,6}) \{\{protocol:([^}\s]+)\}\}[ \t]*$", re.M)
_HEADING = re.compile(r"^(#{1,6})\s")
_CITATION = re.compile(r" \((?:`?RESEARCH_PROMPT\.md`?,? )?Sections? [^()]*\)")

SUBMIT_TOOLS = {"route_selector": "submit_selector_report", "constructor": "submit_construction",
                "checker": "submit_check", "problem_setup": "submit_problem_pack"}

TASK_TITLES = {
    "selector": "Route selection for {target}",
    "construction": "Construction of {target}",
    "repair": "Repair revision of {target}",
    "salvage": "Salvage revision of {target}",
    "check": "Independent check of {target}",
    "setup": "Problem setup",
}


def home_dir(engine: "Engine", job: Job) -> Path:
    return engine.ws.job_home(job.job_id)


def prepare_home(engine: "Engine", job: Job, tx: "Transaction") -> Path:
    card, selection = _card_and_selection(engine, job)
    if selection:
        job.selection_mode, job.route_position = selection.mode, selection.position
    home = home_dir(engine, job)
    tx.mkdir(home)
    tx.mkdir(engine.ws.job_dir(job.job_id) / "logs")
    tx.write_text(home / "AGENTS.md", assemble_agents(engine, job))
    tx.write_text(home / "CARD.md", card)
    return home


def assemble_agents(engine: "Engine", job: Job) -> str:
    contract = (engine.ws.contracts / f"{job.role}.md").read_text(encoding="utf-8").strip()
    files = HOME_FILES.get(job.kind, CHILD_FILES)
    if "{{card}}" not in contract:
        contract += "\n\n{{card}}"
    text = contract.replace("{{card}}", _card_paragraph(engine, files))
    if job.selection_mode:
        text = text.replace("## Your assignment\n", f"## Your assignment\n\n"
                            f"`{job.selector_id}` · `{job.target}` · `{job.selection_mode}`\n", 1)
    elif job.role == "constructor":
        title = TASK_TITLES[job.kind].format(target=job.target)
        text = text.replace("## Your assignment\n", f"## Your assignment\n\n### {title}\n", 1)
    if files:
        text = _place_protocol(engine, job, text)
    return _tidy(text)


def _card_paragraph(engine: "Engine", files: Sequence[str]) -> str:
    text = (f"Your assignment card is `CARD.md` in this directory; it holds this job's facts. The campaign "
            f"workspace is `{engine.ws.root}`, and every workspace path in this file and on the card is "
            "relative to it.")
    if "route_selection/README.md" in files:
        text += ("\n\nOther files and tool messages cite the research protocol by section, as in "
                 "\"`RESEARCH_PROMPT.md`, Section 4.3\", and the report contract by its file name, "
                 "`route_selection/README.md`. The parts of each that apply to you are in this file under the "
                 "same section number or file name, so you never need to open either file.")
    elif files:
        text += ("\n\nOther files and tool messages cite the research protocol by section, as in "
                 "\"`RESEARCH_PROMPT.md`, Section 7\". The parts of each section that apply to you are in this "
                 "file under the same section number, so you never need to open `RESEARCH_PROMPT.md`.")
    return text


def role_protocol(engine: "Engine", job: Job) -> Dict[str, Optional[List[Section]]]:
    values = engine.protocol_values()
    mode = job.selection_mode if job.kind == "selector" else None
    found = {rel: role_sections(rel, values, LEDGER_ROLES[job.kind], selection_mode=mode,
                               required=REQUIRED_SECTIONS.get(job.kind, ()) if rel == "RESEARCH_PROMPT.md" else (),
                               rendered=(engine.ws.root / rel).read_text(encoding="utf-8"))
             for rel in HOME_FILES.get(job.kind, CHILD_FILES)}
    titles = _ROLE_TITLES.get(job.role, {})
    for section in found.get("RESEARCH_PROMPT.md") or []:
        section.title = titles.get(section.number, section.title)
    if mode:
        _group_selector_rules(found, mode)
    return found


_ROLE_TITLES = {
    "constructor": {"4.3": "Framework-independent branches"},
    "checker": {"4.3": "Scope of the mathematical verdict"},
    "route_selector": {"4.2": "Scope of a selector report", "10": "Bounds recorded by the root"},
}


_MODE_TITLES = {"ROOT": "Root-level selection", "NORMAL": "Ordinary selection",
                "REVIEW": "Route review", "FOLLOW_UP": "Trial follow-up"}


def _group_selector_rules(found: Dict[str, Optional[List[Section]]], mode: str) -> None:
    sections = [s for items in found.values() for s in items or []]
    for section in sections:
        if tree := section.selector_parts.pop("tree", ""):
            section.text = section.text.rstrip() + "\n\n### Tree changes carried out by the root\n\n" + tree
    grouped = [s for s in sections if s.selector_parts]
    if not grouped:
        return
    destination = next((s for s in sections if s.number == "4.3"), grouped[0])
    parts = [destination.text.rstrip(), f"#### {_MODE_TITLES[mode]} ({mode})"]
    for group in ("procedure", "decisions"):
        if group == "decisions":
            parts.append("#### Control decisions")
        for section in grouped:
            if chunk := section.selector_parts.pop(group, ""):
                if group == "procedure" and not section.number:
                    parts.append("##### " + " · ".join(f"`{field}`" for field in REVIEW_FIELDS))
                parts.append(chunk.rstrip())
    if any(s.selector_parts for s in grouped):
        raise ValueError("unplaced selector instructions")
    destination.text = "\n\n".join(filter(None, parts)) + "\n"


def section_title(rel: str, section: Section) -> str:
    return f"{section.title} (Section {section.number})" if section.number else f"{section.title} (`{rel}`)"


def placed_section(rel: str, section: Section, level: int) -> str:
    return f"{'#' * level} {section_title(rel, section)}\n\n{nest(section, level).rstrip()}"


def _place_protocol(engine: "Engine", job: Job, text: str) -> str:
    found = role_protocol(engine, job)
    placed = set()

    def place(match: "re.Match[str]") -> str:
        ref = match.group(2)
        rel, number = (ref, "") if ref in PROTOCOL_FILES else ("RESEARCH_PROMPT.md", ref)
        placed.add((rel, number))
        section = next((s for s in found.get(rel) or [] if s.number == number), None)
        if section is None or not section.text:
            return ""
        return placed_section(rel, section, len(match.group(1)))

    text = _PLACE.sub(place, text)
    rest = [(rel, s) for rel, sections in found.items() for s in sections or []
            if s.text and (rel, s.number) not in placed]
    if rest:
        text += ("\n\n## Other rules for your role\n\n" if placed else "\n\n## The protocol for your role\n\n")
        text += "\n\n".join(placed_section(rel, s, 3) for rel, s in rest)
    for rel, sections in found.items():
        if sections is None:
            first, _, body = demote((engine.ws.root / rel).read_text(encoding="utf-8").strip()).partition("\n")
            text += f"\n\n{first} (`{rel}`)\n{body}" if first.startswith("## ") else f"\n\n## `{rel}`\n\n{first}\n{body}"
    return text


def _tidy(text: str) -> str:
    lines = text.strip().splitlines()
    code = in_code(lines)
    level = [0 if code[i] or not _HEADING.match(line) else len(_HEADING.match(line).group(1))
             for i, line in enumerate(lines)]
    keep = [True] * len(lines)
    for i in range(len(lines) - 1, -1, -1):
        if level[i]:
            under = range(i + 1, next((k for k in range(i + 1, len(lines)) if 0 < level[k] <= level[i]), len(lines)))
            keep[i] = any(keep[k] if level[k] else bool(lines[k].strip()) for k in under)
    out: List[str] = []
    for i, line in enumerate(lines):
        if keep[i] and (line.strip() or code[i] or (out and out[-1].strip())):
            out.append(line)
    return "\n".join(out).strip() + "\n"


def _and(items: List[str]) -> str:
    if len(items) == 1:
        return items[0]
    return ", ".join(items[:-1]) + (", and " if len(items) > 2 else " and ") + items[-1]


def build_card(engine: "Engine", job: Job) -> str:
    return _card_and_selection(engine, job)[0]


def _card_and_selection(engine: "Engine", job: Job) -> tuple[str, Optional[Selection]]:
    nodes = engine.nodes()
    selection = None
    if job.kind == "selector":
        if has_review_contract(engine.ws):
            selection = selection_for(engine.ws, nodes, job.target)
        body = _selector_card(engine, job, nodes, selection)
    else:
        builders = {"construction": _construction_card, "repair": _revision_card, "salvage": _revision_card,
                    "check": _check_card, "setup": _setup_card}
        body = builders[job.kind](engine, job, nodes, engine.node_state())
    return _header(engine, job) + "\n\n" + body + "\n", selection


def _header(engine: "Engine", job: Job) -> str:
    writable = [f"`{p}/`" for p in job.writable] + ["this job home"]
    lines = [
        f"# Assignment card {job.job_id}: {TASK_TITLES[job.kind].format(target=job.target)}",
        "",
        f"- Identity: `{job.identity}` (fresh; this identity is never reused).",
        f"- Role: `{job.role}`.",
        "- Target: the problem pack (the research has not started)." if job.kind == "setup"
        else f"- Target node: `{job.target}`.",
        f"- Workspace: `{engine.ws.root}` (all paths below are relative to it).",
        f"- Output path: `{job.deliverable}`.",
        f"- Submission tool: `{SUBMIT_TOOLS[job.role]}`.",
        f"- Writable paths: {', '.join(writable)}.",
        f"- Reason for this assignment: {_CITATION.sub('', job.reason)}",
        f"- Prohibition: {PROHIBITION}",
    ]
    if job.supersedes and (old := engine.job(job.supersedes)).launched_at:
        lines.append(
            f"- This task was previously assigned to `{old.identity}` ({old.job_id}), which ended without a "
            "complete persisted result. Any partial output it left in your writable paths is discovery "
            "material only; verify everything you reuse.")
    lines += ["", "There is no wall-clock limit. Work until the task is complete, then submit."]
    return "\n".join(lines)


def _required_reading(job: Job, extra: List[str]) -> str:
    items = list(extra)
    if job.kind in REQUIRED_SECTIONS:
        items.insert(0, f"Sections {_and(list(REQUIRED_SECTIONS[job.kind]))} in your `AGENTS.md`")
    return "## Required reading\n\n" + "\n".join(f"- {item}" for item in items)


def _ancestry(nodes: Dict[str, Node], node_id: str) -> List[str]:
    chain, current = [], nodes.get(node_id)
    seen = set()
    while current is not None and current.node_id not in seen:
        seen.add(current.node_id)
        chain.append(current.node_id)
        parent = current.get("parent_id")
        current = nodes.get(parent) if parent else None
    return chain


def _node_paths(engine: "Engine", ids: List[str]) -> str:
    return ", ".join(f"`{engine.ws.rel(engine.ws.node_path(n))}`" for n in ids)


def _cross_dependency_lines(node: Node) -> List[str]:
    return [f"`{d['node_id']}`: {d['result']} (`{d['evidence_path']}`)"
            for d in node.get("cross_dependencies") or []]


def _selector_card(engine: "Engine", job: Job, nodes: Dict[str, Node], selection: Optional[Selection]) -> str:
    target = nodes[job.target]
    sel_dir = engine.ws.rel(engine.ws.selector_dir(job.selector_id))
    lines = ["## Task", "", f"Recommend the control decision for `{job.target}`; your report directory is `{sel_dir}/`."]
    reading = ["`exploration_tree/TREE.md` and `RESEARCH_REGISTRY.md`"]
    if selection:
        facts = {"route_position": selection.position, "selection_mode": selection.mode}
        if selection.trial_condition is not None:
            facts["trial_condition"] = selection.trial_condition
        lines[2:2] = ["```json", json.dumps(facts, indent=2, ensure_ascii=False), "```", ""]
    if job.target == "N0000":
        open_nodes = [n for n, node in sorted(nodes.items()) if node.is_open]
        lines += ["", "This is a root-initiated new-route assignment: recommend `EXPAND` for `N0000` with exactly "
                  "one route whose `proposed_parent` is `N0000`, or, if you recommend no route, `TERMINATE` with "
                  "`termination_kind: EXHAUSTED` under \"Root-level selection\" in Section 4.3, which closes no "
                  "node. Neither reopens or modifies `N0000`. "
                  f"Open frontier now: {', '.join(open_nodes) if open_nodes else 'empty'}."]
    else:
        lines += ["", f"`{job.target}` is `{target.get('status')}`, `{target.get('credibility')}`, "
                  f"`mathematical_verdict: {target.get('mathematical_verdict')}`. Its ancestry: "
                  f"{_node_paths(engine, _ancestry(nodes, job.target))}. Its evidence: "
                  + (", ".join(f"`{p}`" for p in target.get("evidence_paths") or []) or "none")
                  + "; its checks: "
                  + (", ".join(f"`{p}`" for p in target.get("independent_check_paths") or []) or "none") + "."]
        reading.append(f"the node card of `{job.target}`, its ancestry, its evidence, and its checks (above)")
        if selection:
            lines += _selection_reading(selection, nodes)
    reading.append("the node cards, artifacts, and references your recommendation relies on, including completed "
                   "and terminated routes you compare against")
    return "\n".join(lines + ["", _required_reading(job, reading)])


def _selection_reading(selection: Selection, nodes: Dict[str, Node]) -> List[str]:
    if selection.mode == "FOLLOW_UP":
        path = nodes[selection.route[-1]].get("selector_report_path")
        return ["", f"Original trial assignment: `{path}`."]
    if selection.mode != "REVIEW":
        return []
    launch = nodes[selection.route[0]].get("selector_report_path")
    earlier = ", ".join(f"`{p}`" for p in selection.previous_reviews) or "none"
    lines = ["", "## Route to review", "", f"Opening report: `{launch}`.",
             f"Earlier reviews: {earlier}.", ""]
    for pos, node_id in enumerate(selection.route, 1):
        paths = nodes[node_id].get("independent_check_paths") or []
        checks = ", ".join(f"`{p}`" for p in paths) or "none"
        lines.append(f"{pos}. `exploration_tree/nodes/{node_id}.md` — {checks}")
    return lines


def _prior_revisions(job: Job, entry: Dict[str, Any]) -> List[Dict[str, Any]]:
    return [r for r in entry.get("revisions", []) if r["revision"] < job.revision]


def _source_lines(job: Job, state: Dict[str, Any]) -> List[str]:
    entry = state.get(job.target, {})
    downloads = entry.get("downloads", [])
    cited = [(rev["revision"], source) for rev in _prior_revisions(job, entry)
             for source in rev.get("external_sources") or []]
    if not downloads and not cited:
        return []
    lines = ["", "## External papers", ""]
    if downloads:
        lines += [f"Already downloaded for `{job.target}`:", ""] + [
            f"- `{d['path']}` from <{d['url']}> ({d['content_type']}, {d['bytes']} bytes)" for d in downloads]
    if cited:
        lines += ["", "Cited by earlier revisions: "
                  + "; ".join(f"revision {n} {s['id']} (`{s['copy_path']}`)" for n, s in cited)
                  + "; an earlier revision's citations do not carry over, so list again in `external_sources` "
                  "any you still use."]
    return lines


def _node_sources(node: Node) -> str:
    lines = [line for line in node.sections.get("Required sources and evidence paths", "").splitlines()
             if line != "- `RESEARCH_PROMPT.md`, Sections 1, 2, and 7."]
    return "\n".join(lines).strip() or "None."


def _construction_reading(engine: "Engine", job: Job, nodes: Dict[str, Node]) -> List[str]:
    node = nodes[job.target]
    rel = engine.ws.rel(engine.ws.node_path(job.target))
    deps = _cross_dependency_lines(node)
    lines = [
        "",
        f"Route content (claim, precise bounded claim, hypotheses and quantifiers, acceptance and rejection criteria, "
        f"integration interface, obligations): the node card `{rel}` and the recommending selector report "
        f"`{node.get('selector_report_path')}`. Ancestry: {_node_paths(engine, _ancestry(nodes, job.target))}.",
    ]
    if job.kind == "construction":
        lines += ["", f"Claim: {node.claim}"]
    lines += ["", "Sources to read:", "", _node_sources(node)]
    if deps:
        lines += ["", "Cross-dependencies (usable only as cited):", ""] + [f"- {d}" for d in deps]
    return lines


def _construction_card(engine: "Engine", job: Job, nodes: Dict[str, Node], state: Dict[str, Any]) -> str:
    node = nodes[job.target]
    rel = engine.ws.rel(engine.ws.node_path(job.target))
    lines = [
        "## Task",
        "",
        f"Construct the bounded investigation of `{job.target}` (`research_direction: {node.get('research_direction')}`, "
        f"`route_key: {node.get('route_key')}`, `claim_key: {node.get('claim_key')}`) and write the standalone result "
        f"to `{job.deliverable}`; submit it with `revision_kind: construction`.",
        *_construction_reading(engine, job, nodes),
    ]
    lines += _source_lines(job, state)
    lines += ["", _required_reading(job, [f"the node card `{rel}`, its ancestry, and the sources above"])]
    return "\n".join(lines)


def _revision_card(engine: "Engine", job: Job, nodes: Dict[str, Node], state: Dict[str, Any]) -> str:
    node = nodes[job.target]
    entry = state.get(job.target, {})
    rel = engine.ws.rel(engine.ws.node_path(job.target))
    revisions = [r for r in _prior_revisions(job, entry) if r.get("path")]
    current = revisions[-1] if revisions else None
    checks = [r for r in revisions if r.get("check_path")]
    check_lines = []
    for rev in checks:
        objections = (rev.get("check") or {}).get("objections") or []
        text = f"`{rev['check_path']}` (on `{rev['path']}`): {rev.get('recommendation')}"
        if objections:
            text += "; objections: " + " | ".join(objections)
        check_lines.append(text)
    lines = ["## Task", ""]
    if job.kind == "repair":
        lines.append(
            f"Write a repair revision of `{job.target}` that answers the objections of its failed check. A repair "
            "keeps the node's claim. If an objection cannot be met without changing the claim's statement or "
            "mechanism, write a salvage revision instead and submit it with `revision_kind: salvage` "
            "(Section 7); otherwise submit with `revision_kind: repair`.")
    else:
        reason = ("two repair rounds have each failed their check"
                  if entry.get("failed_repair_rounds", 0) >= 2 else
                  "an objection cannot be met without changing the claim's statement or mechanism, or an earlier "
                  "salvage failed its check")
        lines.append(
            f"Write a salvage revision of `{job.target}` ({reason}): the strongest useful conclusion the existing "
            "work actually establishes, such as a weaker statement with a stated use, a theorem-strength blocker, "
            "or a counterexample to the claim, with proposed verdict `UNRESOLVED` or `REFUTED` accordingly. Do not "
            "salvage an arbitrary true statement merely to obtain `CREDIBLE`. Submit with `revision_kind: salvage`.")
    lines += [
        "",
        f"Node: `{rel}` (`research_direction: {node.get('research_direction')}`, `claim_key: "
        f"{node.get('claim_key')}`); claim: {node.claim}",
        "",
        f"Current construction artifact: `{current['path']}`." if current else "Current construction artifact: none.",
        "",
        "Every check report so far:",
        "",
        *[f"- {line}" for line in check_lines],
        "",
        f"Write the new revision to `{job.deliverable}`. At its top, state which objection each change answers, "
        f"naming each check report file ({', '.join('`' + Path(r['check_path']).name + '`' for r in checks)}).",
        *_construction_reading(engine, job, nodes),
        *_source_lines(job, state),
        "",
        _required_reading(job, ["the node card, every earlier revision, and every check report listed above",
                                "the node's ancestry and the sources above"]),
    ]
    return "\n".join(lines)


def _check_card(engine: "Engine", job: Job, nodes: Dict[str, Node], state: Dict[str, Any]) -> str:
    node = nodes[job.target]
    entry = state.get(job.target, {})
    rev = next((r for r in entry.get("revisions", []) if r["revision"] == job.revision), {})
    rel = engine.ws.rel(engine.ws.node_path(job.target))
    evidence = rev.get("evidence_paths") or []
    earlier = [r["check_path"] for r in _prior_revisions(job, entry) if r.get("check_path")]
    targets = node.sections.get("Independent check targets", "None.")
    lines = [
        "## Task",
        "",
        f"Perform the refutation-first independent check of revision {job.revision} of `{job.target}`: "
        f"`{rev.get('path')}` by `{rev.get('identity')}`.",
        "",
        f"Node: `{rel}`; claim: {node.claim}",
        f"Ancestry: {_node_paths(engine, _ancestry(nodes, job.target))}.",
        "",
        "Evidence to check: " + (", ".join(f"`{p}`" for p in evidence) or "none") + ".",
        "",
        "Check targets named on the node card:",
        "",
        targets,
    ]
    sources = rev.get("external_sources") or []
    if sources:
        lines += ["", "## External sources cited directly", "",
                  f"The revision cites these results without re-proof (list: `{rev.get('citations_path')}`). Audit "
                  "each and give it a `source_checks` entry:", ""]
        for source in sources:
            ref = source["reference"]
            lines.append(f"- {source['id']}: {ref['authors']}, *{ref['title']}*, {ref['venue']} ({ref['year']}), "
                         f"{ref['locator']} [{source['venue_kind']}]. Cited: " + "; ".join(source["cited_results"])
                         + f". Copy: `{source['copy_path']}` (from <{source['url']}>, SHA-256 "
                         f"`{source['sha256'][:16]}...`). Transcription: `{source['transcription_path']}`.")
    lines += ["", "## Context", "",
              f"Proposed verdict: `{rev.get('proposed_verdict', 'UNRESOLVED')}`. Constructor's summary: {rev.get('summary', '')}"]
    if earlier:
        lines += ["", "Earlier check reports of this node (context; judge the current revision on its own): "
                  + ", ".join(f"`{p}`" for p in earlier) + "."]
    lines += ["", _required_reading(job, [f"the node card `{rel}`, its ancestry, and every evidence file listed above"])]
    return "\n".join(lines)


def _document_lines(engine: "Engine", directory: Path) -> List[str]:
    lines = []
    for sub in sorted(p for p in directory.iterdir()) if directory.is_dir() else []:
        files = sorted(p for p in sub.rglob("*") if p.is_file()) if sub.is_dir() else [sub]
        names = []
        for path in files:
            note = "" if path.suffix.lower() == ".md" else " (not Markdown)"
            names.append(f"`{engine.ws.rel(path)}`{note}")
        lines.append(f"- `{engine.ws.rel(sub)}{'/' if sub.is_dir() else ''}`: " + (", ".join(names) or "empty"))
    return lines


def _setup_card(engine: "Engine", job: Job, nodes: Dict[str, Node], state: Dict[str, Any]) -> str:
    setup = engine.config.get("setup") or {}
    question = engine.ws.question_md.read_text(encoding="utf-8").strip()
    draft = engine.ws.rel(engine.ws.setup_draft)
    lines = [
        "## Task",
        "",
        "Draft the problem pack for this campaign from the user's research question and documents below, "
        f"following your role contract: `{draft}/pack.json`, `{draft}/NOTES.md`, and a Markdown transcription of "
        "each non-Markdown baseline document.",
    ]
    feedback = setup.get("feedback") or []
    if feedback:
        lines += ["", "## The user's feedback on earlier drafts", ""]
        for item in feedback:
            where = f" (on `{engine.ws.rel(engine.ws.setup_candidate(item['candidate']))}/`)" if item.get("candidate") else ""
            lines.append(f"- {item['text']}{where}")
        lines += ["", f"Your draft directory `{draft}/` still holds the previous draft; revise it so that it "
                  "answers every point of the feedback, and record in `NOTES.md` how it does."]
    lines += [
        "",
        "## The research question (as the user wrote it)",
        "",
        *[f"> {line}" if line else ">" for line in question.splitlines()],
        "",
        "## Documents",
        "",
        "Baseline (user-designated; exactly one `baseline` entry each, keyed by the directory name):",
        "",
        *(_document_lines(engine, engine.ws.references / "baseline") or ["- none"]),
        "",
        "Context only (background, never baseline):",
        "",
        *(_document_lines(engine, engine.ws.references / "context") or ["- none"]),
    ]
    limits = engine.limits
    lines += [
        "",
        "## Campaign settings (for your information)",
        "",
        f"The user set at most {limits['max_children']} child agents at a time and at most "
        f"{limits['max_open_nodes']} open frontier nodes, with a floor of {limits['min_open_nodes']}; the "
        "protocol states these values. They are not part of the pack.",
    ]
    return "\n".join(lines)
