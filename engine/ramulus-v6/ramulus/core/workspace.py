"""The campaign workspace layout."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Union

NODE_ID_RE = re.compile(r"^N\d{4}$")
SELECTOR_ID_RE = re.compile(r"^S\d{4}$")
JOB_ID_RE = re.compile(r"^J\d{4,}$")

PathLike = Union[str, Path]


class WorkspaceError(ValueError):
    pass


class Workspace:
    def __init__(self, root: PathLike):
        self.root = Path(root).resolve()

    @property
    def research_prompt(self) -> Path:
        return self.root / "RESEARCH_PROMPT.md"

    @property
    def agents_md(self) -> Path:
        return self.root / "AGENTS.md"

    @property
    def references(self) -> Path:
        return self.root / "references"

    @property
    def exploration_tree(self) -> Path:
        return self.root / "exploration_tree"

    @property
    def verify_tree(self) -> Path:
        return self.exploration_tree / "verify_tree.py"

    @property
    def nodes_dir(self) -> Path:
        return self.exploration_tree / "nodes"

    @property
    def tree_md(self) -> Path:
        return self.exploration_tree / "TREE.md"

    @property
    def registry(self) -> Path:
        return self.root / "RESEARCH_REGISTRY.md"

    @property
    def route_selection(self) -> Path:
        return self.root / "route_selection"

    @property
    def selector_readme(self) -> Path:
        return self.route_selection / "README.md"

    @property
    def artifacts(self) -> Path:
        return self.root / "artifacts"

    def node_path(self, node_id: str) -> Path:
        _check(NODE_ID_RE, node_id, "node id")
        return self.nodes_dir / f"{node_id}.md"

    def selector_dir(self, selector_id: str) -> Path:
        _check(SELECTOR_ID_RE, selector_id, "selector id")
        return self.route_selection / selector_id

    def report_path(self, selector_id: str) -> Path:
        return self.selector_dir(selector_id) / "REPORT.md"

    def artifact_dir(self, node_id: str) -> Path:
        _check(NODE_ID_RE, node_id, "node id")
        return self.artifacts / node_id

    def check_dir(self, node_id: str) -> Path:
        return self.artifact_dir(node_id) / "check"

    @property
    def state(self) -> Path:
        return self.root / ".ramulus"

    @property
    def campaign_json(self) -> Path:
        return self.state / "campaign.json"

    @property
    def journal(self) -> Path:
        return self.state / "journal.jsonl"

    @property
    def ledger_json(self) -> Path:
        return self.state / "ledger.json"

    @property
    def objects(self) -> Path:
        return self.state / "objects"

    @property
    def counters(self) -> Path:
        return self.state / "counters.json"

    @property
    def identities(self) -> Path:
        return self.state / "identities.jsonl"

    @property
    def node_state(self) -> Path:
        return self.state / "node_state.json"

    @property
    def bounds_json(self) -> Path:
        return self.state / "bounds.json"

    @property
    def lock(self) -> Path:
        return self.state / "lock"

    @property
    def jobs(self) -> Path:
        return self.state / "jobs"

    @property
    def contracts(self) -> Path:
        return self.state / "contracts"

    @property
    def pack_copy(self) -> Path:
        return self.state / "pack"

    @property
    def setup(self) -> Path:
        return self.state / "setup"

    @property
    def question_md(self) -> Path:
        return self.setup / "QUESTION.md"

    @property
    def setup_draft(self) -> Path:
        return self.setup / "draft"

    def setup_candidate(self, job_id: str) -> Path:
        _check(JOB_ID_RE, job_id, "job id")
        return self.setup / "candidates" / job_id

    def job_dir(self, job_id: str) -> Path:
        _check(JOB_ID_RE, job_id, "job id")
        return self.jobs / job_id

    def job_home(self, job_id: str) -> Path:
        return self.job_dir(job_id) / "home"

    def rel(self, path: PathLike) -> str:
        resolved = (self.root / path).resolve() if not Path(path).is_absolute() else Path(path).resolve()
        if not resolved.is_relative_to(self.root):
            raise WorkspaceError(f"path leaves the workspace: {path}")
        return resolved.relative_to(self.root).as_posix()

    def abs(self, rel: PathLike) -> Path:
        if Path(rel).is_absolute():
            raise WorkspaceError(f"expected a workspace-relative path: {rel}")
        resolved = (self.root / rel).resolve()
        if not resolved.is_relative_to(self.root):
            raise WorkspaceError(f"path leaves the workspace: {rel}")
        return resolved

    def is_initialized(self) -> bool:
        return self.campaign_json.is_file()


def _check(pattern: "re.Pattern[str]", value: str, what: str) -> None:
    if not isinstance(value, str) or not pattern.fullmatch(value):
        raise WorkspaceError(f"invalid {what}: {value!r}")


def is_under(rel_path: str, rel_dir: str) -> bool:
    rel_dir = rel_dir.rstrip("/")
    return rel_path == rel_dir or rel_path.startswith(rel_dir + "/")
