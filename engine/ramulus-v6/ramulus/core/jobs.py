"""Job records: one bounded task executed by one fresh child."""

from __future__ import annotations

import secrets
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, List, Optional

from .schema import JOB_PENDING_STATES, JOB_ROLES, JOB_RUNNING, JOB_STATES
from .util import read_json, utc_now, write_json
from .workspace import Workspace


@dataclass
class Job:
    job_id: str
    kind: str
    identity: str
    target: str
    created_at: str
    state: str = "queued"
    selector_id: Optional[str] = None
    revision: Optional[int] = None
    deliverable: Optional[str] = None
    writable: List[str] = field(default_factory=list)
    reason: str = ""
    token: str = field(default_factory=lambda: secrets.token_hex(16))
    supersedes: Optional[str] = None
    superseded_by: Optional[str] = None
    model: Optional[str] = None
    effort: Optional[str] = None
    runner_pid: Optional[int] = None
    codex_pid: Optional[int] = None
    session_id: Optional[str] = None
    launched_at: Optional[str] = None
    ended_at: Optional[str] = None
    outcome: Optional[str] = None
    attempts: List[Dict[str, Any]] = field(default_factory=list)
    retry_after: Optional[float] = None
    submission: Optional[Dict[str, Any]] = None
    submitted_at: Optional[str] = None
    processed_at: Optional[str] = None
    result: Optional[Dict[str, Any]] = None
    violations: List[Dict[str, Any]] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    selection_mode: Optional[str] = None
    route_position: Optional[int] = None

    @property
    def role(self) -> str:
        return JOB_ROLES[self.kind]

    @property
    def is_active(self) -> bool:
        return self.state == JOB_RUNNING

    @property
    def is_pending(self) -> bool:
        return self.state in JOB_PENDING_STATES

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "Job":
        known = {k: data[k] for k in cls.__dataclass_fields__ if k in data}
        return cls(**known)


class JobStore:
    def __init__(self, ws: Workspace):
        self.ws = ws

    def path(self, job_id: str):
        return self.ws.job_dir(job_id) / "job.json"

    def save(self, job: Job) -> None:
        if job.state not in JOB_STATES:
            raise ValueError(f"invalid job state {job.state}")
        write_json(self.path(job.job_id), job.to_dict())

    def load(self, job_id: str) -> Job:
        data = read_json(self.path(job_id))
        if data is None:
            raise KeyError(f"no such job {job_id}")
        return Job.from_dict(data)

    def exists(self, job_id: str) -> bool:
        return self.path(job_id).is_file()

    def all(self) -> List[Job]:
        if not self.ws.jobs.is_dir():
            return []
        jobs = []
        for path in sorted(self.ws.jobs.glob("J*/job.json")):
            jobs.append(Job.from_dict(read_json(path)))
        return jobs

    def pending(self) -> List[Job]:
        return [job for job in self.all() if job.is_pending]

    def active(self) -> List[Job]:
        return [job for job in self.all() if job.is_active]


def new_job(job_id: str, kind: str, identity: str, target: str, **kwargs: Any) -> Job:
    return Job(job_id=job_id, kind=kind, identity=identity, target=target,
               created_at=utc_now(), **kwargs)
