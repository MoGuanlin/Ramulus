"""Protocol vocabulary and structural constants (``RESEARCH_PROMPT.md`` Sections 4-7)."""

from __future__ import annotations

DEFAULT_MAX_CHILDREN = 6
DEFAULT_MAX_OPEN_NODES = 10
DEFAULT_MIN_OPEN_NODES = 1
MAX_FAILED_REPAIR_ROUNDS = 2
REVIEW_INTERVAL = 3
SELECTION_MODES = ("ROOT", "FOLLOW_UP", "REVIEW", "NORMAL")
REVIEW_FIELDS = ("review_result", "trial_condition", "trial_result")
REVIEW_RESULTS = ("ADVANCED", "STALLED")
TRIAL_RESULTS = ("MET", "NOT_MET", "UNRESOLVED")
NODE_BODY_WORDS = 800
REGISTRY_WORDS = 2000

STATUSES = ("OPEN", "COMPLETED")
DECISIONS = ("EXPAND", "TERMINATE", "BACKTRACK")
TERMINATION_KINDS = ("REFUTED", "DOMINATED", "EXHAUSTED")
VERDICTS = ("PROVED", "REFUTED", "UNRESOLVED")
CREDIBILITY = ("CREDIBLE", "NOT_CREDIBLE")
CHECK_RECOMMENDATIONS = ("CREDIBLE", "NOT_CREDIBLE")

NODE_FIELDS = (
    "node_id", "parent_id", "cross_dependencies", "status", "decision",
    "backtrack_to", "termination_kind", "route_key", "claim_key",
    "research_direction", "owner", "created_at_utc", "completed_at_utc",
    "mathematical_verdict", "credibility", "evidence_paths",
    "independent_check_paths", "check_owner", "selector_report_path",
    "control_selector_report_path",
)

SECTION_HEADINGS = (
    "Inherited facts",
    "Precise bounded claim",
    "Structural distinction from siblings",
    "Required sources and evidence paths",
    "Acceptance criterion",
    "Rejection criterion",
    "Global integration interface",
    "Independent check targets",
    "Evidence bundle",
    "Result and obligation checklist",
    "Retained and discarded assumptions",
    "Control decision and justification",
    "Untried alternatives or child claims",
)

JOB_ROLES = {
    "selector": "route_selector",
    "construction": "constructor",
    "repair": "constructor",
    "salvage": "constructor",
    "check": "checker",
    "setup": "problem_setup",
}
CONSTRUCTION_KINDS = ("construction", "repair", "salvage")

JOB_QUEUED = "queued"
JOB_RUNNING = "running"
JOB_EXITED = "exited"
JOB_PROCESSED = "processed"
JOB_SUPERSEDED = "superseded"
JOB_CANCELLED = "cancelled"
JOB_BLOCKED = "blocked"
JOB_STATES = (JOB_QUEUED, JOB_RUNNING, JOB_EXITED, JOB_PROCESSED,
              JOB_SUPERSEDED, JOB_CANCELLED, JOB_BLOCKED)
JOB_PENDING_STATES = (JOB_QUEUED, JOB_RUNNING, JOB_EXITED, JOB_BLOCKED)
