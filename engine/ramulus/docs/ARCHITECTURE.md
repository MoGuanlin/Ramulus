# Architecture

## Layers

1. **Protocol (`ramulus/protocol`)**
   - Shared templates use `{{slot:name}}` placeholders. Problem slots resolve in order from the pack's `slots/<name>.md`, text derived from `pack.json` (`derive.py`), and generic defaults (`defaults/`). Campaign slots include `workspace_path`, `workspace_note`, and configured limits (`max_children`, `max_open_nodes`, `min_open_nodes` as words, plus ordinal and integer forms for `max_open_nodes`). The engine reads the fixed `review_interval` constant from `core/schema.py`. System slots (`sys_*`) load from `system_additions/`.
   - `render_protocol(pack, campaign, system=...)` renders the four workspace protocol files.
   - The rule ledger (`rules.json`, `ledger.py`) tracks every protocol constraint verbatim alongside its enforcement mechanisms.
2. **Core (`ramulus/core`)**: policy-free data formats and persistence.
   - Node cards, route-selector reports, check reports (matching `verify_tree.py` front matter), and `RESEARCH_REGISTRY.md`.
   - Content ledger and hash-chained journal.
   - Monotonic identifiers, one-time child identities, job records, and BM25 search.
3. **Engine (`ramulus/engine`)**: protocol state machine and single writer of control state. `setup.py` implements the pre-research problem-setup stage.
4. **Execution (`ramulus/execution`)**: Codex process management.
   - CLI argument construction, job home preparation, and assignment cards.
   - Per-child runners with event-stream and process-tree monitoring.
   - Headless root supervisor.
5. **Gateway (`ramulus/gateway`)**: role-gated stdio MCP server exposing per-role tools.
6. **Interfaces**: the `ramulus` CLI, read-only web dashboard, and summary report generator.

## Workspace Layout

Research artifacts follow the exact layout defined in `RESEARCH_PROMPT.md` Section 3. Engine state lives under `.ramulus/`:

```text
.ramulus/
  campaign.json        configuration (limits, models) and state: setup, init, pause, closure, held reports
  pack/                materialized copy of the pack at creation or approval (all slots resolved to files)
  setup/               present only for --question campaigns:
    QUESTION.md          original research question (fixed input)
    draft/               working draft authored by problem_setup: pack.json, slots/, NOTES.md
    candidates/JXXXX/    frozen submitted candidates with preview/ rendered protocols
  contracts/           role contracts
  journal.jsonl        append-only hash-chained event log
  ledger.json          content ledger: path -> {kind, sha256, reason}
  objects/aa/sha256    content-addressed object store used for tamper restoration
  counters.json        monotonic N/S/J counters (never rolled back)
  identities.jsonl     registry of all issued child identities (never reused)
  node_state.json      per-node stage, revisions (with external citations), repair rounds, route closures,
                       and fetch_source download records (URL, timestamp, SHA-256)
  bounds.json          accepted bounds and supporting evidence
  jobs/JXXXX/          job.json, home/ (AGENTS.md, CARD.md, temp files), logs/, gateway.jsonl
  quarantine/          unexpected files removed during integrity checks, kept for inspection
```

## Problem Setup Stage

Campaigns created with `ramulus new --question Q --baseline PATH...` begin without protocol files and with `setup.state == "drafting"` in `campaign.json`:

1. The engine copies each baseline document under `references/baseline/<name>/` and each context document under `references/context/`, writes `.ramulus/setup/QUESTION.md`, registers all of them as **fixed** in the content ledger, and queues a `setup` job.
2. `tick` may dispatch `setup` jobs prior to campaign initialization; no other job kind may run before approval. Because the workspace `AGENTS.md` does not yet exist, the child receives only the `problem_setup` role contract plus an assignment card listing the question and source documents (flagging non-Markdown inputs). It may write to `.ramulus/setup/draft/` and add transcriptions under `references/`.
3. `check_problem_pack` and `submit_problem_pack` run identical validation: the pack must load and render cleanly under campaign limits; every supplied baseline document must map 1-to-1 to a baseline entry without omissions, merges, or invented entries; every baseline directory must contain a Markdown transcription; no symlinks or unknown slot files may exist. On submission, the engine snapshots the draft to `setup/candidates/JXXXX/`, renders `preview/`, freezes both, and sets `setup.state = "review"`. Once the child exits after submitting, the setup job is marked processed automatically.
4. `ramulus approve` re-validates the candidate, writes all materialized slots to `.ramulus/pack/`, renders the four protocol files, generates `references/README.md` if the setup child did not write one, registers the protocol and all references as fixed inputs, and transitions state to `approved`. With `auto_approve` enabled, approval runs automatically after the setup child exits; if approval fails, the failure is logged and the candidate remains in `review`.
5. `ramulus revise --feedback` appends operator feedback to `campaign.json` and queues a fresh `setup` job whose card includes all prior feedback and previous candidate paths.

Until `setup.state == "approved"`, `initialize`, `ramulus root`, and all research transitions are rejected. Pre-initialization transitions skip tree validation because no tree or registry exists yet.

## Configurable Limits

`campaign.json` stores `limits.max_children` (default `6`), `limits.max_open_nodes` (default `10`), and `limits.min_open_nodes` (default `1`), defined in `ramulus/core/schema.py`. The open-node floor cannot exceed the open-node cap. `tick` dispatches work only while running jobs are strictly below `max_children`; node creation, held `N0000` reports, and `N0000` selector scheduling enforce `max_open_nodes`. Rendered protocol files reflect all three configured values, and the workspace `verify_tree.py` rejects open frontiers exceeding `max_open_nodes`.

`ramulus limits` updates limits atomically in a single transition: it refuses a node cap below the current open-node count, verifies that workspace protocol files match their rendered form, re-renders them, and updates fixed ledger entries. Lowering `max_children` allows already-running jobs to finish.

Whenever the open frontier is below `min_open_nodes`, the engine queues `N0000` selectors sequentially (Section 4.2, RP-4.2-43). The default floor of `1` coincides with the empty-frontier rule. Processing a selector report (including a root no-route report) or raising the floor schedules the next round if the frontier remains below the floor. While paused, only an empty frontier immediately receives a queued `N0000` selector; a non-empty frontier below a raised floor queues on `unpause`. At most one `N0000` selector is pending or active at any time.

## Adopting Revised Protocol Text

Protocol files are rendered as fixed inputs at campaign creation or setup approval; upgrading engine code never silently mutates an existing workspace.

- `ramulus protocol` lists protocol files differing from the current templates; `--diff` prints unified diffs.
- `ramulus protocol --adopt` is an operator-only command usable while paused. In one transition, it re-renders protocol files, runs the workspace validator, registers the updated files as fixed inputs, and appends a `protocol_adopted` journal entry recording old and new SHA-256 digests.
- Adoption also refreshes workspace role contracts. Already-started children keep their launch-time instructions and validate against the format active when dispatched; newly launched jobs receive the updated instructions. When a workspace protocol copy diverges from the current templates, home generation preserves that copy intact.
- `ramulus limits` refuses to run while protocol drift exists until revisions are adopted.

## State Transitions

Every state-mutating engine method runs inside `Engine._transition`:

1. Acquire the workspace lock (re-entrant `flock`, synchronizing MCP servers, runners, and CLI commands across processes).
2. Run an integrity audit against the content ledger: restore any fixed, frozen, or control file altered outside a transition; quarantine unexpected engine-owned files; record violations in the journal attributed to currently running jobs.
3. Validate all preconditions. `TransitionError` returns every failure reason together so agents can correct all issues in one round.
4. Apply file mutations through `Transaction`, taking a snapshot before each file's first modification.
5. Finalize and validate: render `RESEARCH_REGISTRY.md`, execute the workspace's own `exploration_tree/verify_tree.py` in-process (using `--initializing` semantics when only `N0000` exists), and regenerate `TREE.md` using the validator's renderer. Any error rolls back every file snapshot.
6. Commit the content ledger: open node cards, `TREE.md`, and `RESEARCH_REGISTRY.md` are marked **control** (modifiable only via transitions); completed node cards, submitted evidence, and reports are marked **frozen** and set read-only.
7. Append a journal entry storing the SHA-256 of the preceding line so `ramulus audit` detects tampering or truncation.

ID counters and the identity log persist outside rollback so an issued ID or child identity is never reused even if a transition fails. Pre-submission rehearsal is the lone exception: rehearsed IDs and identities are never exposed externally and are restored when the rehearsal unwinds.

**Empty Frontier During Route Selection.** Section 4.2 allows the open frontier to remain empty while an `N0000` route selection is pending (for instance, after all active routes terminate). Section 10 and `verify_tree.py` encode this exception (`pending_root_selection`). After initialization and prior to closure, an empty frontier is valid only when all three hold:

- `RESEARCH_REGISTRY.md`'s `## Pending queue` lists that selector's `route_selection/SXXXX/REPORT.md`;
- the reserved report directory exists;
- if the report has already been written, its recommendation targets `N0000`.

The engine preserves these invariants atomically: any transition that empties the frontier also queues the next `N0000` selector before rendering the registry and invoking `verify_tree.py`—even while paused (the queued selector simply waits until `unpause`). Standalone runs of `verify_tree.py` therefore pass during empty-frontier selection windows. See [Protocol Notes](PROTOCOL_NOTES.md).

## Jobs

Each job represents one bounded task executed by a fresh child identity:

| Job Kind | Role | Writable Scope | Deliverable | Submit Tool |
|---|---|---|---|---|
| `selector` | `route_selector` | `route_selection/SXXXX/` | `REPORT.md` (engine-written) | `submit_selector_report` |
| `construction` / `repair` / `salvage` | `constructor` | `artifacts/NXXXX/` (excluding `sources/`) | `CONSTRUCTION[_R{k}].md` | `fetch_source`, `submit_construction` |
| `check` | `checker` | Job home only (no workspace output dir) | `check/INDEPENDENT_CHECK[_R{k}].md` (engine-written) | `submit_check` |
| `setup` | `problem_setup` | `.ramulus/setup/draft/`, new files under `references/` | `.ramulus/setup/draft/pack.json` | `submit_problem_pack` |

Lifecycle transitions:

- `queued` -> `running`: dispatched by `tick` while active jobs are below `max_children`.
- `running` -> `exited`: child process exits.
- `exited` -> `processed`: root calls `process_job` (`setup` jobs auto-process upon exit after submission).
- `exited` -> `superseded`: `reassign_job` assigns the same work to a fresh identity.
- `running` -> `blocked`: capacity exhausted or non-retryable error; surfaced to the operator.
- `queued` -> `cancelled`: campaign closed.

`process_job` executes the protocol-mandated follow-up mechanically:

- **Selector**: re-validates the report against the current tree. For `N0000`, `EXPAND` creates a root-level node (or holds the report if `max_open_nodes` is full); a no-route report must be `TERMINATE / EXHAUSTED` and leaves `N0000` unchanged. For any other target, completes the node with the recommended decision, creates a child or replacement route, or records route termination. Releases held reports if capacity opens, and queues an `N0000` selector if the frontier is below `min_open_nodes`.
- **Construction**: records owner, evidence bundle, proposed verdict, and external citations, then queues a fresh checker.
- **Check**: on `CREDIBLE`, marks credibility and verdict, updates any improved bounds, and queues a selector for the node. On `NOT_CREDIBLE`, queues a repair job; after two failed repair rounds or when the claim must change, queues a salvage job (a failed salvage queues another salvage).

**Pre-Submission Rehearsal.** Before accepting a selector, construction, or check submission, the engine rehearses full processing—including `verify_tree.py`—and then rolls back the rehearsal. Submissions that would fail processing are rejected immediately with exact field, file, or line diagnostics so the child can fix and resubmit without persisting or freezing invalid artifacts.

<a id="selection-modes"></a>

## Selection Modes

The engine traces each node's `selector_report_path` back to the report that created it. The first node of a root-level route or a `BACKTRACK` replacement starts at route position `1`, and each subsequent `EXPAND` child increments the position by `1` (including trial nodes). Reviews do not reset the counter. Repairs, retries, reassignments, and cross-dependencies do not advance it. Nodes retain only `OPEN` and `COMPLETED` statuses.

Non-root nodes enter route selection only after passing an independent `CREDIBLE` check. The engine matches the first applicable rule below and writes `selection_mode` and `route_position` onto the selector's assignment card (both are also displayed in the dashboard):

| Mode | Trigger Condition | Selector Responsibility |
|---|---|---|
| `ROOT` | Target is `N0000`; position is `null` | Recommend one qualified root-level route, or justify a no-route `TERMINATE / EXHAUSTED` report under root-level selection rules. |
| `FOLLOW_UP` | Applied report that created the target specifies a non-null `trial_condition` | Compare the credible check's conclusions against the verbatim condition. Only `MET` (with verified material progress and a winning continuation) permits `EXPAND`; no further trial may be granted here. |
| `REVIEW` | `route_position` is a multiple of 3 | Review the entire route from position 1 and all prior reviews; separately evaluate what the last three nodes added toward the original objective, comparing continuation, ancestor backtracking, and independent root-level starts. |
| `NORMAL` | All other cases | Assess the current finding and recommend the best supported next step; backtrack or terminate early whenever warranted. |

During a `REVIEW`, the selector must identify the central obstacle at the start of the interval and state what checked results now establish under the original assumptions. `ADVANCED` requires a stronger guarantee for the original problem or a demonstrable reduction of a central obstacle (not merely replacing refuted auxiliary hypotheses, narrowing exceptional sets, or proving isolated sufficient conditions without reducing the core difficulty).

In `REVIEW` and `FOLLOW_UP` modes, selectors actively search for materially different alternatives—including independent approaches at `N0000`—and recommend `BACKTRACK` whenever a supported alternative is more promising, even after progress. When evaluating `EXHAUSTED`, only mode-eligible supported continuations count.

Reports carry `review_result` (`ADVANCED` | `STALLED`), `trial_condition`, and `trial_result` (`MET` | `NOT_MET` | `UNRESOLVED`) in their single `control_recommendations` entry, using `null` for inapplicable fields. `trial_condition` is required strictly when recommending `EXPAND` under `REVIEW` with `STALLED`, and is passed verbatim to the child's `FOLLOW_UP` selector. Under `FOLLOW_UP`, `NOT_MET` and `UNRESOLVED` forbid `EXPAND`.

The engine recomputes the expected mode from applied reports during pre-checks, submission, and application to validate every field and decision combination. Substantive mathematical judgment remains with the selector. See [selection.py](../ramulus/core/selection.py) and [contract.py](../ramulus/engine/contract.py).

## External Citations

Nodes may cite results from credible external papers without re-proof (`RESEARCH_PROMPT.md`, Section 2; see [Credible External Papers](PROTOCOL_NOTES.md#credible-external-papers)). The engine enforces provenance through three stages:

1. **`fetch_source(url, name?)`**: callable by construction, repair, and salvage children prior to submission; downloads run inside the gateway. Only `http` and `https` URLs are accepted, and every redirect target is re-validated. Loopback, private, and link-local hosts are refused by default (`sources.allow_private_hosts`). Hostnames resolving to RFC 2544 benchmark/proxy-mapped addresses (`198.18.0.0/15`) are permitted only when the request is actively routed through a configured HTTP(S) proxy and not excluded by `NO_PROXY`, so the proxy performs final resolution; literal addresses in `198.18.0.0/15` are always rejected. Download size and timeouts are bounded by `sources.max_bytes` and `sources.timeout_seconds` in `campaign.json`. In a single transition, the file is saved to `artifacts/NXXXX/sources/NN-<name>.<ext>`, recorded in `node_state.json` under `downloads` (`{path, url, final_url, content_type, bytes, sha256, retrieved_at, job, identity}`), and frozen. Duplicate SHA-256 downloads return the existing copy. `artifacts/*/sources/*` is engine-owned; files placed there manually by children are quarantined on the next transition.
2. **`submit_construction(..., external_sources=[...])`**: each entry specifies `copy_path` (an unmodified copy downloaded for this node via `fetch_source`), `transcription_path` (a non-empty `.md` file under `artifacts/NXXXX/` outside `check/` and `sources/`), `reference` (`authors`, `title`, `venue`, `year`, `locator`), `venue_kind` (`journal`, `conference`, or `textbook`), and `cited_results`. The engine assigns IDs `E1`, `E2`, ..., writes `sources/CITATIONS.md` (`CITATIONS_R{k}.md` for revision `k`), and freezes the citation list, copies, and transcriptions together.
3. **Check cards and `submit_check(..., source_checks=[...])`**: the check card lists all cited sources and audit requirements. `source_checks` must include exactly one `{source_id, verdict: VERIFIED | REJECTED, note}` per cited source. Any `REJECTED` verdict prohibits `CREDIBLE`. Results are rendered into both the check report and the node card's obligation checklist.

Although children may browse the web directly, only copies downloaded through `fetch_source` can be cited so checkers can verify provenance via recorded URLs, timestamps, and digests. Because the gateway runs outside the child sandbox, `fetch_source` inherits only proxy and CA certificate environment variables explicitly listed in `mcp_servers.ramulus.env_vars`.

<a id="children-in-codex"></a>

## Children in Codex

At dispatch time, `tick` builds a dedicated job home from the committed workspace state:

- `AGENTS.md`: begins with the role contract, card path, and problem context, followed by verbatim protocol excerpts filtered to the role (and selection mode for selectors), preserving original section numbers. Constructors and checkers receive complete Sections 1, 2, and 7 without root-only clauses. Because workspace `AGENTS.md` child rules are restatements tracked in the rule ledger, they are not duplicated. Codex loads the job home's `AGENTS.md` directly so children do not need to open workspace protocol copies. `problem_setup` runs before a protocol exists and receives only its role contract.
- `CARD.md`: the assignment card specifying the node, direction, route content, sources, unique output path, writable paths, required reading, submit tool, and explicit prohibition on creating agents or descendants.

Construction, repair, and salvage share the same source and cross-dependency listing; repair and salvage also list previous revisions and checker objections. Check cards present current evidence, check targets, and direct citations before the constructor's proposed verdict and strictly earlier check reports (`revision < current`). Problem-setup revision feedback appears ahead of the research question.

Each child runner (`python -m ramulus.execution.runner`) double-forks to prevent zombie accumulation during long runs and launches:

```text
codex exec -C <home> --json -o <last> \
  -c approval_policy="never" -c sandbox_mode="workspace-write" \
  -c sandbox_workspace_write.writable_roots=[<output dirs>] -c sandbox_workspace_write.network_access=true \
  -c web_search="live" -c project_root_markers=[] --disable multi_agent --disable multi_agent_v2 \
  -c mcp_servers.ramulus.command=<python> -c mcp_servers.ramulus.args=["-m","ramulus.gateway"] \
  -c mcp_servers.ramulus.env={RAMULUS_ROLE=..., RAMULUS_JOB=..., RAMULUS_JOB_TOKEN=..., ...} \
  -c mcp_servers.ramulus.env_vars=["HTTPS_PROXY", ...] \
  -c mcp_servers.ramulus.default_tools_approval_mode="approve" [-m <model>] "<kickoff>"
```

- `project_root_markers=[]` ensures Codex loads only the job home's `AGENTS.md` (verified by `ramulus doctor`).
- Because Section 4.1 permits child web research, children get live web search and default shell network access (`codex.child_network_access`, toggled off by `ramulus new --no-child-network`). The root shell has no network access.
- All policy settings pass via `-c` overrides because `codex exec resume` does not accept `-C`, `--sandbox`, or `--add-dir`, ensuring resumed sessions obey identical constraints.
- Ramulus MCP tools are pre-approved so `approval_policy="never"` does not cancel valid tool calls.

While a child runs, the runner:

- streams JSON events, recording the session ID on `thread.started` and detecting any subagent-spawn events;
- monitors the process tree for unexpected `codex` processes spawned beneath non-Codex descendants;
- terminates children that remain active past the post-submission grace period.

On exit, the runner handles outcomes as follows:

- **Capacity error**: waits with exponential backoff and resumes the same session with the same model (`codex exec resume <session>`). After `capacity.max_attempts`, transitions the job to `blocked`.
- **Non-retryable error** (authentication, configuration, etc.): transitions the job to `blocked`.
- **Turn ended without submission**: resumes the same child up to `runner.max_continuations` times instructing it to complete and submit; thereafter returns control to the root for reassignment to a fresh child.
- **Subagent-spawn attempt**: terminates the child and records a violation.

## Root Coordinator

`ramulus root` launches Codex bound to the `root` MCP role:

- read-only sandbox with native multi-agent features disabled;
- root role contract passed as developer instructions;
- kickoff prompt instructing execution of `RESEARCH_PROMPT.md` from persisted workspace files.

The root receives coordination tools (`initialize_campaign`, `resume`, `await_events`, `process_job`, `launch_selector`, `reassign_job`, `record_bound`, `set_next_action`, `close_campaign`, `checkpoint`) plus read tools. It has no tools to write nodes, reports, or artifacts directly or to stop child jobs.

In `--headless` mode, a supervisor runs `codex exec` and resumes the same root session with the same model whenever a turn finishes while the campaign remains active.

## Gateway

The gateway is a zero-dependency stdio JSON-RPC 2.0 MCP server implementing `initialize`, `ping`, `tools/list`, and `tools/call`.

- Role and job identity are bound strictly via server environment variables and cannot be overridden by tool arguments.
- Any unknown role or mismatch between job ID, token, role, and the persisted job record falls back to read-only `observer` tools.
- Failed tool calls return `isError: true` with the full list of engine validation errors.
- Every child gateway call is logged to `jobs/JXXXX/gateway.jsonl`.
