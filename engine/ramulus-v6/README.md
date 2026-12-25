<div align="center">

# Ramulus

**A protocol-enforcing research tree engine that orchestrates multiple Codex agents as a coordinated system.**

*ramulus* (Latin): small branch, twig

![Python](https://img.shields.io/badge/python-%E2%89%A5%203.10-3776AB?logo=python&logoColor=white)
![Runtime Dependencies](https://img.shields.io/badge/runtime%20dependencies-none-2ea44f)
![Agents](https://img.shields.io/badge/agents-Codex%20CLI-111111)
![Protocol Rules](https://img.shields.io/badge/protocol%20rules-510%20ledgered-7b3fe4)
![License](https://img.shields.io/badge/license-Apache--2.0-blue)

[Quickstart](#quickstart) · [How It Works](#how-it-works) · [Implementation](#implementation) · [Problem Packs](#problem-packs) · [Documentation](#documentation)

</div>

---

Ramulus turns a prompt-defined multi-agent research workflow into an executable **system**. A root coordinator and freshly spawned child agents per task (route selectors, constructors, and independent checkers) advance bounded, falsifiable research investigations across an *exploration tree* toward a shared research objective.

The protocol still defines the research methodology, while the engine enforces its rules: every write to the exploration tree, research registry, or reports is validated and applied as an atomic state transition that either succeeds completely or rolls back cleanly. Agents interact with this state strictly through role-gated MCP tools.

The workflow is problem-independent. Supply a **research question and baseline literature**, and a `problem_setup` agent transcribes the documents and drafts the problem-specific protocol text (a *problem pack*) for review and approval before research begins. The repository also includes a reference problem pack: determining whether the exact three-dimensional Euclidean minimum spanning tree can be computed in $O(n\,\mathrm{polylog}\,n)$ expected real-RAM time, or proving an unconditional lower bound.

## Key Features

| | Feature | Description |
|---|---|---|
| 🔒 | **Single Writer** | Node cards, `TREE.md`, `RESEARCH_REGISTRY.md`, and reports are written exclusively by the engine. The root agent's shell is read-only, and each child agent can write only to its assigned output directory. |
| ⚖️ | **Transactional State Transitions** | Every state mutation acquires the workspace lock, checks protocol preconditions, writes through a snapshot-backed transaction, and runs the workspace's own `verify_tree.py`. On any error, all files roll back together. |
| 🪄 | **Problem-to-Protocol Setup** | `ramulus new --question ... --baseline ...` launches a `problem_setup` child agent to transcribe source documents and draft a problem pack. Operators review, request revisions, and approve the pack to render and lock the protocol. |
| 🧭 | **Configurable, Enforced Limits** | Configure the maximum active child agents and open frontier nodes per campaign (defaults: 6 and 10) via `--max-children`, `--max-open-nodes`, or `ramulus limits`, plus an open-frontier floor via `--min-open-nodes` (default: 1). When the frontier drops below the floor, the root dispatches `N0000` selectors sequentially. Repair-to-salvage after two failed repair rounds remains fixed. Excess work queues FIFO. |
| 🆕 | **Fresh Child Identity per Task** | Each bounded task receives a new identity (`/root/<kind>_JXXXX`, e.g., `/root/repair_J0006`) running in an isolated `codex exec` process and job home. Identities are never reused. |
| 🚫 | **No Nested Subagent Spawning** | Native Codex multi-agent features are disabled. The runner monitors each child's event stream and process tree and terminates any child that attempts to spawn another agent. |
| 🧾 | **Engine-Rendered Reports** | Route selectors and checkers submit structured payloads via MCP. The engine validates each payload against the live tree and renders canonical `REPORT.md` and check reports. |
| 🧭 | **Periodic Route Review** | Every 3rd, 6th, 9th, ... credible node along a route triggers a full-route review evaluating recent progress against the original objective. If stalled, expansion is restricted to a single prespecified trial. See [Selection Modes](docs/ARCHITECTURE.md#selection-modes). |
| 🎭 | **Pre-Submission Rehearsal** | Before accepting a submission, the engine rehearses full processing—including `verify_tree.py`—and then discards the rehearsal state. Invalid submissions immediately return field-, file-, or line-specific errors for correction without freezing broken state. |
| 📄 | **Verified External Citations** | Nodes may cite peer-reviewed papers or standard textbooks directly without re-proof. `fetch_source` downloads the file into `artifacts/NXXXX/sources/`, records its URL and SHA-256 digest, and freezes the copy. Constructors supply a Markdown transcription and full reference; independent checkers audit every citation, and any rejected source mandates `NOT_CREDIBLE`. |
| 🔁 | **Repair and Salvage Lifecycle** | A `NOT_CREDIBLE` check assigns a fresh repair child (`CONSTRUCTION_R2.md`, `_R3`, ...). After two failed repair rounds—or when the claim itself must change—control transitions to a fresh salvage child. |
| 🧱 | **Content Ledger** | Fixed inputs, frozen evidence, and control files are hashed in a content ledger. Out-of-band edits are restored on the next transition; unexpected engine-owned files are quarantined and journaled against active jobs. |
| ⛓️ | **Hash-Chained Journal** | Every transition appends a journal entry linked to the previous line's SHA-256. `ramulus audit` detects modification or truncation. |
| ⏳ | **Capacity-Aware Retries** | On transient model capacity errors, the runner backs off and resumes the **same session** with the **same model** (no model-downgrade fallback). Persistently blocked jobs are surfaced to operators without polluting research state. |
| 📚 | **Rule Ledger** | All 510 constraints from the protocol are tracked verbatim in `rules.json` with their tier (`code`, `permission`, or `prompt`) and enforcement mechanisms (`ramulus rules`). |
| 🖥️ | **Operator Interfaces** | Includes `ramulus status`, a read-only web dashboard, readable campaign reports, workspace BM25 search, and a headless root supervisor. |
| 📦 | **Zero Runtime Dependencies** | Built entirely on the Python >= 3.10 standard library, including the stdio MCP server. |

## Quickstart

Requires Python >= 3.10 and an installed, authenticated Codex CLI with model access. From the `engine/ramulus-v6` root:

```bash
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -e .
ramulus doctor

# 1. Supply a research question and baseline literature (PDF, LaTeX, Markdown, etc.)
ramulus new ~/campaigns/collatz --question question.md \
    --baseline papers/lagarias_survey.pdf --baseline papers/simons_m_cycles.pdf \
    --context notes/background.md --max-children 4 --max-open-nodes 8

# 2. Once the problem_setup child submits its draft, review and approve
ramulus review ~/campaigns/collatz
ramulus approve ~/campaigns/collatz

# 3. Run the coordinator interactively or headlessly
ramulus root ~/campaigns/collatz               # interactive Codex root session
ramulus root ~/campaigns/collatz --headless    # headless supervisor until closure or pause

# Inspect live state from another terminal (default: http://127.0.0.1:8765)
ramulus dashboard ~/campaigns/collatz
```

`ramulus doctor` checks the Codex binary, configuration compatibility, `AGENTS.md` isolation, and sandbox write confinement. If a drafted pack needs adjustments, run `ramulus revise ~/campaigns/collatz --feedback "Split the closure criterion into two statements"` to dispatch a fresh setup child, then review and approve again. Pass `--auto-approve` to `ramulus new` to approve automatically once validation succeeds. Adjust limits later with `ramulus limits <workspace> --max-children N --min-open-nodes M`; the protocol files re-render accordingly.

By default, child agents have shell network access to support web research permitted by Section 4.1. Pass `--no-child-network` at creation time to disable shell network access while retaining the Codex web-search tool.

To start from an existing problem pack and skip the setup review stage:

```bash
ramulus new ~/campaigns/emst --pack problems/three_dim_emst \
    --references /path/to/references
ramulus root ~/campaigns/emst
```

Replace `/path/to/references` with a directory containing `README.md`, Markdown transcriptions under `baseline/`, and optional background documents under `context/`. The repository does not bundle third-party paper texts; see the [Usage Guide](docs/USAGE.md) for the expected directory names.

By default, every role uses the model configured in Codex. Override models or reasoning efforts per role (`root`, `route_selector`, `constructor`, `checker`, `problem_setup`) at campaign creation using repeatable `--model role=model_id` and `--effort role=level` flags supported by your Codex installation.

On first launch, the root initializes the campaign (`N0000`, `TREE.md`, `RESEARCH_REGISTRY.md`) and queues the first route selector. Run `ramulus init` to perform initialization without starting an interactive Codex session.

For full installation, literature preparation, execution, and recovery instructions, see the **[Usage Guide](docs/USAGE.md)**.

### Inspecting Progress

The validator regenerates the exploration tree (`exploration_tree/TREE.md`) after every transition:

```markdown
- [N0000](nodes/N0000.md) — COMPLETED / EXPAND / focus=SHARED / PROVED / CREDIBLE; problem_contract
  - [N0001](nodes/N0001.md) — COMPLETED / EXPAND / focus=UPPER / PROVED / CREDIBLE; dual_tree_bcp
    - [N0002](nodes/N0002.md) — OPEN / None / focus=UPPER / REFUTED / NOT_CREDIBLE; shallow_cuttings
```

`ramulus status ~/campaigns/emst` summarizes accepted bounds, concurrency slots, the open frontier, and pending assignments:

```text
Three-dimensional Euclidean MST near-linear-time research [three_dim_emst]: ACTIVE
  L = 1  (the trivial Omega(n) output size; exploration_tree/nodes/N0000.md)
  U = 4/3  (the O(n^{4/3}) expected time of the two baseline EMST algorithms; references/baseline/...)
Children active: 1/6; open nodes: 1/10
  N0002: OPEN, NOT_CREDIBLE, REFUTED -> repair revision (J0006 running)
Pending assignments:
  J0006 /root/repair_J0006: repair of N0002 rev 2 [running] -> artifacts/N0002/CONSTRUCTION_R2.md
```

### CLI Reference

Most commands take a campaign workspace path as their first positional argument (e.g., `ramulus status ~/campaigns/emst`). Run `ramulus <command> --help` for full option details.

| Category | Commands |
|---|---|
| Setup | `new (--question Q --baseline PATH... \| --pack P)`, `review`, `approve`, `revise --feedback F`, `limits`, `init`, `doctor`, `render --pack P --out DIR [--parity]` |
| Run | `root [--headless]`, `tick`, `daemon` |
| Inspect | `status`, `jobs [--all]`, `job J`, `journal`, `audit`, `report`, `search QUERY`, `dashboard`, `rules [--id RULE]` |
| Operator-Only | `approve`, `revise`, `limits`, `protocol [--diff \| --adopt]` (adopt approved protocol updates while paused), `pause`, `unpause`, `stop J`, `retry J` (retry a capacity-blocked job with the same model) |
| Recovery | `resume`, `reassign J --reason ...`, `process J`, `checkpoint` |
| Integration | `mcp [--role observer]`: run the stdio MCP gateway |

Because the protocol reserves pausing, stopping jobs, and retrying blocked jobs for the human operator, those operations exist solely as CLI commands and are not exposed as root MCP tools.

## How It Works

### Roles and Architecture

```mermaid
flowchart LR
    U(["Operator"]) -- "ramulus CLI" --> E
    R["Root Coordinator<br/>codex · read-only sandbox"] -- "MCP · root tools" --> G
    subgraph CH ["Fresh Child per Task · up to max-children concurrent"]
        S["Route Selector (route_selector)"]
        C["Constructor (constructor)"]
        K["Checker (checker)"]
    end
    S -- "submit_selector_report" --> G
    C -- "submit_construction" --> G
    K -- "submit_check" --> G
    G["Gateway<br/>role-gated MCP server"] --> E["Engine<br/>single writer of control state"]
    E -- "state transitions" --> W[("Workspace<br/>nodes · TREE.md · registry<br/>artifacts · reports")]
    E -- "one codex exec per job" --> CH
```

The root agent performs no mathematical work. It records and applies selector recommendations, dispatches work, and processes completed jobs. Each child agent completes one bounded assignment, writes outputs strictly under its assigned path, and reports back through its role-specific submit tool.

### Problem Setup Workflow

```mermaid
flowchart LR
    Q(["Research Question &<br/>Baseline Literature"]) --> N["ramulus new"]
    N --> P["problem_setup Child<br/>transcribe documents<br/>draft pack.json & NOTES.md"]
    P -- "check_problem_pack<br/>submit_problem_pack" --> V["Engine Validation<br/>freeze candidate<br/>render protocol preview"]
    V --> R{"ramulus review"}
    R -- "revise --feedback" --> P2["Fresh problem_setup Child"]
    P2 --> V
    R -- "approve" --> A["Render Protocol<br/>register question, references,<br/>and protocol as fixed inputs"]
    A --> I["ramulus root<br/>begin research"]
```

The setup child can write only to its draft directory and new transcription files under `references/`; the original supplied documents are registered as fixed inputs at campaign creation. The engine rejects drafts that omit, merge, or invent baseline documents, lack Markdown transcriptions, or fail to render. No research transition—including `initialize` and `ramulus root`—is permitted until the pack is approved.

### Research Cycle

```mermaid
flowchart TD
    A["Route Selector targeting N0000<br/>proposes a root-level route"] --> B["Node NXXXX · OPEN"]
    B --> C["Constructor<br/>artifacts/NXXXX/CONSTRUCTION.md"]
    C --> D{"Independent Check<br/>refutation-first"}
    D -- "NOT_CREDIBLE" --> E["Fresh Repair Child<br/>CONSTRUCTION_R2, R3 · then Salvage"]
    E --> D
    D -- "CREDIBLE" --> F{"Route Selector for NXXXX"}
    F -- "EXPAND" --> G["One Child Route"]
    F -- "BACKTRACK" --> H["One Replacement Route under Ancestor"]
    F -- "TERMINATE" --> I["Close Route"]
    G --> B
    H --> B
    I -. "open frontier empty" .-> A
```

- Every control decision (`EXPAND`, `TERMINATE`, `BACKTRACK`) originates from a fresh route selector report scoped to a single node.
- `TERMINATE` closes the route up through ancestors to just below the nearest ancestor that still has other open work, recording one ground: `REFUTED`, `DOMINATED`, or `EXHAUSTED`.
- A selector targeting `N0000` recommends `EXPAND` with the most promising root-level route that has a closure path and support for its next proposition. If no candidate qualifies, it submits `TERMINATE` with `EXHAUSTED` (closing no node), covering open closure paths from completed work, standalone milestone targets, literature directions, and unrefuted directions from earlier reports, along with per-candidate support attempts and missing links.
- Whenever a transition empties the open frontier, the engine queues the next `N0000` selector in the same transition. The validator allows an empty frontier only while such a root selection is pending.
- Whenever the open frontier falls below the configured floor (`--min-open-nodes`, default `1`), the engine likewise queues `N0000` selectors sequentially; a no-route report ends only that selection round.
- A campaign closes only when a node carrying the pack's closure `claim_key` reaches `COMPLETED + PROVED + CREDIBLE`. A `TERMINATE` decision never ends the campaign.

## Implementation

### Layers

| Layer | Package | Responsibility |
|---|---|---|
| **Protocol** | `ramulus/protocol` | Generic `{{slot:...}}` templates, problem packs, rendering, and the rule ledger (`rules.json`). |
| **Core** | `ramulus/core` | Policy-free formats and storage: node cards, selector and check reports, registry, content ledger, hash-chained journal, identifiers, job records, and BM25 search. |
| **Engine** | `ramulus/engine` | Protocol state machine: atomic transitions, contract validation, node-card rendering, scheduling, repair/salvage, and problem setup. Single writer of control state. |
| **Execution** | `ramulus/execution` | Codex CLI builder, job homes and cards, per-child runners, event/process watchdogs, and headless root supervisor. |
| **Gateway** | `ramulus/gateway` | Stdio JSON-RPC 2.0 MCP server. Role and job bindings come from server environment variables; invalid credentials fall back to read-only `observer` tools. |
| **Interfaces** | `cli.py`, `dashboard.py`, `report.py` | CLI, read-only web dashboard, and summary report generator. |

### Anatomy of a State Transition

```mermaid
sequenceDiagram
    autonumber
    participant A as Agent
    participant G as Gateway
    participant E as Engine
    participant W as Workspace
    A->>G: tools/call (e.g., submit_check)
    G->>E: verify role and job token
    E->>E: acquire lock, integrity audit, check preconditions
    E->>W: write via Transaction (snapshots taken first)
    E->>E: pre-submission rehearsal & verify_tree.py, then undo rehearsal
    E->>W: render registry, run verify_tree.py, render TREE.md
    alt any error
        E->>W: restore all snapshots
        E-->>A: isError with full list of reasons
    else validation passes
        E->>W: commit ledger, freeze evidence, append journal entry
        E-->>A: return result
    end
```

### Roles and Tools

| Role | Sandbox Write Scope | MCP Tools |
|---|---|---|
| `root` | Read-only | Read tools plus `initialize_campaign`, `resume`, `await_events`, `process_job`, `launch_selector`, `reassign_job`, `record_bound`, `set_next_action`, `close_campaign`, `checkpoint` |
| `route_selector` | `route_selection/SXXXX/` | Read tools, `my_assignment`, `check_selector_report`, `submit_selector_report` |
| `constructor` | `artifacts/NXXXX/` (`sources/` is engine-owned) | Read tools, `my_assignment`, `fetch_source`, `submit_construction` |
| `checker` | Job home only | Read tools, `my_assignment`, `submit_check` |
| `problem_setup` | `.ramulus/setup/draft/` and new files under `references/` | Read tools, `my_assignment`, `check_problem_pack`, `submit_problem_pack` |
| `observer` | N/A | Read tools: `campaign_status`, `read_node`, `next_actions`, `audit`, `search_workspace` |

No role has a tool to write node cards directly, and no agent has a tool to stop child jobs.

### Job Lifecycle

```mermaid
stateDiagram-v2
    [*] --> queued
    queued --> running: tick when a slot is free
    queued --> cancelled: campaign closed
    running --> exited: child process exits
    running --> blocked: capacity exhausted or non-retryable error
    exited --> processed: process_job
    exited --> superseded: reassign_job to a fresh child
    processed --> [*]
```

Each child runs with a command equivalent to the following (simplified; see [Children in Codex](docs/ARCHITECTURE.md#children-in-codex) for full details):

```text
codex exec -C <job home> --json -o <last message>
  -c approval_policy="never" -c sandbox_mode="workspace-write"
  -c sandbox_workspace_write.writable_roots=[<its output dirs>]
  -c project_root_markers=[] --disable multi_agent --disable multi_agent_v2
  -c mcp_servers.ramulus.command=<python> -c mcp_servers.ramulus.args=["-m","ramulus.gateway"]
  -c mcp_servers.ramulus.env={RAMULUS_ROLE=..., RAMULUS_JOB=..., RAMULUS_JOB_TOKEN=...}
  [-m <model>] "<kickoff>"
```

Each job home contains `AGENTS.md` (the role contract plus verbatim protocol excerpts filtered to that role and selection mode; `problem_setup` receives its role contract before a protocol exists) and `CARD.md`. Filtering preserves applicable protocol blocks verbatim while omitting root-only and other-role rules, making the job home's `AGENTS.md` self-contained so children need not open workspace protocol copies. `CARD.md` specifies the target node, route content, sources, unique output path, required reading, submit tool, and explicit no-subagents rule.

## Protocol Parity

Ramulus preserves the constraints of the protocol in three ways:

1. **Template-driven rendering.** `RESEARCH_PROMPT.md`, `AGENTS.md`, `route_selection/README.md`, and `exploration_tree/verify_tree.py` are rendered from shared templates plus problem-pack slots.
2. **Additive-only system insertions.** Engine mode inserts brief operational text explaining tool interfaces and machine-readable fields for content the protocol already requires. `ramulus render --parity` renders the protocol without these insertions.
3. **Protocol-aligned validator.** `verify_tree.py` enforces all Section 6 node fields (20 fields), Section 7 check front matter, selector contract rules, Section 10 rejection criteria, and the Section 4.2 empty-frontier exception. It contains no problem-specific logic—only the direction labels, closure key, and open-node cap from the pack and campaign limits.

```bash
ramulus rules                 # summarize coverage by tier and enforcement mechanism
ramulus rules --id RP-10-15   # inspect a rule's verbatim quote, tier, and enforcement
```

The 211 prompt-tier rules cover substantive judgments intentionally delegated to agents—such as whether a closure link is convincing or whether scouting is thorough. The engine checks that reports *record* every required element without substituting for mathematical judgment.

## Problem Packs

Problem-specific details live in a *problem pack*. Either let `problem_setup` draft one automatically or write a minimal `pack.json` manually:

```json
{
  "title": "Collatz cycles",
  "objective": "Determine whether the Collatz map admits any nontrivial cycle.",
  "closure_statements": [
    {"id": "no_cycle", "summary": "Prove that no nontrivial cycle exists."},
    {"id": "cycle", "summary": "Exhibit an explicit nontrivial cycle with a complete proof."}
  ],
  "baseline": [{"key": "SURVEY", "summary": "Known lower bounds on the length of a nontrivial cycle."}]
}
```

Each slot resolves in order: handwritten `slots/<name>.md`, derived text from `pack.json` fields, and finally the generic default. Optional fields specify definitions, scope rules, research directions, numeric bounds, and known implications.

```bash
cp -r problems/_skeleton problems/my_problem     # fill in minimal pack.json
ramulus render --pack problems/my_problem --out /tmp/preview
ramulus new ~/campaigns/mine --pack problems/my_problem --references ~/papers/mine
```

`ramulus new` rejects inconsistent packs (such as handwritten slots whose direction labels conflict with `pack.json`). Each workspace stores a fully materialized copy of its pack so future changes to defaults never alter an active campaign. See the [Problem Pack Guide](problems/README.md) for all keys and slots.

## Security Model

Ramulus is designed for **cooperative-agent fault isolation**—preventing process drift, accidental edits, and malformed state from cooperative but fallible agents, while ensuring crash-safe recovery.

- Role-gated MCP tools reject out-of-role calls.
- Preconditions and `verify_tree.py` reject invalid transitions with atomic rollback.
- OS-enforced sandboxing confines shell writes on supported hosts (checked by `ramulus doctor`).
- The content ledger detects and restores out-of-band modifications to protected files.
- The hash-chained journal makes tampering or truncation detectable via `ramulus audit`.

On hosts that do not enforce OS-level sandboxing, Ramulus does not provide adversarial containment against intentionally malicious shell execution. See [Security and Threat Model](docs/SECURITY.md) for a layer-by-layer breakdown of trust boundaries.

## Repository Structure

```text
ramulus/
  protocol/    templates, system additions, default slots, pack loading & derivation, rendering, rule ledger
  core/        workspace layout, node & report formats, content ledger, journal, IDs, jobs, BM25 search
  engine/      state transitions, contract validation, cards, scheduling, problem setup stage
  execution/   Codex CLI builder, job homes & cards, runners, watchdogs, headless root supervisor
  gateway/     role-gated stdio MCP server
  contracts/   role contracts: root, route_selector, constructor, checker, problem_setup
  cli.py · dashboard.py · report.py
problems/
  three_dim_emst/   reference problem pack
  _skeleton/        minimal starter pack.json
docs/               usage, architecture, security, protocol notes
```

## Documentation

- [Usage Guide](docs/USAGE.md): installation, literature preparation, campaign creation, execution, inspection, pausing, and recovery.
- [Architecture](docs/ARCHITECTURE.md): state transitions, workspace layout, jobs, selection modes, runners, root coordinator, and gateway.
- [Security and Threat Model](docs/SECURITY.md): trust boundaries and defense-in-depth layers.
- [Protocol Notes](docs/PROTOCOL_NOTES.md): system insertions, route selection, empty-frontier exception, and validation scope.
- [Problem Pack Guide](problems/README.md): authoring and validating problem packs.

## License

Released under the [Apache License 2.0](LICENSE).
