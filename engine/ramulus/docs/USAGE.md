# Usage Guide

Ramulus orchestrates long-running research campaigns across specialized Codex agents: a root coordinator schedules work, route selectors propose bounded research directions, constructors attempt proofs or algorithmic constructions, and independent checkers perform refutation-first verification. All state, evidence, and reports persist in a self-contained workspace that can be inspected, paused, and resumed at any time.

In this guide, *closure* refers to satisfying one of the campaign-completion criteria defined in the problem pack. The bundled reference pack studies the complexity of computing exact three-dimensional Euclidean minimum spanning trees; you can replace it with any research problem.

## 1. Installation and Environment Check

Prerequisites: Python >= 3.10, Git, and an installed, authenticated Codex CLI with working model access. Ramulus has no third-party runtime dependencies.

From the `engine/ramulus` directory:

```bash
python3 --version
codex --version
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -e .
ramulus --help
ramulus doctor
```

In new shells, reactivate the virtual environment with `source .venv/bin/activate`. `ramulus doctor` checks the Codex executable, subagent configuration compatibility, `AGENTS.md` isolation, and sandbox write confinement. If `codex` is not on `PATH`, pass `--codex-bin /path/to/codex` when creating a campaign or set `RAMULUS_CODEX_BIN`.

## 2. Creating a Campaign from a Research Question and Documents

Ramulus can automatically draft a problem pack directly from a research statement and raw reference files—no manual slot authoring or pre-transcription required. Put your question in `question.md` and supply your source files:

```bash
ramulus new ~/campaigns/my_research \
  --question question.md \
  --baseline /path/to/paper1.pdf \
  --baseline /path/to/paper2.tex \
  --context /path/to/background.md \
  --max-children 4 --max-open-nodes 8
```

- `--question` accepts either a file path or inline text.
- Provide at least one `--baseline` document (repeatable).
- `--context` is optional background material (never treated as baseline).
- Source documents may be PDF, LaTeX, Markdown, or other formats.

Child agents receive shell network access by default to support web research permitted by Section 4.1. Add `--no-child-network` at creation time to disable shell networking while keeping the Codex web-search tool enabled.

`ramulus new` launches a `problem_setup` child agent to transcribe the documents and draft the pack. Monitor progress with `ramulus status ~/campaigns/my_research`. Once the draft is submitted:

```bash
ramulus review ~/campaigns/my_research
# If satisfactory, approve to render and lock the research protocol:
ramulus approve ~/campaigns/my_research
ramulus root ~/campaigns/my_research
```

To request edits before approval, run `ramulus revise ~/campaigns/my_research --feedback "Describe the required changes"` and wait for the fresh setup child to resubmit. Research cannot begin until the pack is approved. Pass `--auto-approve` to approve automatically once validation succeeds, or `--model problem_setup="<model-id>"` to pin the setup agent's model.

If you create a campaign this way, jump directly to Section 5 and substitute your workspace path. Sections 3 and 4 describe the alternative workflow using a prebuilt problem pack; do not run `ramulus new` twice on the same workspace.

## 3. Preparing References for a Prebuilt Problem Pack

The reference pack lives in `problems/three_dim_emst/` and **does not bundle third-party paper texts**. Prepare a reference directory outside the repository, such as `~/papers/emst/`:

```text
~/papers/emst/
  README.md
  baseline/
    AGARWAL_EDELSBRUNNER_SCHWARZKOPF_WELZL_1991_Euclidean_MST_Bichromatic_Closest_Pairs/
      paper.md
    CHAN_ZHENG_2022_Hopcroft_Problem_LogStar_Shaving/
      paper.md
    ERICKSON_1996_New_Lower_Bounds_for_Hopcrofts_Problem/
      paper.md
  context/
    background.md
```

- `README.md` indexes the references (titles, citations, and transcription paths).
- The three directory names under `baseline/` must match `problems/three_dim_emst/pack.json`, and each directory must contain at least one `.md` transcription (named `paper.md` or split by section). PDF files alone do not satisfy the Markdown transcription check.
- `context/` is optional background material. Because baseline papers are treated as accepted starting results, verify their transcriptions before creating the campaign.

## 4. Creating a Workspace from a Prebuilt Problem Pack

From the `engine/ramulus` directory:

```bash
ramulus new ~/campaigns/emst \
  --pack problems/three_dim_emst \
  --references ~/papers/emst
```

Choose a new directory for `~/campaigns/emst`. `--pack` selects the problem pack, and `--references` points to the directory containing `README.md` and `baseline/`.

`ramulus new` copies the pack, references, and role contracts into the workspace, renders the protocol files, and creates `.ramulus/`. It does not create nodes or launch agents yet. References become fixed inputs once copied; later edits to the source directory are not mirrored into the campaign.

If initialization reports `Before initializing, fix:`, address the listed missing index or baseline transcription files in your source directory and recreate the workspace at a fresh path.

### Optional: Per-Role Models and Reasoning Effort

By default, all roles inherit the default model configured in Codex. To specify models explicitly, replace the creation command above with repeatable `--model` flags:

```bash
RAMULUS_MODEL='<your-model-id>'
ramulus new ~/campaigns/emst \
  --pack problems/three_dim_emst \
  --references ~/papers/emst \
  --model root="$RAMULUS_MODEL" \
  --model route_selector="$RAMULUS_MODEL" \
  --model constructor="$RAMULUS_MODEL" \
  --model checker="$RAMULUS_MODEL"
```

Different roles may use different models (`problem_setup` is also available when creating from `--question`). Add `--effort root=high` (or other values supported by Codex and the chosen model) to control reasoning effort. Capacity retries always resume with the original model.

### Configuring Limits

Both creation modes accept `--max-children` (default `6`), `--max-open-nodes` (default `10`), and `--min-open-nodes` (default `1`). Adjust limits later with:

```bash
ramulus limits ~/campaigns/emst --max-children 4 --max-open-nodes 8
```

`--max-open-nodes` cannot be lowered below the current count of open nodes. Lowering `--max-children` lets already-running jobs finish cleanly. The engine re-renders the protocol files to reflect updated limits. Transitioning from repair to salvage after two failed repair rounds remains fixed.

## 5. Starting a Campaign

For a first run, start in interactive mode to observe initialization and scheduling:

```bash
ramulus root ~/campaigns/emst
```

The root agent reads the protocol, creates `N0000`, `TREE.md`, and `RESEARCH_REGISTRY.md`, and queues the first route selector. From then on, it processes completed jobs and advances the campaign automatically.

For continuous unattended execution, use headless mode:

```bash
ramulus root ~/campaigns/emst --headless
```

Run either interactive or headless mode, not both simultaneously. In headless mode, the supervisor keeps the coordination loop active by resuming the same root session across turns until the campaign closes or is paused. Run inside `tmux` or another persistent terminal session if you plan to detach.

Use `--max-turns 3` to cap the number of root supervisor turns in a single invocation. This option does not impose a wall-clock, cost, or child-turn limit and does not terminate already-running child jobs when reached.

To initialize state without launching Codex:

```bash
ramulus init ~/campaigns/emst
ramulus status ~/campaigns/emst
```

`init` creates `N0000` and queues the initial route selector. Hand off coordination later with `ramulus root ~/campaigns/emst`; do not run `init` again on an initialized workspace.

## 6. Inspecting Progress and Results

From another shell with the virtual environment activated:

```bash
ramulus status ~/campaigns/emst
ramulus jobs ~/campaigns/emst
ramulus journal ~/campaigns/emst --tail 20
ramulus dashboard ~/campaigns/emst
```

The read-only web dashboard defaults to `http://127.0.0.1:8765`. Key workspace files include:

| Workspace-Relative Path | Contents |
|---|---|
| `exploration_tree/TREE.md` | Full exploration tree overview |
| `exploration_tree/nodes/NXXXX.md` | Node claim, status, evidence paths, and check paths |
| `RESEARCH_REGISTRY.md` | Accepted bounds, open frontier, and pending queue |
| `route_selection/SXXXX/REPORT.md` | Route-selector report |
| `artifacts/NXXXX/CONSTRUCTION.md` | Initial construction output (`_R2`, `_R3`, ... for revisions) |
| `artifacts/NXXXX/check/` | Independent check reports |
| `artifacts/NXXXX/sources/` | Engine-fetched frozen external papers and citation tables |
| `.ramulus/jobs/JXXXX/` | Job record, assignment card, and execution logs |

Search across workspace materials, generate a readable summary report, or audit integrity:

```bash
ramulus search ~/campaigns/emst "bichromatic closest pair" --scope references
ramulus report ~/campaigns/emst --out ~/campaigns/emst-summary.md
ramulus audit ~/campaigns/emst
```

Generated reports are human-readable summaries, not research evidence. `audit` checks the content ledger, hash-chained journal, and tree validity.

In the reference EMST pack, `L` and `U` track the accepted lower- and upper-bound exponents (initially `1` and `4/3`). `CREDIBLE` denotes an independently accepted result; `NOT_CREDIBLE` routes the node to repair or salvage. A `TERMINATE` decision closes only that route; campaign closure requires satisfying a closure criterion in the problem pack.

## 7. Pausing, Resuming, Protocol Updates, and Recovery

Pause dispatching new jobs:

```bash
ramulus pause ~/campaigns/emst
```

Pausing prevents new child launches while allowing already-running children to finish. To stop an individual running job, look up its ID via `ramulus jobs` and run:

```bash
ramulus stop ~/campaigns/emst J0006
```

### Adopting Updated Protocol Text on an Existing Campaign

When upgrading the engine code for an existing campaign, first pause the campaign, exit the previous root session, and wait for older runners to finish (an exiting runner may still attempt to dispatch queued work). Then run from the updated engine environment:

```bash
python3 -B -m ramulus protocol ~/campaigns/emst --diff
python3 -B -m ramulus protocol ~/campaigns/emst --adopt &&
  python3 -B -m ramulus audit ~/campaigns/emst &&
  python3 -B -m ramulus unpause ~/campaigns/emst &&
  python3 -B -m ramulus root ~/campaigns/emst
```

Previously submitted reports remain untouched; queued jobs receive the updated instructions when launched.

### Optional Queue Renewal

To adopt protocol updates and refresh all not-yet-started frontier jobs while paused:

```bash
ramulus sync-protocol ~/campaigns/emst --renew-queued
```

This updates protocol files and role contracts while preserving all nodes, evidence, and job history. Queued jobs are cleared and reissued with fresh IDs and identities on the next `unpause` under the updated engine. If any job is still running, awaiting processing, previously started, or holding an unapplied selector report, the operation is rejected atomically. Routine pause/unpause cycles do not require this command.

### Resuming and Crash Recovery

Resume a paused campaign:

```bash
ramulus unpause ~/campaigns/emst
```

`unpause` attempts to dispatch queued jobs. If the previous root session or headless supervisor exited, restart it with `ramulus root ~/campaigns/emst --headless`.

After an unexpected interruption, reconcile persisted state before restarting the root:

```bash
ramulus status ~/campaigns/emst
ramulus resume ~/campaigns/emst
ramulus root ~/campaigns/emst --headless
```

`resume` processes completed submissions that have not yet been applied and reassigns exited jobs lacking complete deliverables to fresh child identities. It does not clear an operator pause; run `unpause` first if the campaign is paused.

If a job enters `blocked` due to sustained model capacity exhaustion, inspect it and retry once capacity recovers:

```bash
ramulus job ~/campaigns/emst J0006
ramulus retry ~/campaigns/emst J0006
```

`retry` always uses the same model. Authentication or configuration errors can also block a job; resolve the underlying error shown in the job record and logs first. Headless root logs are stored in `.ramulus/root/`.

## 8. Authoring a Custom Problem Pack Manually

Section 2's automated setup workflow works for most research problems. If you prefer explicit manual control over the pack definition, start from the skeleton:

```bash
cp -r problems/_skeleton problems/my_problem
```

Edit `problems/my_problem/pack.json` and replace all `[bracketed placeholders]`. Only `title`, `objective`, `closure_statements`, and `baseline` are required; remove unused optional keys so the engine derives text or applies generic defaults. Add `slots/<name>.md` only where custom wording is needed, keeping handwritten slots consistent with `pack.json`.

```bash
ramulus render --pack problems/my_problem --out /tmp/ramulus-preview
ramulus new ~/campaigns/my_problem \
  --pack problems/my_problem \
  --references ~/papers/my_problem
ramulus root ~/campaigns/my_problem
```

Review the rendered preview before creating the campaign. See the [Problem Pack Guide](../problems/README.md) for every field and slot.

## 9. Manual Operations and Troubleshooting

During normal execution, let the root coordinator schedule and process jobs. Use these commands for manual intervention or diagnostics:

| Command | Action |
|---|---|
| `ramulus tick ~/campaigns/emst` | Dispatch queued jobs into free concurrency slots |
| `ramulus daemon ~/campaigns/emst` | Continuously dispatch queued jobs (does not process results in place of root) |
| `ramulus process ~/campaigns/emst J0006` | Process a completed job's submission |
| `ramulus reassign ~/campaigns/emst J0006 --reason "incomplete submission"` | Reassign a job to a fresh child identity |
| `ramulus checkpoint ~/campaigns/emst` | Regenerate `TREE.md` and `RESEARCH_REGISTRY.md` and run `verify_tree.py` |
| `ramulus doctor ~/campaigns/emst` | Verify environment, workspace gateway, and campaign integrity |
| `ramulus source-proxy <campaign> [--port PORT]` | Operator only: show or configure a local loopback HTTP proxy for `fetch_source` paper downloads |
| `ramulus rules` | Inspect the 513-rule protocol ledger and enforcement coverage |

Control state is owned exclusively by the engine. Always use the CLI or authorized MCP tools rather than editing node cards, `RESEARCH_REGISTRY.md`, or `.ramulus/` directly; out-of-band modifications break consistency and are automatically reverted on the next transition.

Return to the [README](../README.md), or read [Architecture](ARCHITECTURE.md), [Security and Threat Model](SECURITY.md), and [Protocol Notes](PROTOCOL_NOTES.md).
