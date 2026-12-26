<div align="center">

# Ramulus

**A Multi-Agent System for Sustained Research, from First Idea to Closure**

[![arXiv](https://img.shields.io/badge/arXiv-2612.41435-b31b1b.svg)](https://arxiv.org/abs/2612.41435)
[![CI](https://github.com/MoGuanlin/Ramulus/actions/workflows/ci.yml/badge.svg)](https://github.com/MoGuanlin/Ramulus/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/MoGuanlin/Ramulus?label=release)](https://github.com/MoGuanlin/Ramulus/releases/tag/v1.0)
[![Python](https://img.shields.io/badge/python-%E2%89%A5%203.10-3776AB?logo=python&logoColor=white)](https://www.python.org/)
[![Dependencies](https://img.shields.io/badge/runtime%20dependencies-stdlib%20only-2ea44f)](#prerequisites)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

[Overview](#overview) · [Paper-to-Repo Map](#paper-to-repository-map) · [Architecture](#architecture) · [Quickstart](#quickstart) · [Topic Packs](#topic-packs) · [Configuration](#configuration) · [Proofs](delaunay-stretch-factor/README.md) · [Citation](#citation)

</div>

---

> [!NOTE]
> **One-Click Downloads (Code, Proofs & Verification):**
> - **Ramulus system code (ZIP):** [ramulus-code-v1.0.zip](https://github.com/MoGuanlin/Ramulus/releases/download/v1.0/ramulus-code-v1.0.zip)
> - **Delaunay proofs + verification pack (ZIP, 6.2 MB):** [delaunay-stretch-factor.zip](https://github.com/MoGuanlin/Ramulus/releases/download/v1.0/delaunay-stretch-factor.zip)
> - **Direct PDF downloads:** [proof_chains.pdf](https://github.com/MoGuanlin/Ramulus/releases/download/v1.0/proof_chains.pdf) (101 pp.) · [proof_direct.pdf](https://github.com/MoGuanlin/Ramulus/releases/download/v1.0/proof_direct.pdf) (115 pp.)
> - **Browse proofs & verification instructions:** [`delaunay-stretch-factor/`](delaunay-stretch-factor/README.md) (complete proofs of $C_D = U_\ast = 1.5934986\ldots$, problem statements, published references index, and 14 machine-checked verification programs)

## Overview

<p align="center">
  <img src="assets/overview_pipeline.png" alt="Overview of Ramulus from posing research questions to closing long-open problems on a research tree" width="92%">
</p>
<p align="center">
  <em>Figure 1 from <a href="https://arxiv.org/abs/2612.41435">arXiv:2612.41435</a>: Ramulus poses research questions from a topic (outer loop) and executes long-horizon campaigns on a protocol-enforced research tree toward closure (inner engine).</em>
</p>

**Ramulus** is a two-layer multi-agent research system designed to formulate high-impact research problems, probe them rigorously, and carry selected problems through structured, verifiable investigation:

1. **Outer Loop (`qloop`) — Question Formulation, Triage & Evaluation**
   - Runs parallel question loops on any research domain defined by a modular **Topic Pack** (`topics/<name>/`).
   - Separates each proposal into a high-level **Problem** (what practice or a field needs solved) and a concrete **Question** (an actionable first step), generated via a three-stage **Survey → Screen → Sharpen** workflow.
   - Evaluates proposals through literature scouting, preliminary exploration, independent verification (checker and second-stage auditor for theoretical claims), and multi-perspective rubric-based judging with fatal-flaw veto rules.
   - Supports calibration controls (`controls`), human blind review export/import (`export-review`, `import-review`), inter-rater calibration (`calibrate`), and prompt rescoring (`rescore`).

2. **Inner Engine (`engine/ramulus-v6`) — Protocol-Enforcing Research Tree Engine**
   - Turns a research question into a transactional **exploration tree** managed by a read-only root orchestrator and single-purpose child agents (`problem_setup`, `route_selector`, `constructor`, `checker`) communicating through role-gated MCP tools.
   - Enforces 510 ledgered protocol rules (`ramulus rules`: 264 code-enforced, 35 permission-enforced, 211 prompt rules), structural validity (`verify_tree.py`), content-ledger integrity, hash-chained audit logs, periodic route reviews, and verified external source downloads (`fetch_source`).
   - Integrates seamlessly with the outer loop both for bounded preliminary **probes** during exploration and full **expansions** (`expand`) of top-ranked questions into closed-loop research reports.

## Paper-to-Repository Map

This table maps each section of [*Ramulus: A Multi-Agent System for Sustained Research, from First Idea to Closure*](https://arxiv.org/abs/2612.41435) (`arXiv:2612.41435`) to the corresponding artifacts:

| Paper Section | Artifact / Component | Status | Location |
|---|---|---|---|
| **Section 2 & Appendix A** | Ramulus system: outer loop (`qloop`), inner research-tree engine (`engine/ramulus-v6`), prompts, and 510-rule ledger | Available | [`qloop/`](qloop/), [`engine/ramulus-v6/`](engine/ramulus-v6/), [`prompts/`](prompts/), [`config/loop.json`](config/loop.json) |
| **Section 3** | Exact planar Delaunay stretch factor ($C_D = U_\ast = 1.5934986\ldots$): two complete proofs (PDF + LaTeX), problem statements, references index, and 14 verification programs | Available | [`delaunay-stretch-factor/`](delaunay-stretch-factor/README.md) · [Release `v1.0`](https://github.com/MoGuanlin/Ramulus/releases/tag/v1.0) · [CI](.github/workflows/ci.yml) · [Full Verifier](.github/workflows/verify-proofs-full.yml) |
| **Section 4** | Domain topic pack (`dt-llm`), domain map, calibration examples, and control questions | Available | [`topics/dt-llm/`](topics/dt-llm/) |

<p align="center">
  <img src="assets/delaunay_bounds_timeline.png" alt="Historical progression of upper and lower bounds on the stretch factor of planar Delaunay triangulations closing at 1.5934986..." width="90%">
</p>
<p align="center">
  <em>Figure 4 from <a href="https://arxiv.org/abs/2612.41435">arXiv:2612.41435</a>: Progression of lower and upper bounds on the planar Delaunay triangulation stretch factor from Chew (1986) to exact closure at C<sub>D</sub> = U<sub>*</sub> = 1.5934986...</em>
</p>

## Architecture

```mermaid
flowchart LR
    subgraph OUTER ["Outer Loop (qloop) — Question Formulation & Judging"]
        direction TB
        TP["Topic Pack<br/>brief.md · topic.md · domain.md · controls/"]
        PROP["Proposer & Literature Scout<br/>Survey → Screen → Sharpen"]
        EXP["Preliminary Exploration<br/>Single Explorer & Bounded Probe"]
        VER["Independent Verification<br/>Checker + Second-Stage Auditor"]
        JUDGES["Multi-Judge Panel<br/>Impact · Novelty · Feasibility · Referee"]
        LB["Leaderboard & Human Review<br/>Scored Questions → Selected Problem"]
        TP --> PROP --> EXP --> VER --> JUDGES --> LB
    end

    subgraph INNER ["Inner Engine (engine/ramulus-v6) — Research Tree"]
        direction TB
        ROOT["Root Orchestrator<br/>Schedules Tasks · Read-Only Sandbox"]
        CHILDREN["Fresh Single-Task Agents<br/>problem_setup · route_selector · constructor · checker"]
        MCP["Role-Gated MCP Gateway<br/>Fixed Tools & Write Permissions"]
        ENG["Transactional Engine<br/>Single Writer · Content Ledger · Audit Log"]
        TREE["Research Tree<br/>Verified Claims · Routes · Closure Condition"]
        ROOT --> CHILDREN --> MCP --> ENG --> TREE
        TREE -. "Read-Only" .-> CHILDREN
    end

    OUTER -. "Bounded Probe &<br/>Full Expansion (expand)" .-> INNER
```

### Paper-to-Code Terminology Map

| Paper Term | Codebase Component / Identifier |
|---|---|
| Outer question loop | [`qloop/`](qloop/) invoked via [`qloop.sh`](qloop.sh) |
| Inner research-tree engine | [`engine/ramulus-v6/`](engine/ramulus-v6/) (`ramulus` CLI, integrity-pinned by [`engine/ENGINE.json`](engine/ENGINE.json)) |
| Research tree & node cards | `exploration_tree/` (`TREE.md`, `nodes/NXXXX.md`, `verify_tree.py`) |
| Selector / Prover / Checker | Child agent roles `route_selector`, `constructor`, `checker` (plus `problem_setup` for drafting problem packs) |
| 510 ledgered protocol rules (299 enforced) | [`engine/ramulus-v6/ramulus/protocol/rules.json`](engine/ramulus-v6/ramulus/protocol/rules.json) (264 `code` + 35 `permission` + 211 `prompt`; inspect via `ramulus rules`) |
| Reference standalone problem pack (3D EMST) | [`engine/ramulus-v6/problems/three_dim_emst/`](engine/ramulus-v6/problems/three_dim_emst/) |
| Read-only campaign monitor | `ramulus dashboard <campaign>` (live web view of tree, jobs, and audit status) |

## Prerequisites

- **OS:** Linux or macOS. On macOS, stuck detection sees only log and workspace file activity, so raise `stop.stuck_minutes` (e.g. to `180`) or set it to `null` to keep long silent model turns from being stopped
- **Python:** Python 3.10+ (zero third-party runtime dependencies for both `qloop` and `engine/ramulus-v6`; Python 3.11+ with `python-flint==0.8.0` and `sympy==1.12` is only needed if running the Delaunay proof verifiers)
- **Agent CLI:** [Codex CLI](https://github.com/openai/codex) 0.177.1 or later, installed and authenticated (`codex --version`)
- **API Key:** Set as `CODEX_API_KEY` in `config/secrets.env` (the environment variable alone is sufficient only when the inner engine is disabled)

## Quickstart

### 1. Environment Check

```bash
# Create the local key file, then edit it to set CODEX_API_KEY
cp config/secrets.env.example config/secrets.env
chmod 600 config/secrets.env

# Configuration, prompt, topic-pack, and engine checks (no model calls)
./qloop.sh doctor

# Optional live sandbox & connectivity verification
./qloop.sh doctor --live
```

> [!NOTE]
> The inner engine is enabled by default (`inner.explore_with: "both"`), and its child processes read the key only from `config/secrets.env` (git-ignored). Agent commands can also read this file, so use a key with a [spend limit](https://developers.openai.com/api/docs/guides/spend-limits) and run long campaigns inside an isolated container or VM. See [SECURITY.md](SECURITY.md) for isolation guidance. To keep the key only in the environment, run `export CODEX_API_KEY="your-api-key"` and disable the inner engine with `--explore-with explorer`.

### 2. Plan & Run the Outer Loop

New runs, topic preparation, controls, and rescoring display the planned tasks and an estimated cost and ask for confirmation before starting (pass `--yes` to skip the prompt). Interrupted runs resume cleanly from the last completed task without repeating paid work.

With the default models and per-task estimates in `config/loop.json`, the two-loop run below is estimated at about USD 240 and the default nine-loop run at about USD 920. No spend cap is set by default; always pass `--max-usd` to limit a run.

```bash
# Inspect the execution plan and estimated cost of a two-loop run (no API calls)
./qloop.sh plan --loops 2

# Launch a run (use --explore-with explorer | ramulus | both)
./qloop.sh run --name demo-run --loops 2 --max-usd 300

# Monitor progress, active tasks, and token/cost accounting
./qloop.sh status --name demo-run

# Inspect a loop's candidates or a full question dossier
./qloop.sh show L01 --name demo-run
./qloop.sh show Q001 --name demo-run
```

#### Low-Cost Smoke Run & Custom Models

To test the end-to-end workflow at much lower cost before launching a full campaign:

1. **Use a bounded single-loop explorer-only run** (skips inner-engine probes and runs one question loop with a strict USD cap):
   ```bash
   ./qloop.sh plan --loops 1
   ./qloop.sh run --name smoke-test --loops 1 --explore-with explorer --max-usd 10
   ```
2. **Switch to a lower-cost or custom Codex model** in [`config/loop.json`](config/loop.json): change `models.default` (for example to the lower-cost `gpt-6.2-sol` preset already included in `prices_usd_per_million_tokens`, or add pricing/estimates for any model ID supported by your Codex CLI installation). For standalone inner-engine runs, override models per role via `--model role=model_id`.

### 3. Expand a Top Question with the Inner Engine

Once a run produces promising candidates on `leaderboard.md`, promote any question to a full research campaign in the inner Ramulus engine. Approving an expansion shows its limits but no cost estimate, and both limits are off by default, so set `--max-usd` or `--tasks`:

```bash
# Review the problem formulation before launching full expansion
./qloop.sh expand --name demo-run --qid Q001

# Approve and run until closure, budget, or operator stop
./qloop.sh expand --name demo-run --qid Q001 --approve --by alice --max-usd 200

# Summarize all inner-layer probes and expansions
./qloop.sh inner --name demo-run
```

### 4. Calibration Controls & Human Review

```bash
# Run known-answer calibration controls against the judging panel
./qloop.sh controls --name demo-run

# Export blind human-review packets and CSV rating forms
./qloop.sh export-review --name demo-run --reviewers alice,bob,carol

# Import completed forms and compute model-human agreement
./qloop.sh import-review --name demo-run runs/demo-run/reviews/<batch>/form-*.csv
./qloop.sh calibrate --name demo-run

# Re-evaluate existing questions after updating prompts/ or topic rubric sections
./qloop.sh rescore --name demo-run --prompts /path/to/prompts-v2
```

### 5. Standalone Inner Engine Usage

The inner research-tree engine can also be installed and operated independently (`pip install -e engine/ramulus-v6`). It ships with a reference problem pack for the 3D Euclidean Minimum Spanning Tree complexity problem ([`engine/ramulus-v6/problems/three_dim_emst/`](engine/ramulus-v6/problems/three_dim_emst/)), a rule-ledger coverage inspector (`ramulus rules`), workspace BM25 search (`ramulus search`), and a read-only web dashboard (`ramulus dashboard <campaign>`). See [engine/ramulus-v6/README.md](engine/ramulus-v6/README.md) and [engine/ramulus-v6/docs/USAGE.md](engine/ramulus-v6/docs/USAGE.md) for full standalone documentation.

## Topic Packs

Domain-specific content is decoupled from the prompt methodology and stored under `topics/<name>/`:

- `brief.md` — Authoritative natural-language problem scope
- `topic.md` — Structured 10-section topic specification injected into prompt templates
- `domain.md` — Optional domain map, focus areas, and framing angles for guided loops (free loops intentionally omit the map to prevent tunnel vision)
- `controls/` — Known-answer calibration control questions
- `calibration_examples.md` — Optional expert-scored calibration examples

To generate a new topic pack automatically from a short brief (with optional attached papers or notes):

```bash
cp topics/_brief-template.md my-brief.md
./qloop.sh topic --name my-topic --brief my-brief.md --attach paper.pdf
./qloop.sh run --name my-run --topic my-topic --loops 4
```

See [topics/README.md](topics/README.md) and [prompts/README.md](prompts/README.md) for full authoring details.

## Configuration

All default settings live in [config/loop.json](config/loop.json) and are snapshotted into each run directory (`runs/<name>/config.json`) at creation time so subsequent edits never mutate existing runs.

Key defaults:

| Setting | Default | Description |
|---|---|---|
| `models.default` | `gpt-6.3-astra` | Default model ID (configurable per role; any Codex-supported model with pricing in `prices_usd_per_million_tokens` may be used) |
| `sandbox_mode` | `workspace-write` | Isolated per-task workspace sandbox. In restricted container environments without Linux user namespaces, set to `danger-full-access` |
| `parallel` | `4` | Maximum concurrent outer-loop agent tasks |
| `loop.loops` | `9` | Number of parallel question loops (every 4th loop runs map-free) |
| `loop.rounds` | `0` | Revision rounds per loop (`0` disables revision; pass `--rounds 1` to enable) |
| `explorer_max_download_gb` | `20` | Soft download budget per exploratory task |
| `inner.explore_with` | `both` | Preliminary exploration mode (`explorer`, `ramulus`, or `both`) |
| `inner.probe_tasks` | `15` | Research task budget per bounded inner-engine probe |
| `inner.parallel_probes` | `2` | Maximum concurrent inner-engine probes |
| `inner.limits` | `4 / 6 / 1` | Probe caps: `max_children`, `max_open_nodes`, `min_open_nodes` |
| `inner.expand_limits` | `6 / 10 / 1` | Full expansion caps: `max_children`, `max_open_nodes`, `min_open_nodes` |
| `budget.*` | `null` | Optional USD and task caps (override per run via `--max-usd`, `--max-tasks`) |

## Repository Layout

```text
Ramulus/
├── qloop.sh                  # CLI entry point for the outer research loop
├── config/
│   ├── loop.json             # Default run, model, pricing, and inner-engine configuration
│   └── secrets.env.example   # Template for the local API key file
├── qloop/                    # Outer-loop orchestration, judging, calibration, and inner bridge
├── prompts/                  # Domain-agnostic role, judge, setup, and inner handoff prompts
│   ├── judges/               # Impact, novelty, feasibility, and referee judge prompts
│   ├── setup/                # Automated topic-pack preparation prompts
│   └── inner/                # Outer-to-inner handoff and reporting templates
├── topics/                   # Modular research topic packs (includes dt-llm)
├── engine/
│   ├── ENGINE.json           # Bundled engine metadata and integrity hash
│   └── ramulus-v6/           # Standalone protocol-enforcing research-tree engine (incl. 3D EMST pack)
├── delaunay-stretch-factor/  # Complete proofs, problem statements, references index, and 14 verifiers
├── assets/                   # Paper figures used in repository documentation
├── .github/                  # GitHub Actions CI, on-demand full proof verification, and issue templates
├── CITATION.cff              # Machine-readable citation metadata ("Cite this repository")
├── SECURITY.md               # Vulnerability reporting and autonomous-agent isolation guidance
├── CONTRIBUTING.md           # Contribution guidelines and repository invariants
├── CHANGELOG.md              # Release history
└── LICENSE                   # Apache License 2.0
```

## Citation

You can use GitHub's **"Cite this repository"** button (powered by [`CITATION.cff`](CITATION.cff)) or the BibTeX entry below:

```bibtex
@misc{mo2026ramulus,
  title={Ramulus: A Multi-Agent System for Sustained Research, from First Idea to Closure},
  author={Guanlin Mo and Kangke Cheng and Hu Ding},
  year={2026},
  eprint={2612.41435},
  archivePrefix={arXiv},
  primaryClass={cs.AI},
  url={https://arxiv.org/abs/2612.41435}
}
```

## Contributing & Security

- See [CONTRIBUTING.md](CONTRIBUTING.md) for development guidelines, local verification commands, and repository invariants.
- See [SECURITY.md](SECURITY.md) for responsible disclosure and operational safety recommendations when running autonomous coding agents.

## License

This project is licensed under the [Apache License 2.0](LICENSE).
