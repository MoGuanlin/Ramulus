<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/banner-light.svg">
    <img src="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/banner-light.svg" width="100%" alt="Ramulux: a multi-agent system for sustained research, from first idea to closure">
  </picture>
</p>

<p align="center"><b>English</b> | <a href="README.zh-CN.md">简体中文</a></p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/motto-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/motto-light.svg">
    <img src="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/motto-light.svg" width="440" alt="Per ramulos ad lucem. Through small branches, toward the light.">
  </picture>
</p>

<p align="center">
  <a href="https://arxiv.org/abs/2612.41435"><img alt="arXiv:2612.41435" src="https://img.shields.io/badge/arXiv-2612.41435-b31b1b.svg"></a>
  <a href="https://github.com/MoGuanlin/ramulux/actions/workflows/ci.yml"><img alt="CI status" src="https://github.com/MoGuanlin/ramulux/actions/workflows/ci.yml/badge.svg"></a>
  <a href="https://github.com/MoGuanlin/ramulux/releases/latest"><img alt="Latest release" src="https://img.shields.io/github/v/release/MoGuanlin/ramulux?label=release"></a>
  <a href="LICENSE"><img alt="License: Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg"></a>
</p>

<p align="center">
  <b>Ramulux</b> is a multi-agent system for sustained research: from formulating open questions to advancing a research tree until verified closure.
</p>

<p align="center">
  <a href="#headline-result">Headline result</a> &nbsp;|&nbsp;
  <a href="#how-it-works">How it works</a> &nbsp;|&nbsp;
  <a href="#quickstart">Quickstart</a> &nbsp;|&nbsp;
  <a href="#documentation">Documentation</a> &nbsp;|&nbsp;
  <a href="#citation-and-license">Citation</a>
</p>

<table align="center">
  <tr>
    <th align="left">Proofs</th>
    <td><a href="https://github.com/MoGuanlin/ramulux/releases/download/v1.2/delaunay-stretch-factor.zip">Two proofs of the exact Delaunay stretch factor, Lean 4 formalizations, and verification scripts</a>, ZIP 4.0&nbsp;MB</td>
  </tr>
  <tr>
    <th align="left">System</th>
    <td><a href="https://github.com/MoGuanlin/ramulux/releases/download/v1.2/ramulux-1.2.0.zip">Ramulux v1.2 source code</a>, ZIP 0.9&nbsp;MB; paper on <a href="https://arxiv.org/abs/2612.41435">arXiv:2612.41435</a></td>
  </tr>
</table>

---

## Headline result

The worst-case stretch factor of planar Delaunay triangulations had been an open problem for nearly four decades, and the best known bounds were `1.5932` and `1.5949`. Ramulux produced **two independent proofs** establishing the exact value **1.5934986…**[^1], both formalized in **Lean 4** and machine-checked with interval and exact arithmetic.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/bounds-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/bounds-light.svg">
    <img src="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/bounds-light.svg" width="94%" alt="Upper and lower bounds on the worst-case stretch factor of planar Delaunay triangulations from 1987 to this work, converging to 1.5934986...">
  </picture>
</p>

| Approach | Highlights | Proofs and verification |
|---|---|---|
| **Chains of disks** | Follows the disk-chain framework and proves general-position realization with integer coordinates | [`proof_chains.pdf`](delaunay-stretch-factor/chains/proof_chains.pdf), 56 pp. — [Lean 4 and interval verifiers](delaunay-stretch-factor/chains/README.md) |
| **Direct** | Works directly on planar triangulations without chains of disks | [`proof_direct.pdf`](delaunay-stretch-factor/direct/proof_direct.pdf), 50 pp. — [Lean 4 and interval verifiers](delaunay-stretch-factor/direct/README.md) |

**Comparison with the same model alone:** In the comparison reported in the paper, the same language model was given the two problems directly in ChatGPT or as a single agent. All four answers reported a proof of the lower bound, and none proved the matching upper bound.

| Upper bound proved | Chains-of-disks problem | Direct-proof problem |
|---|---|---|
| GPT-6.3 Astra Pro, web interface | slightly below 1.5949 | 1.75 |
| GPT-6.3 Astra, single agent | slightly below 1.5949 | 1.8 |
| **Ramulux** | **1.5934986…** | **1.5934986…** |

Beyond solving given problems, Ramulux also formulates and screens research questions from a topic description; see Section 4 of the [paper](https://arxiv.org/abs/2612.41435) and the [`topics/dt-llm/`](topics/dt-llm/) topic pack.

## How it works

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/system-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/system-light.svg">
    <img src="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/system-light.svg" width="100%" alt="How Ramulux works: the outer question loop invokes a short campaign on the inner engine as a first attempt; inside a campaign, fresh selector, prover, and checker agents submit reports to a deterministic engine that is the sole writer of the research tree; each claim node holds a contract, proof and verified external papers, independent check with repair or salvage, and locked reusable state.">
  </picture>
</p>

**An explicit research tree and node contracts break the context ceiling.** Every claim, proof, frozen citation, and check verdict lives in a structured node that becomes read-only once verified. Each task spawns a fresh agent from committed tree state, allowing hundred-step investigations to reuse earlier lemmas without memory decay or self-contradiction.

**Creativity and consistency across long-horizon research.** The problem statement, baseline papers, and closure condition are locked at launch; no agent may lower the bar or quit after repeated failure. At the same time, parallel branches must be structurally distinct, every third node triggers a full-route review, and verified lemmas transfer across routes, sustaining fresh ideas while cutting dead ends early.

**Empirical probing and deterministic guardrails replace fragile prompt discipline.** In the outer loop, candidate questions are not judged on paper alone: theoretical questions first run a short campaign on the inner engine, and four independent judges score the resulting record. Inside each campaign, an ordinary program with no language model is the sole writer of tree state, enforcing transactional rehearsal, a content ledger, and refutation-first checks as hard system boundaries.

Paper terms and code locations are mapped in [docs/code-map.md](docs/code-map.md).

## Quickstart

### Verify the Delaunay proofs

Requires Python 3.11 or later, `g++` (C++17), and no API key. Both numerical verification suites finish in about six minutes on a 4-core machine.

```bash
git clone https://github.com/MoGuanlin/ramulux.git
cd ramulux
python3 -m venv .venv && source .venv/bin/activate
python3 -m pip install -r delaunay-stretch-factor/requirements.txt
bash delaunay-stretch-factor/verify_all.sh
```

Build commands for the two Lean 4 projects and section-by-section mappings are in [delaunay-stretch-factor/README.md](delaunay-stretch-factor/README.md).

### Run Ramulux

Runs on Linux and macOS with Python 3.10 or later and the [Codex CLI](https://github.com/openai/codex) 0.177.1 or later; Ramulux itself depends only on the Python standard library.

```bash
cp config/secrets.env.example config/secrets.env
chmod 600 config/secrets.env
./qloop.sh doctor --live

./qloop.sh plan --loops 1
./qloop.sh run --name demo --loops 1 --explore-with explorer --max-usd 60
./qloop.sh expand --name demo --qid Q001
./qloop.sh expand --name demo --qid Q001 --approve --by alice --max-usd 200
```

> [!IMPORTANT]
> Agents execute shell commands and download files, and no spending limit is set by default. Use a `CODEX_API_KEY` with a hard spend cap, pass `--max-usd` on every run, and isolate long campaigns in a container or virtual machine; see [SECURITY.md](SECURITY.md). Low-cost smoke runs, custom topic packs, and standalone engine commands are covered in [docs/question-loop.md](docs/question-loop.md) and [engine/ramulus/docs/USAGE.md](engine/ramulus/docs/USAGE.md).

## Documentation

| Path | Description |
|---|---|
| [`engine/ramulus/`](engine/ramulus/README.md) | Research-tree engine: [usage guide](engine/ramulus/docs/USAGE.md), [architecture](engine/ramulus/docs/ARCHITECTURE.md), and [problem packs](engine/ramulus/problems/README.md) |
| [`qloop/`](qloop/) and [`topics/`](topics/README.md) | Question loop and topic packs: [question-loop guide](docs/question-loop.md) and [configuration](docs/configuration.md) |
| [`delaunay-stretch-factor/`](delaunay-stretch-factor/README.md) | Both proof PDFs, Lean 4 formalizations, verification scripts, and problem packs |
| [`docs/code-map.md`](docs/code-map.md) | Mapping from paper terminology to code and repository layout |

## Citation and license

If you use Ramulux, the proofs, or the verification programs in your work, please cite the paper by Guanlin Mo, Kangke Cheng, and Hu Ding at the University of Science and Technology of China:

```bibtex
@misc{mo2026ramulus,
  title         = {Ramulus: A Multi-Agent System for Sustained Research,
                   from First Idea to Closure},
  author        = {Guanlin Mo and Kangke Cheng and Hu Ding},
  year          = {2026},
  eprint        = {2612.41435},
  archivePrefix = {arXiv},
  primaryClass  = {cs.AI},
  url           = {https://arxiv.org/abs/2612.41435}
}
```

Bug reports and new topic packs are welcome via [CONTRIBUTING.md](CONTRIBUTING.md); please report security issues through [SECURITY.md](SECURITY.md). Ramulux is released under the [Apache License 2.0](LICENSE); the paper and engine CLI keep the earlier name *Ramulus*[^2].

[^1]: While this work was in progress, we learned that Yutong Ai had independently posted [a proof of the same value](https://doi.org/10.5281/zenodo.25481249). Remark 1 of the paper discusses how that proof relates to our two proofs.
[^2]: Out of respect for an existing agent-related project sharing the name Ramulus, we renamed the system to Ramulux.
