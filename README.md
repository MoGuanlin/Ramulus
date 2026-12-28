<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/banner-dark.svg">
    <img src="assets/banner-light.svg" width="100%" alt="Ramulux: a multi-agent system for sustained research, from first idea to closure">
  </picture>
</h1>

<p align="center"><b>English</b> | <a href="README.zh-CN.md">简体中文</a></p>

<p align="center"><em>Per ramulos ad lucem.</em> Through small branches, toward the light.</p>

<table align="center">
  <tr>
    <th align="left">Proofs</th>
    <td><a href="https://github.com/MoGuanlin/ramulux/releases/download/v1.1/delaunay-stretch-factor.zip">The two proofs of the exact stretch factor, with their Lean formalizations and verification programs</a> (ZIP,&nbsp;12&nbsp;MB)</td>
  </tr>
  <tr>
    <th align="left">System</th>
    <td><a href="https://github.com/MoGuanlin/ramulux/releases/download/v1.1/ramulux-1.1.0.zip">The source code of Ramulux</a> (ZIP,&nbsp;0.7&nbsp;MB)</td>
  </tr>
</table>

<p align="center">
  <a href="https://arxiv.org/abs/2612.41435"><img alt="arXiv:2612.41435" src="https://img.shields.io/badge/arXiv-2612.41435-b31b1b.svg"></a>
  <a href="https://github.com/MoGuanlin/ramulux/actions/workflows/ci.yml"><img alt="CI status" src="https://github.com/MoGuanlin/ramulux/actions/workflows/ci.yml/badge.svg"></a>
  <a href="https://github.com/MoGuanlin/ramulux/releases/latest"><img alt="Latest release" src="https://img.shields.io/github/v/release/MoGuanlin/ramulux?label=release"></a>
  <a href="LICENSE"><img alt="License: Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg"></a>
</p>

<p align="center">
  <a href="#results">Results</a> ·
  <a href="#how-it-works">How it works</a> ·
  <a href="#quickstart">Quickstart</a> ·
  <a href="delaunay-stretch-factor/README.md">Proofs</a> ·
  <a href="#documentation">Documentation</a> ·
  <a href="#citation">Citation</a>
</p>

**Ramulux** (枝索) is a multi-agent system for sustained research: it is built to carry a line of research from a first idea to a final, checked answer. The work of the agents is kept in a *research tree*: a tree of claims, each with its proof and the report of its check. An ordinary program maintains this tree, so the state of the research does not depend on the memory of any single agent, and the work can pass from one agent to the next, and from one campaign to the next, without losing its thread. A *campaign* is one run of the system on a single problem. Ramulux can also start a line of research: given a paragraph that describes a topic, it poses research questions, makes a first attempt at each of them, and assesses the questions in the light of these attempts.

This repository contains the source code of Ramulux, its two proofs of the exact stretch factor of planar Delaunay triangulations, the formalizations of their main theorems in Lean, and the programs that verify their numerical steps. The system is described in the paper [*Ramulus: A Multi-Agent System for Sustained Research, from First Idea to Closure*](https://arxiv.org/abs/2612.41435) by Guanlin Mo, Kangke Cheng and Hu Ding (University of Science and Technology of China). The paper uses the earlier name of the system, Ramulus.

<sub>The name joins the Latin words *ramulus*, a small branch, and *lux*, light. The Chinese name, 枝索, means to seek along the branches. The figure at the top shows the research tree of the campaign that completed the first proof below. Its filled nodes hold the claims that the proof of the final claim uses.</sub>

## Results

The paper reports three results.

1. **The exact stretch factor of planar Delaunay triangulations.** Determining the worst-case stretch factor of planar Delaunay triangulations had been an open problem for nearly four decades, and the best known bounds were 1.5932 from below and 1.5949 from above. Ramulux proved, in two different ways, that the value is exactly **1.5934986…**
2. **Research questions on a given topic.** The topic was the use of Delaunay triangulations and their generalizations for analysing the representations of large models. Ramulux posed ten research questions on this topic and made a first attempt at each of them, and four judge agents then scored every question together with the record of its attempt. Four of the ten questions were answered in the first attempt.
3. **A complete study that grew out of a posed question.** A campaign on one of these questions produced CapCert, a study of dense retrieval. For a given query, CapCert either finds a query vector that retrieves the whole answer set or certifies, in exact arithmetic, that no such vector exists. With 64 bytes per document, a 32-dimensional half-precision index can return the whole answer set for only 23–26% of the 1,670 multi-answer queries of the QUEST benchmark, depending on the encoder, whereas a 512-dimensional binary index can return it for all of them.

### The exact stretch factor of planar Delaunay triangulations

A Delaunay triangulation of a finite set of points in the plane is a triangulation in which no point of the set lies inside the circumcircle of any triangle. Its stretch factor measures how large a detour the edges can force: it is the largest ratio, over all pairs of points, between the length of the shortest path along the edges and the Euclidean distance between the two points. The worst-case stretch factor is the supremum of the stretch factors of all Delaunay triangulations, that is, the smallest number that none of them exceeds.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/bounds-dark.svg">
    <img src="assets/bounds-light.svg" width="94%" alt="Upper and lower bounds on the worst-case stretch factor from 1987 to 2026. The upper bounds are 5.08, 2.42, 1.998 and 1.5949, the lower bounds are 1.5708, 1.5846 and 1.5932, and the exact value is 1.5934986...">
  </picture>
  <br>
  <sub>The bounds on the worst-case stretch factor since 1987, and the exact value.</sub>
</p>

| | First proof | Second proof |
|---|---|---|
| Document | [`proof_chains.pdf`](delaunay-stretch-factor/chains/proof_chains.pdf), 101 pages | [`proof_direct.pdf`](delaunay-stretch-factor/direct/proof_direct.pdf), 115 pages |
| Approach | Through chains of disks, the approach by which the best bounds had been proved since 2011 | Directly on the triangulations, without chains of disks. This proof also shows that no finite point set attains the value |
| Campaigns | Two. The earlier campaign proved that the value is a lower bound for chains of disks. The later campaign started from three claims of the earlier one and proved both bounds for triangulations | One. It received a single claim of the first proof, the claim that defines the value |
| Research tree | 26 nodes on 9 routes (later campaign) | 44 nodes on 10 routes |
| Agent tasks | 73, of which 21 were checks (later campaign) | 137, of which 42 were checks |

We have checked both proofs. Programs verify their numerical steps with interval arithmetic and exact arithmetic. In addition, the main theorem of each proof is formalized in Lean 4. The numerical statements enter the two Lean theorems as hypotheses, 56 in the first and 67 in the second, and a separate program proves these hypotheses with interval arithmetic and exact arithmetic. The [guide to the proofs](delaunay-stretch-factor/README.md) describes what each of these parts establishes. All the programs [run in a few minutes](#check-the-proofs) and need no API key.

While this work was in progress, we learned that Yutong Ai had independently posted [a proof of the same value](https://doi.org/10.5281/zenodo.25481249). Remark 1 of the paper discusses how that proof relates to our two proofs.

### The same tasks without Ramulux

For comparison, we gave the two problems on the stretch factor to the language model alone, once in the web interface of ChatGPT and once as a single agent. All four answers report the lower bound 1.5934986…, and none of them proves the matching upper bound. The table lists the upper bounds that the answers report.

| Upper bound | Problem of the first proof | Problem of the second proof |
|---|---|---|
| GPT-6.3 Astra Pro, web interface | slightly below 1.5949 | 1.75 |
| GPT-6.3 Astra, single agent | slightly below 1.5949 | 1.8 |
| **Ramulux** | **1.5934986…** | **1.5934986…** |

We made a second comparison on the posed questions. On three of them, a single agent and a short campaign of Ramulux both claimed an answer. The answers of the short campaigns passed two independent checks on all three questions, whereas the answers of the single agents passed both checks on none of them. In both comparisons, the single agent used the same language model as the agents of Ramulux.

## How it works

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/system-dark.svg">
    <img src="assets/system-light.svg" width="100%" alt="How Ramulux works. Top: from a paragraph on a topic, several loops pose candidate questions, give each a first attempt, check the attempt, score the question, and can then revise it. Bottom: agents send reports to the engine, an ordinary program that tests the reports against rules and is the only writer of the research tree.">
  </picture>
</p>

- **The question loop.** Each loop poses one question on the topic, makes a first attempt at it, has the attempt checked, and lets four judge agents score the question together with the record of its attempt. The loop can then revise its question in the light of this record and of the scores, and the revised question goes through the same steps again. Revision is switched off by default, and [the guide to the question loop](docs/question-loop.md#let-a-loop-revise-its-question) explains how to use it.
- **The research tree.** The root of the tree holds the problem: the question, the condition under which the question counts as closed, and the accepted sources, which are the results that may be used without proof. Every other node holds one claim, the proof or refutation that an agent wrote for it, and the report of its check. A route is a sequence of nodes, each added as the child of the one before it.
- **A new agent for every task.** A selector proposes the next claim, a prover proves or refutes it, and a checker tries to refute the proof. A new selector then reads the tree and extends the route, returns to an earlier node, or ends the route. A root agent schedules these tasks, but it writes no claims and takes no decisions about routes.
- **The engine.** The agents never write to the tree themselves. They send reports to the engine, an ordinary program that contains no language model and is the only writer of the tree. The engine tests each report against the rules of the campaign before it accepts the report, and it enforces 299 rules in its own code or through the permissions of the agents.
- **Rules for long campaigns.** Every route is reviewed at every third node. Neither the difficulty of the problem nor repeated failure is accepted as a reason for ending a route. No agent can change the closure condition, and a campaign runs until an established claim meets this condition or the user stops it.
- **The role of people.** The user describes the topic, chooses the accepted sources, writes or approves the statement of each problem, and decides which question is given a full campaign.

[From the paper to the code](docs/code-map.md) lists where each of these parts is implemented.

## Quickstart

```bash
git clone https://github.com/MoGuanlin/ramulux.git
cd ramulux
python3 -m venv .venv && source .venv/bin/activate
```

### Check the proofs

This step needs Python 3.11 or later and no API key.

```bash
python3 -m pip install -r delaunay-stretch-factor/requirements.txt
bash delaunay-stretch-factor/verify_all.sh
```

The script runs the 18 programs of the two proofs, which takes about four minutes. The programs verify the numerical steps of the two documents and prove the numerical hypotheses of the two Lean theorems. To check the Lean theorems themselves, build the two Lean projects. This needs Lean 4, which is installed with [elan](https://github.com/leanprover/elan). On a machine with four cores, the build takes about half an hour for the first proof and about a quarter of an hour for the second.

```bash
cd delaunay-stretch-factor/chains/lean   # for the second proof: delaunay-stretch-factor/direct/lean
lake exe cache get                       # download the compiled library Mathlib
lake build
```

The [guide to the proofs](delaunay-stretch-factor/README.md) states the two Lean theorems and names the sections of the documents that use each program.

### Set up Ramulux

Ramulux runs on Linux and macOS with Python 3.10 or later, and its own code needs only the Python standard library. Its agents run in the [Codex CLI](https://github.com/openai/codex), version 0.177.1 or later, which needs an API key.

```bash
cp config/secrets.env.example config/secrets.env   # then set CODEX_API_KEY in this file
chmod 600 config/secrets.env
./qloop.sh doctor --live                           # check the setup with a few short calls
```

> [!IMPORTANT]
> The agents run shell commands and download files, and no spending limit is set by default. Use an API key that has a spending limit, pass `--max-usd` to every run, and run long campaigns in a container or a virtual machine. [SECURITY.md](SECURITY.md) gives the details.

### Pose questions on a topic

For a first run, set `models.default` to `gpt-6.2-sol` in [`config/loop.json`](config/loop.json). One loop without a short campaign is then estimated to cost about 4 US dollars.

```bash
./qloop.sh run --name first-run --loops 1 --explore-with explorer --max-usd 10
./qloop.sh status --name first-run
./qloop.sh show Q001 --name first-run
```

With the default settings, the model is `gpt-6.3-astra`, the first attempt at a theoretical question includes a short campaign, and one loop is estimated to cost about 120 US dollars. The command `./qloop.sh plan --loops 1` prints the tasks and the estimated cost without starting a run. These commands use [`dt-llm`](topics/dt-llm/), the topic pack for the topic of the paper. A topic pack holds a survey of the literature on a topic and control questions with known outcomes, and [the guide to the question loop](docs/question-loop.md) explains how to prepare one for your own topic.

### Run a campaign

A campaign can start from a posed question. The first command below drafts the statement of the problem and stops for your review, and the second command starts the campaign.

```bash
./qloop.sh expand --name first-run --qid Q001
./qloop.sh expand --name first-run --qid Q001 --approve --by alice --max-usd 200
```

A campaign can also start from a question of your own and the papers on which it builds.

```bash
python3 -m pip install -e engine/ramulus-v6
ramulus new ~/campaigns/my-problem --question question.md --baseline paper.pdf
ramulus review ~/campaigns/my-problem            # read the drafted problem
ramulus approve ~/campaigns/my-problem
ramulus root ~/campaigns/my-problem --headless   # run until closure or until you stop it
ramulus dashboard ~/campaigns/my-problem         # in a second terminal: show the tree
```

The code keeps the earlier name: the engine is `ramulus-v6`, and its command is `ramulus`. The [usage guide](engine/ramulus-v6/docs/USAGE.md) of the engine explains each step.

## What is in this repository

| Part of the paper | In this repository |
|---|---|
| Section 2, the system | [`engine/ramulus-v6/`](engine/ramulus-v6/) runs campaigns on a research tree. [`qloop/`](qloop/) and [`prompts/`](prompts/) pose questions |
| Section 3, the exact stretch factor | [`delaunay-stretch-factor/`](delaunay-stretch-factor/README.md) contains, for each of the two proofs, the document, the Lean formalization and the verification programs |
| Section 4, the posed questions | [`topics/dt-llm/`](topics/dt-llm/) is the topic pack for the topic of this section |

## Documentation

- [From the paper to the code](docs/code-map.md): the terms of the paper, the names in the code and the layout of the repository
- [The question loop](docs/question-loop.md): runs, spending limits, revision and your own topics
- [Configuration](docs/configuration.md): the settings in `config/loop.json`
- [The engine](engine/ramulus-v6/README.md): the [usage guide](engine/ramulus-v6/docs/USAGE.md), the [architecture](engine/ramulus-v6/docs/ARCHITECTURE.md) and the [problem packs](engine/ramulus-v6/problems/README.md)
- [The proofs](delaunay-stretch-factor/README.md): the two documents, the Lean formalizations and the verification programs

## Citation

If you use Ramulux, the proofs or the verification programs in your work, please cite the paper.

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

## Contributing and license

Bug reports and new topic packs are welcome; see [CONTRIBUTING.md](CONTRIBUTING.md). To report a security problem, please follow [SECURITY.md](SECURITY.md). Ramulux is released under the [Apache License 2.0](LICENSE).
