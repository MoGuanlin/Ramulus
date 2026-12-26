<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/banner-dark.svg">
    <img src="assets/banner-light.svg" width="100%" alt="Ramulus: a multi-agent system for sustained research, from first idea to closure">
  </picture>
</h1>

<table align="center">
  <tr>
    <th align="left">Paper</th>
    <td><a href="https://arxiv.org/abs/2612.41435">arXiv:2612.41435</a> · <a href="https://arxiv.org/pdf/2612.41435">PDF</a></td>
  </tr>
  <tr>
    <th align="left">Code</th>
    <td><a href="https://github.com/MoGuanlin/Ramulus/archive/refs/heads/main.zip">The whole repository</a> (ZIP,&nbsp;7&nbsp;MB)</td>
  </tr>
  <tr>
    <th align="left">Proofs</th>
    <td>
      <a href="https://github.com/MoGuanlin/Ramulus/releases/download/v1.0/proof_chains.pdf">First proof</a> (PDF,&nbsp;101&nbsp;pages)<br>
      <a href="https://github.com/MoGuanlin/Ramulus/releases/download/v1.0/proof_direct.pdf">Second proof</a> (PDF,&nbsp;115&nbsp;pages)<br>
      <a href="https://github.com/MoGuanlin/Ramulus/releases/download/v1.0/delaunay-stretch-factor.zip">Both proofs with LaTeX sources and verification programs</a> (ZIP,&nbsp;6&nbsp;MB)
    </td>
  </tr>
</table>

<p align="center">
  <a href="https://github.com/MoGuanlin/Ramulus/actions/workflows/ci.yml"><img alt="CI status" src="https://github.com/MoGuanlin/Ramulus/actions/workflows/ci.yml/badge.svg"></a>
  <a href="https://github.com/MoGuanlin/Ramulus/releases/latest"><img alt="Latest release" src="https://img.shields.io/github/v/release/MoGuanlin/Ramulus?label=release"></a>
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

**Ramulus** is a multi-agent system for sustained research. It keeps each line of research in a tree of claims that an ordinary program maintains, so the research continues from one agent to the next and from one campaign to the next. Ramulus also starts lines of research: from one paragraph that describes a topic, it poses research questions and assesses each question after a first attempt to answer it.

This repository contains the source code of Ramulus, its two proofs of the exact stretch factor of planar Delaunay triangulations, and the programs that verify the numerical steps of these proofs. The paper is [*Ramulus: A Multi-Agent System for Sustained Research, from First Idea to Closure*](https://arxiv.org/abs/2612.41435) by Guanlin Mo, Kangke Cheng and Hu Ding, University of Science and Technology of China.

<sub>*Ramulus* is Latin for a small branch. The figure at the top is the research tree of the campaign that completed the first proof below. The filled nodes hold the claims that the closing claim uses.</sub>

## Results

1. **A long-open problem, closed.** Ramulus determined the worst-case stretch factor of planar Delaunay triangulations, a problem that had been open for nearly four decades. The best known bounds were 1.5932 from below and 1.5949 from above. Ramulus proved in two different ways that the value is exactly **1.5934986…**
2. **Research questions, posed from a topic.** Ramulus posed ten research questions on the use of Delaunay triangulations and their generalizations to analyse the representations of large models. It gave each question a first attempt, and four judge agents then scored the question together with the record of its attempt. Four questions were answered in the first attempt.
3. **A complete study, grown from a posed question.** A campaign on one of these questions produced CapCert, a study of dense retrieval. For a given query, CapCert either finds a query vector that retrieves the whole answer set or certifies, in exact arithmetic, that no such vector exists. At 64 bytes per document, a 32-dimensional half-precision index can return the whole answer set for only 23–26% of the 1,670 multi-answer queries of the QUEST benchmark, depending on the encoder, whereas a 512-dimensional binary index can return it for all of them.

### The exact stretch factor of planar Delaunay triangulations

A Delaunay triangulation joins a finite set of points in the plane into triangles whose circumcircles contain no point of the set in their interior. Its stretch factor is the largest ratio, over all pairs of points, between the length of the shortest path along its edges and the straight-line distance. The worst-case stretch factor is the smallest number that the stretch factor of no Delaunay triangulation exceeds.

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
| Document | [`proof_chains.pdf`](https://github.com/MoGuanlin/Ramulus/releases/download/v1.0/proof_chains.pdf), 101 pages | [`proof_direct.pdf`](https://github.com/MoGuanlin/Ramulus/releases/download/v1.0/proof_direct.pdf), 115 pages |
| Approach | Through chains of disks, the approach by which the best bounds had been proved since 2011 | Directly on the triangulations, without chains of disks. It also shows that no finite point set attains the value |
| Campaigns | Two: one found a candidate for the exact value, and the next started from its claims and proved the value | One, which received only one claim of the first proof, the claim that defines the value |
| Research tree | 26 nodes on 9 routes (later campaign) | 44 nodes on 10 routes |
| Agent tasks | 73, of which 21 were checks (later campaign) | 137, of which 42 were checks |

We have checked both proofs, and their numerical steps are verified with interval arithmetic. You can [run the verification programs](#check-the-proofs) in a few minutes without an API key.

While this work was in progress, we learned that Yutong Ai had independently posted [a proof of the same value](https://doi.org/10.5281/zenodo.25481249). Remark 1 of the paper discusses how that proof relates to our two proofs.

### The same tasks without Ramulus

We gave the two problems on the stretch factor to the language model alone, in the web interface of ChatGPT and as a single agent. All four answers report the lower bound 1.5934986…, and none proves the upper bound. The table lists the upper bounds.

| Upper bound | Problem of the first proof | Problem of the second proof |
|---|---|---|
| GPT-6.3 Astra Pro, web interface | slightly below 1.5949 | 1.75 |
| GPT-6.3 Astra, single agent | slightly below 1.5949 | 1.8 |
| **Ramulus** | **1.5934986…** | **1.5934986…** |

On three of the posed questions, a single agent and a short campaign of Ramulus both claimed an answer. The answers of the short campaigns passed two independent checks on all three questions, and the answers of the single agents passed both checks on none. In both comparisons, the single agent and the agents of Ramulus used the same language model.

## How it works

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/system-dark.svg">
    <img src="assets/system-light.svg" width="100%" alt="How Ramulus works. Top: from a paragraph on a topic, several loops pose candidate questions, give each a first attempt, check the attempt, score the question, and can then revise it. Bottom: agents send reports to the engine, an ordinary program that tests the reports against rules and is the only writer of the research tree.">
  </picture>
</p>

- **The question loop.** Each loop poses one question on the topic, gives it a first attempt, has the attempt checked, and lets four judge agents score the question together with the record of its attempt. The loop can then revise its question in the light of this record and of the scores, and the revised question passes through the same steps. Revision is off by default, and [the guide to the question loop](docs/question-loop.md#let-a-loop-revise-its-question) explains how to use it.
- **The research tree.** The root holds the problem: the question, the condition under which it counts as closed, and the sources that are accepted as proved. Every other node holds one claim, the proof or refutation that an agent wrote for it, and the report of its check.
- **A new agent for every task.** A selector proposes the next claim, a prover proves or refutes it, and a checker tries to refute the proof. A new selector then reads the tree and extends the route, returns to an earlier node, or ends the route. The root agent schedules the tasks, but it writes no claims and takes no decisions on routes.
- **The engine.** The agents never write to the tree. They send reports to the engine, an ordinary program that contains no language model. It tests each report against the rules of the campaign before it accepts the report, and it enforces 299 rules in its code or through the permissions of the agents.
- **Rules for long campaigns.** Every route is reviewed at every third node. The difficulty of the problem and repeated failures are not accepted as grounds for ending a route. No agent can change the closure condition, and a campaign runs until an established claim meets this condition or the user stops it.
- **The role of people.** The user describes the topic, chooses the accepted sources, writes or approves the statement of each problem, and chooses the question for a full campaign.

[From the paper to the code](docs/code-map.md) lists where each of these parts is implemented.

## Quickstart

```bash
git clone https://github.com/MoGuanlin/Ramulus.git
cd Ramulus
python3 -m venv .venv && source .venv/bin/activate
```

### Check the proofs

This step needs Python 3.11 or later and no API key.

```bash
python3 -m pip install -r delaunay-stretch-factor/verification/requirements.txt
./delaunay-stretch-factor/verify_all.sh
```

The script runs the 14 programs that verify the numerical steps of the two proofs, which takes a few minutes. The [guide to the proofs](delaunay-stretch-factor/README.md) names the sections that use each program.

### Set up Ramulus

Ramulus runs on Linux and macOS with Python 3.10 or later, and its own code needs only the Python standard library. Its agents run in the [Codex CLI](https://github.com/openai/codex), version 0.177.1 or later, with an API key.

```bash
cp config/secrets.env.example config/secrets.env   # then set CODEX_API_KEY in this file
chmod 600 config/secrets.env
./qloop.sh doctor --live                           # check the setup with a few short calls
```

> [!IMPORTANT]
> The agents run shell commands and download files, and no spending limit is set by default. Use an API key that has a spending limit, pass `--max-usd` to every run, and run long campaigns in a container or a virtual machine. [SECURITY.md](SECURITY.md) gives the details.

### Pose questions on a topic

For a first run, set `models.default` to `gpt-6.2-sol` in [`config/loop.json`](config/loop.json). One loop without a short campaign is then estimated at about 4 US dollars.

```bash
./qloop.sh run --name first-run --loops 1 --explore-with explorer --max-usd 10
./qloop.sh status --name first-run
./qloop.sh show Q001 --name first-run
```

With the default settings, the model is `gpt-6.3-astra`, the first attempt at a theoretical question includes a short campaign, and one loop is estimated at about 120 US dollars. The command `./qloop.sh plan --loops 1` prints the tasks and the estimated cost without starting a run. These commands use the topic pack [`dt-llm`](topics/dt-llm/), which is on the topic of the paper. [The question loop](docs/question-loop.md) explains how to pose questions on your own topic.

### Run a campaign

A campaign can start from a posed question. The first command drafts the statement of the problem and stops for your review, and the second command starts the campaign.

```bash
./qloop.sh expand --name first-run --qid Q001
./qloop.sh expand --name first-run --qid Q001 --approve --by alice --max-usd 200
```

A campaign can also start from your own question and the papers that it builds on.

```bash
python3 -m pip install -e engine/ramulus-v6
ramulus new ~/campaigns/my-problem --question question.md --baseline paper.pdf
ramulus review ~/campaigns/my-problem            # read the drafted problem
ramulus approve ~/campaigns/my-problem
ramulus root ~/campaigns/my-problem --headless   # run until closure or until you stop it
ramulus dashboard ~/campaigns/my-problem         # in a second terminal: show the tree
```

The [usage guide](engine/ramulus-v6/docs/USAGE.md) of the engine explains each step.

## What is in this repository

| Part of the paper | In this repository |
|---|---|
| Section 2, the system | [`engine/ramulus-v6/`](engine/ramulus-v6/) runs campaigns on a research tree. [`qloop/`](qloop/) and [`prompts/`](prompts/) pose questions |
| Section 3, the exact stretch factor | [`delaunay-stretch-factor/`](delaunay-stretch-factor/README.md) contains the two proofs in PDF and LaTeX, the statements of the problems and the verification programs |
| Section 4, the posed questions | [`topics/dt-llm/`](topics/dt-llm/) is a topic pack on the topic of this section |

## Documentation

- [From the paper to the code](docs/code-map.md): the terms of the paper, the names in the code and the layout of the repository
- [The question loop](docs/question-loop.md): runs, spending limits, revision and your own topics
- [Configuration](docs/configuration.md): the settings in `config/loop.json`
- [The engine](engine/ramulus-v6/README.md): the [usage guide](engine/ramulus-v6/docs/USAGE.md), the [architecture](engine/ramulus-v6/docs/ARCHITECTURE.md) and the [problem packs](engine/ramulus-v6/problems/README.md)
- [The proofs](delaunay-stretch-factor/README.md): the documents, the statements of the problems and the verification programs

## Citation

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

Bug reports and new topic packs are welcome; see [CONTRIBUTING.md](CONTRIBUTING.md). To report a security problem, see [SECURITY.md](SECURITY.md). Ramulus is available under the [Apache License 2.0](LICENSE).
