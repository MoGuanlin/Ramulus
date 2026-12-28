# From the paper to the code

This page relates the terms of the paper ([arXiv:2612.41435](https://arxiv.org/abs/2612.41435)) to the names in the code, and it describes the layout of the repository.

## Terms

| Term in the paper | Name in the code |
|---|---|
| Question loop | `qloop`, also called the outer loop. The commands start with [`./qloop.sh`](../qloop.sh) |
| Campaign | A campaign folder of the engine in [`engine/ramulus-v6/`](../engine/ramulus-v6/), also called the inner engine. The commands start with `ramulus` |
| Research tree | `exploration_tree/` in the campaign folder, with an overview in `TREE.md` and one file per node, `nodes/NXXXX.md` |
| Problem, closure condition, accepted sources | The problem pack of a campaign: the question, the closure criteria and the baseline documents |
| Claim, route | A node, and a path of nodes from the root |
| Selector | The role `route_selector` |
| Prover | The role `constructor` |
| Checker | The role `checker` |
| Root agent | The root coordinator, started by `ramulus root` |
| Engine | [`engine/ramulus-v6/ramulus/engine/`](../engine/ramulus-v6/ramulus/engine/), the only writer of the tree |
| First attempt by a single agent, by a short campaign | The explorer, and the inner probe |
| Checks of a first attempt | The checker, and the second check by the auditor |
| Judges | The judges `impact`, `novelty`, `feasibility` and `referee` in [`prompts/judges/`](../prompts/judges/) |
| Revision of a question after the scoring | The role `reviser` with the prompt [`prompts/reviser.md`](../prompts/reviser.md). It runs only if `loop.rounds` is above 0, and the default is 0 |
| Recommended question | A question marked as deliverable on the leaderboard |
| Full campaign on a posed question | An expansion, started by `./qloop.sh expand` |

The statement of a problem is drafted by one more role, `problem_setup`, and the user reviews and approves the draft.

## The rules of a campaign

The rules are listed in [`rules.json`](../engine/ramulus-v6/ramulus/protocol/rules.json). There are 510 of them. The engine enforces 299: 264 in its code and 35 through the permissions of the agents. The other 211 are instructions in the prompts. The command `ramulus rules` prints these numbers, and `ramulus rules --id RULE` shows one rule and how it is enforced.

## Sections of the paper

| Section | In this repository |
|---|---|
| 2 and Appendix A, the system | [`engine/ramulus-v6/`](../engine/ramulus-v6/), [`qloop/`](../qloop/), [`prompts/`](../prompts/) and [`config/`](../config/) |
| 3, the exact stretch factor | [`delaunay-stretch-factor/`](../delaunay-stretch-factor/README.md): for each of the two proofs, the document, the Lean formalization and the verification programs. The folder `problems/` holds the statements of the problems and the list of accepted sources |
| 4, the posed questions | [`topics/dt-llm/`](../topics/dt-llm/): a topic pack on the topic of this section |

## Layout of the repository

```text
ramulux/
├── qloop.sh                  entry point of the question loop
├── qloop/                    the question loop: proposals, first attempts, checks, judges
├── prompts/                  prompts of the question loop, independent of the topic
│   ├── judges/               the four judges
│   ├── setup/                preparation of a topic pack
│   └── inner/                handover of a question to a campaign, and its report
├── topics/                   topic packs, with dt-llm as an example
├── config/
│   ├── loop.json             settings, models, prices and cost estimates
│   └── secrets.env.example   template of the file for the API key
├── engine/
│   ├── ENGINE.json           version and hash of the engine
│   └── ramulus-v6/           the engine that runs campaigns, with its own guides
├── delaunay-stretch-factor/  the two proofs with their Lean formalizations and verification programs
├── docs/                     this page, and guides to the question loop and its settings
└── assets/                   figures of the README
```
