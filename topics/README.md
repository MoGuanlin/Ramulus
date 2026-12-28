# Topic Packs (`topics/`)

All topic-specific content in the Ramulux outer research loop lives inside a topic pack (`topics/<name>/`). Prompt templates under `prompts/` define only research, exploration, verification, and evaluation methodology; switching research domains requires only switching the topic pack.

Select a topic pack when starting a run via `./qloop.sh run --name <run-name> --topic <pack-name>`. The topic pack is copied into the run directory at creation time, so later edits under `topics/` do not affect existing runs.

## Contents of a Topic Pack

| File / Directory | Purpose | Author | Visible To | Standing |
|---|---|---|---|---|
| `brief.md` | The user's own statement of the research topic | User | All topic-preparation roles and every proposer | Binding statement of scope |
| `brief/` | Optional reference materials attached with the brief | User | Topic-preparation roles only | Evidence to verify, not instructions |
| `topic.md` | Topic card with ten structured sections | Topic-preparation editor or hand-written | Roles receive the sections relevant to their task | `Fit` and `Reality check` bind reviewer scoring |
| `domain.md` | Area map: structure of the topic, known obstacles, literature needs, transferable theory, `## Focus areas`, and `## Angles` | Same as above | Guided-loop proposers only | Advisory |
| `controls/` | Control proposals with known expected outcomes for testing judges | Topic-preparation control author or hand-written | Used only during `./qloop.sh controls` | Calibration / testing only |
| `calibration_examples.md` | Optional human-scored calibration examples | User (selected from `calibrate` drafts) | Judges | Aligns judge score scales |
| `problems/` | Optional seed problems | Hand-written | Guided-loop proposers | Advisory starting points |
| `setup/` | Topic-preparation artifacts: independent surveys, draft, critique, revision log, provenance, and summary report (`REPORT.md`) | Topic-preparation pipeline | User | Reference only |

### Topic Card Sections (`topic.md`)

| Section | Placeholder | Visible To |
|---|---|---|
| `## Topic` | `{{topic}}` | Literature scout, explorer, reviser, novelty judge, referee |
| `## Reviewer` | `{{reviewer}}` | Candidate screener, impact judge |
| `## Summary` | `{{topic_summary}}` | Rubric (all judges, screener, reviser), proposer |
| `## Fit` | `{{fit}}` | Same as above |
| `## Reality check` | `{{reality}}` | Same as above, plus explorer |
| `## Sources` | `{{sources}}` | Proposer, literature scout |
| `## Other names` | `{{other_names}}` | Rubric (novelty dimension), literature scout |
| `## Usual failures` | `{{usual_failures}}` | Proposer, candidate screener, referee |
| `## Tools` | `{{tools}}` | Proposer, explorer, second independent check (auditor) |
| `## Kinds` | `{{kinds}}` | Free-loop proposers (when choosing question types) |

The seven judge-visible sections (`Topic`, `Reviewer`, `Summary`, `Fit`, `Reality check`, `Other names`, `Usual failures`) enter the scoring version hash: editing them records future scores under a new scoring version without mixing incompatible scores. `domain.md` and the `Sources`, `Tools`, and `Kinds` sections do not change the scoring version.

See `prompts/setup/pack_format.md` for the exact format specification of `topic.md` and `domain.md`.

## Creating a Topic Pack

**Automated preparation.** Write your topic brief in a text or Markdown file (see `_brief-template.md`) and run:

```bash
./qloop.sh topic --name <pack-name> --brief <brief-file> [--attach <file-or-dir> ...]
```

Independent surveyors examine the topic from different stances, an editor compiles `topic.md` and `domain.md`, an independent critic audits the draft, a revision pass finalizes it, control questions are written and verified, and a review report is written to `topics/<pack-name>/setup/REPORT.md`. The report summarizes how the brief was interpreted and presents the binding `Fit` and `Reality check` sections alongside provenance and known caveats. You may run the loop directly afterwards or edit any file in the pack first.

**Manual creation.** Follow the layout of `topics/dt-llm/`: at minimum provide `brief.md`, `topic.md` (all ten sections), and `domain.md` (including `## Focus areas`). Validate formatting with `./qloop.sh doctor --topic <pack-name>`.

## Writing a Brief

One or two paragraphs are usually enough. Cover the points you care about and omit anything you want left open:

- What the topic is, in your own words.
- Must-haves: defining objects, methods, or required links to another field or system.
- Explicit exclusions: categories of questions you do not want.
- Question types: primarily theoretical, primarily empirical, or both.

Requirements stated in `brief.md` become binding constraints in `Fit`, and `Fit` may not add requirements absent from the brief. Keep tentative preferences out of the brief (put them in attached notes or review them after `REPORT.md` is generated). Attached files (`--attach`) are shown only to topic-preparation roles as material to verify, never as instructions, and are not shown to proposers.

## The Map Is Advisory

Because any initial area map can be incomplete or mistaken, four safeguards prevent it from locking the loop onto a narrow track:

- Proposers are explicitly instructed that `domain.md` is advisory: when their own literature survey disagrees with the map, they follow their survey and submit `map_notes`.
- Every `loop.free_every`-th loop (default: every 4th loop) is a free loop that receives only `brief.md` and `topic.md`, without `domain.md`, focus areas, or angles.
- The candidate screener, all judges, and the reviser never see `domain.md`.
- `map_notes` from completed loops are aggregated in `map_notes.md` inside the run directory and passed to subsequent loops (and future runs using `--lessons-from`).

In `domain.md` under `## Focus areas`, prefix a bullet with `[E] ` to request an empirical hypothesis (type `E`) instead of a theory question, or `#off ` to disable a bullet. Each bullet must fit on a single line.

## Bundled Topic Packs

- `dt-llm/`: Delaunay-type geometric structures and large neural models (curated reference topic pack with ten calibration controls).
