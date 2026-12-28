# Prompt Templates

This directory contains the prompt templates for every agent in the Ramulux outer research loop (`qloop`). All templates are topic-agnostic: they specify research methodology only, while topic-specific context is injected via placeholders (such as `{{fit}}` and `{{reality}}`) from a topic pack under `topics/<name>/` (see `topics/README.md`). Subdirectory `setup/` holds templates for `./qloop.sh topic` (automated topic-pack preparation), and `inner/` holds handoff templates for the inner proof-search engine.

All templates are plain Markdown files. HTML comments (`<!-- ... -->`) are stripped before prompts are sent to models. This `README.md` is documentation for operators and is never sent to models.

## What Determines the Scoring Version

| File | Role | Produces a new scoring version? |
|---|---|---|
| `rubric.md` | Scoring rubric: dimensions, anchor scales, selection score formula, and deliverable gates | Yes |
| `judges/<name>.md` | Individual judge definition: scored dimensions, sample count, weight, visible record sections, required facts, vetoes, and per-judge model/effort/search overrides | Yes |
| Seven judge-visible sections of `topic.md` | `Topic`, `Reviewer`, `Summary`, `Fit`, `Reality check`, `Other names`, `Usual failures` injected into the rubric and judge prompts | Yes |
| Topic pack `calibration_examples.md` | Human-scored calibration examples shown to judges before scoring | Yes |
| Topic pack `domain.md` and `topic.md` sections `Sources`, `Tools`, `Kinds` | Shown only to proposing, scouting, exploration, and verification roles | No |
| `proposer.md`, `screen.md`, `sharpen.md`, `scout.md`, `explorer.md`, `checker.md`, `auditor.md`, `reviser.md` | Candidate generation, screening, sharpening, literature scouting, exploration, checks, and revision | No (though they govern the proposals and evidence judges evaluate) |

The `scoring_version` hash is computed from the rendered rubric, judge prompts, and calibration examples (after filling topic placeholders and stripping HTML comments and extra whitespace), together with each enabled judge's resolved model, effort level, and search setting. Changing the topic pack or editing any of the seven judge-visible sections of `topic.md` produces a new scoring version. Run `./qloop.sh prompts --topic <pack>` to inspect the scoring version for a given topic pack.

The overall `prompts_version` hash is computed over the main prompt templates alone. Screening (`screen.md`) uses part of the rubric and judge runtime settings, but it is not a scoring judge: editing `screen.md` does not change `scoring_version`, and screening scores are not recorded as proposal scores. Scores are stored per scoring version so changes to judges or models never mix incompatible scores, and `./qloop.sh calibrate` compares scoring versions side by side against human reviews. Changes to comments, trailing whitespace, or extra blank lines do not alter version hashes.

## Scoring Rubric (`rubric.md`)

The YAML front matter (between `---` lines) defines two fields:

- `score:` Formula computing the selection score used to rank proposals, pick which version a loop revises, and decide when to stop revising. Supports a single dimension (`O`), a weighted sum (`0.6*O + 0.2*I + 0.2*T`), or a weighted geometric mean (`geo(0.4*S, 0.4*I, 0.2*F)`). Weights are normalized automatically and the score remains in `[1, 10]`. A geometric mean prevents a high score on one dimension from compensating for a low score on another. The default formula weights problem stakes (`S`, 40%), first-step impact (`I`, 40%), and topic fit (`F`, 20%), while novelty (`N`) and tractability (`T`) act as gates. Overall (`O`) is kept outside the selection score as a sanity check.
- `gates:` Comma-separated minimum per-dimension scores required for a proposal to be marked deliverable. The default is `S >= 7, I >= 7, F >= 6, P >= 6, N >= 5, T >= 5`. Gates affect deliverable status only, not ranking or revision. Proposals with an active referee fatal-flaw veto, questions already answered in the literature, or ill-posed questions are also excluded from deliverables.

In the body, each dimension starts with `## <CODE> — <Name>` (single uppercase letter code, e.g. `## F — Fit`) and runs until the next heading. Text before the first dimension is the general introduction read by every judge, covering:

- Two-level structure: `PROBLEM` (what practice or a field needs solved, scored by `S`) and `QUESTION` (the concrete first step to answer, scored by `I`, `N`, `T`, `P`). `CONJECTURE` is the proposer's guess and is not scored; `ADVANCE` is a claim to test.
- Topic context and reality check: `{{topic_summary}}`, `{{fit}}`, and `{{reality}}` are injected at the top of the rubric. Proposals that become trivial, degenerate, vacuous, or worse than simple baselines under realistic conditions are capped at `F <= 4`.
- Three exploration states: `settled` (scored together with its verified answer; `I` reflects the answer obtained, `N` reflects the prior literature before exploration, `T = 10`), `only the conjecture settled` (scored as an open question with a partial result), and `open`. Judges must verify rather than assume both novelty and proof/experiment soundness, noting that automated checks are performed by models without human verification.
- Dimension independence: each dimension is scored strictly on its own evidence.

The seven built-in dimensions are `O` (Overall), `S` (Stakes of the problem), `I` (Impact of the answer), `N` (Novelty), `T` (Tractability), `F` (Fit), and `P` (Precision). Each judge receives only the dimensions it scores; human review sheets include all dimensions. To add a dimension, add a `## <CODE> — <Name>` section to `rubric.md` and list `<CODE>` in at least one judge's `dimensions` field (`./qloop.sh prompts` validates coverage of every dimension referenced in `score` or `gates`).

## Judges (`judges/<name>.md`)

The filename stem is the judge's name. Front matter keys:

| Key | Example | Meaning |
|---|---|---|
| `dimensions` | `N, P` | Rubric dimensions scored by this judge |
| `samples` | `1` | Independent scoring calls averaged per proposal |
| `weight` | `1` | Weight when merging a dimension across multiple judges |
| `sees` | `question, scout, exploration` | Record sections visible to the judge: `question` (always included), `scout`, `exploration`, `motivation` |
| `facts` | `searches_run, closest_prior_work, difference` | Required fact fields placed before scores in the JSON schema and stored in scoring records |
| `vetoes` | `fatal_flaw` | Comma-separated veto names this judge may issue; adds `"vetoes"` and `"veto_reason"` to the output JSON. A majority of `"yes"` samples activates the veto and marks the proposal non-deliverable |
| `online` | `true` | Override whether web search is enabled for this judge (defaults to `web_search.judge`) |
| `model`, `effort` | `gpt-6.2-sol`, `high` | Per-judge model and reasoning-effort overrides (priced using that model) |
| `enabled` | `false` | Temporarily disable a judge without deleting its file |

Supported placeholders in judge bodies:

| Placeholder | Expansion |
|---|---|
| `{{question}}` | Formatted proposal card (required) |
| `{{record}}` | Literature scout and exploration/check record according to `sees`, ending with `STATE OF THE QUESTION AFTER THE CHECKS: ...` (or `"Not shown to you."`) |
| `{{rubric}}` | Rubric introduction plus only this judge's dimensions |
| `{{output_format}}` | Generated JSON schema containing `facts`, `scores`, `confidence`, `reasons`, optional `vetoes`/`veto_reason`, and `suggestions` (required) |
| `{{calibration_examples}}` | Topic pack `calibration_examples.md` prefixed with a short note, or empty if absent |
| `{{topic}}`, `{{reviewer}}`, `{{usual_failures}}`, etc. | Sections of `topic.md` (see Topic Placeholders below). Judges cannot use `{{domain}}` or `{{focus}}` |
| `{{judge_name}}`, `{{dimensions}}` | Judge name and scored dimensions |
| `{{time_rule}}` | Time-limit / stuck-detection rule generated from config |
| `{{network_rule}}` | Search and sandbox network policy for this judge |

Unknown placeholders raise an error rather than being sent verbatim.

The four built-in judges run one sample each with web search enabled and shell networking disabled:

- `impact` (`S, I, F, O`): evaluates who needs the problem solved (`who_needs_it`), current workarounds (`workaround_today`), verified evidence (`need_evidence`), share settled by the first step (`share_of_problem`), concrete path to impact (`impact_path`), realistic headline result (`headline`), comparable published work (`comparable_result`), plus `ingredient_test`, `link_test`, and `reality_check` (starting with `survives`, `survives in part`, or `fails`; `fails` caps `F <= 4`).
- `novelty` (`N, P`, `online: true`): runs independent searches across vocabularies, recording `searches_run`, `closest_prior_work`, `difference`, `same_question_elsewhere`, and `premise_problems`. Scores `N` against pre-exploration literature and `P` from the proposal alone.
- `feasibility` (`T, O`): evaluates the exploration record, recording `exploration_shows`, independent `state_of_question` (`settled`, `only the conjecture settled`, or `open`), `premise_risk`, `first_step`, `main_obstacle`, and `likely_progress`.
- `referee` (`O, S, I, N, T, F, P`, `vetoes: fatal_flaw`): acts as an adversarial top-venue referee, recording `most_serious_flaw`, `reality_check`, `closest_prior_work`, `weakest_link`, `overclaim`, and `what_would_change_my_mind`. May issue a `fatal_flaw` veto only with concrete evidence for one of four defects: already answered in the literature (with citation), fails the reality check (with numbers), depends on a false factual claim (naming the claim and correction), or a settled claim with a concrete gap in the proof/counterexample/experiment.

To add a judge, copy an existing file in `judges/`, rename it, and edit its front matter and prompt body.

## Proposal Card and Exploration Record

All roles receive the proposal via `{{question}}` using these exact field labels:

```text
TITLE: ...
PROBLEM (what practice or a field needs solved; as stated by the proposer, not checked): ...
QUESTION (the first step: this is what is to be answered): ...
TYPE: ...
CONJECTURE (the proposer's guess at the answer; it is not part of the question): ...
ADVANCE (the proposer's account of what an answer would do for the problem; a claim to test): ...
BEST KNOWN RESULTS (as given by the proposer; not checked):
CONTEXT (facts that show the need is real and that support the links the topic requires, as given by the proposer; not checked):
PROPOSER'S OWN RESULTS (obtained while preparing the proposal; not checked unless the record says so):   # when present
MOTIVATION (from the proposer): ...   # only when motivation is included
```

The exploration record (`{{record}}`) includes the scout's problem check, exploration outcome, conjecture fate, empirical result, implications for the problem, verification of proposer's own results, and check verdicts, ending with a terminal summary line:

| Outcome state | Terminal line pattern |
|---|---|
| Settled, two checks | `STATE OF THE QUESTION AFTER THE CHECKS: settled. The explorer claims to have answered the question, the first check confirmed this, and so did the second, independent check. ...` |
| Settled, one check | `... settled. The explorer claims to have answered the question, and one independent check confirmed this. ...` |
| Settled, unchecked | `... settled according to the explorer. The claim was not checked.` |
| Disputed | `... disputed. ... the second, independent check found a gap (see above). Treat the answer as unproven unless you can settle the disagreement yourself.` |
| Conjecture only | `... only the conjecture is settled. What was established concerns the proposer's guess at the answer; the question itself is still open.` |
| Already answered | `... already answered in the literature (see above).` |
| Ill-posed | `... the literature scout judged the question ill-posed (see above).` |
| Open | `... open.` (plus `A claim of the explorer was rejected by the check (see above).` if a claim was rejected) |

## Calibration Examples and Prompt Iteration

Human-scored calibration examples live in `topics/<pack>/calibration_examples.md` (format documented inside that file). `./qloop.sh calibrate` drafts candidate examples in `runs/<run>/calibration/suggested_examples.md`, and examples used in calibration are automatically excluded from agreement statistics for that scoring version.

Typical workflow for iterating on scoring prompts:

```bash
cp -r prompts /tmp/prompts-test
./qloop.sh prompts --dir /tmp/prompts-test
./qloop.sh rescore --prompts /tmp/prompts-test
./qloop.sh controls --prompts /tmp/prompts-test
./qloop.sh calibrate
```

Guidelines:
- Change one variable at a time so effects remain attributable.
- Do not hard-code specific question answers into judge prompts; use `calibration_examples.md` to convey human scoring anchors.
- Keep a held-out subset of human-reviewed proposals to avoid overfitting scoring prompts.
- Remember that `screen.md` ranks candidates on `S`, `I`, and `F`, and `reviser.md` revises against the rubric—any bias encoded in `rubric.md` will be amplified across loops.
- Edit topic-specific criteria (`Fit`, `Reality check`, etc.) in `topics/<pack>/topic.md`, not in `prompts/`.

## Pipeline Role Prompts

The non-judge pipeline prompts do not affect `scoring_version`. Preserve all JSON keys and terminal verdict formats parsed by `qloop`:

- `proposer.md`: outputs `candidates` (`title`, `problem`, `question`, `type`, `conjecture`, `share`, `scale`, `objection`, `move`), `discarded` (`title`, `reason`), and `map_notes` (`kind` in `wrong | doubtful | missing | confirmed`, `about`, `evidence`; up to 5 entries). Working file `GAPS.md` is saved as proposer notes.
- `screen.md`: outputs `ranking` (`candidate`, `S`, `I`, `F`, `objection`, `to_strengthen`), `pick`, and `advice`.
- `sharpen.md`: outputs `questions` (single-element list with `title`, `problem`, `statement`, `conjecture`, `advance`, `type`, `known`, `context`, `progress`, `why`, `move`, `from_candidate`).
- `scout.md`: outputs `verdict` (`ANSWERED | POSED_OPEN | PARTIAL | NEW | ILL_POSED`), `summary`, `closest`, `problem_check` (`need`, `unmet`, `note`), `premise_check`, `sources`, and `issues`.
- `explorer.md`: maintains `REPORT.json` incrementally and outputs the same JSON with `outcome` (`SETTLED | CONJECTURE_ONLY | KNOWN | PARTIAL | NO_PROGRESS`), `summary`, `answer`, `conjecture`, `experiment`, `evidence`, `for_the_problem`, `progress_check`, `partial_results`, `experiments`, `obstacles`, `ways_in`, `difficulty`, and `suggestions`.
- `checker.md`: ends with `CHECK: CONFIRMED`, `CHECK: CONJECTURE_ONLY`, or `CHECK: REJECTED`.
- `auditor.md`: ends with `AUDIT: CONFIRMED` or `AUDIT: GAP`. Does not see the first check.
- `reviser.md`: outputs `action` (`REVISE | DROP`), `diagnosis`, and `questions` (same fields as `sharpen.md` plus `change_note`).

Available placeholders per pipeline role (in addition to the ten topic placeholders below):

| Prompt | Placeholders |
|---|---|
| `proposer.md` | `{{brief}}`, `{{domain}}`, `{{focus}}`, `{{angle}}`, `{{seed_problem}}`, `{{map_notes}}`, `{{existing_questions}}`, `{{lessons}}`, `{{task_number}}`, `{{task_count}}`, `{{kind_rule}}`, `{{compute_note}}`, `{{n_candidates}}`, `{{time_rule}}`, `{{network_rule}}` |
| `screen.md` | `{{candidates}}` (required), `{{n_candidates}}`, `{{rubric}}`, `{{time_rule}}`, `{{network_rule}}` (no `{{domain}}` or `{{focus}}`) |
| `sharpen.md` | `{{brief}}`, `{{domain}}`, `{{focus}}`, `{{candidates}}` (required), `{{screen}}`, `{{proposer_notes}}`, `{{existing_questions}}`, `{{lessons}}`, `{{avoid}}`, `{{n_candidates}}`, `{{kind_rule}}`, `{{compute_note}}`, `{{time_rule}}`, `{{network_rule}}` |
| `scout.md` | `{{question}}`, `{{proposer_notes}}`, `{{time_rule}}`, `{{network_rule}}` |
| `explorer.md` | `{{question}}`, `{{scout_report}}`, `{{previous_attempts}}`, `{{proposer_notes}}`, `{{time_rule}}`, `{{data_note}}`, `{{network_rule}}` |
| `checker.md` | `{{question}}`, `{{claim_outcome}}` (required), `{{claim_answer}}`, `{{claim_summary}}`, `{{claim_evidence}}`, `{{time_rule}}`, `{{network_rule}}` |
| `auditor.md` | `{{question}}` (required), `{{claim_answer}}`, `{{claim_summary}}`, `{{claim_evidence}}`, `{{time_rule}}`, `{{network_rule}}` |
| `reviser.md` | `{{question}}`, `{{record}}`, `{{judgements}}`, `{{lineage}}`, `{{rubric}}`, `{{n_variants}}`, `{{proposer_notes}}`, `{{compute_note}}`, `{{time_rule}}`, `{{network_rule}}` (no `{{domain}}` or `{{focus}}`) |

`{{proposer_notes}}` loads `runs/<run>/questions/<id>/proposer_notes.md` (truncated at 200 KB with a notice, or `"(the proposer left no notes)"` for imported/control questions; unavailable to judges).

`{{time_rule}}` is generated from `timeout_minutes` and `stop.stuck_minutes`:
- Unlimited time with stuck detection (default): `"There is no time limit: take the time the work needs. The only automatic stop is for a task that has shown no activity of any kind for <M> minutes, which is taken to mean that it is stuck."`
- Unlimited time without stuck detection (`stuck_minutes: null`): `"There is no time limit: take the time the work needs."`
- Fixed timeout (`timeout_minutes` set): `"You have about <N> minutes of wall-clock time; the task is ended without warning when they run out."` (`N = max(5, timeout - 5)`).

## Topic Placeholders

A topic pack's `topic.md` has ten `## <Section>` headings. Each section's prose is collapsed into a single paragraph (`Topic` and `Reviewer` also strip a trailing period so they fit inline in sentences). Every role and `rubric.md` can reference these placeholders:

| `topic.md` section | Placeholder | Included in `scoring_version` |
|---|---|---|
| `Topic` | `{{topic}}` | Yes |
| `Reviewer` | `{{reviewer}}` | Yes |
| `Summary` | `{{topic_summary}}` | Yes |
| `Fit` | `{{fit}}` | Yes |
| `Reality check` | `{{reality}}` | Yes |
| `Sources` | `{{sources}}` | No |
| `Other names` | `{{other_names}}` | Yes |
| `Usual failures` | `{{usual_failures}}` | Yes |
| `Tools` | `{{tools}}` | No |
| `Kinds` | `{{kinds}}` | No |

Additional topic-pack placeholders are scoped by role: `{{brief}}`, `{{domain}}`, `{{focus}}`, `{{angle}}`, and `{{seed_problem}}` are available to `proposer.md` and `sharpen.md` (`{{map_notes}}` to `proposer.md` only). `screen.md`, judges, and `reviser.md` cannot reference `{{domain}}` or `{{focus}}`, enforcing the rule that reviewers never see the area map. Topic-pack values are filled in a single pass without recursive expansion (double curly braces are disallowed in topic pack prose).

## Free Loops and Map Notes

Every `loop.free_every`-th loop (default: every 4th loop) runs without the area map so proposers can surface directions the map missed or challenge faulty assumptions:

| Placeholder | Free-loop expansion |
|---|---|
| `{{domain}}` | Notice stating no map is provided on purpose and instructing the proposer to survey independently |
| `{{focus}}` | Notice instructing the proposer to choose the highest-impact unsolved problem in the topic |
| `{{angle}}` | `"(no particular angle)"` |
| `{{seed_problem}}` | `"None: propose freely within the area."` |
| `{{map_notes}}` | `"None: this loop is given no map."` |
| `{{kind_rule}}` | Free choice of question kind followed by the `Kinds` section of `topic.md` |

In guided loops, `{{map_notes}}` aggregates notes submitted by earlier proposers in the same run (plus any `--lessons-from` runs using the same topic pack), ordered `wrong`, `doubtful`, `missing`, `confirmed`, `note` (newest first within each kind, capped at 20 items / 6,000 characters).

## Topic-Setup Prompts (`setup/`)

`./qloop.sh topic` uses the ten templates in `prompts/setup/`. They do not affect `prompts_version` or `scoring_version`, and are copied into `topics/<pack>/setup/prompts/` when creating a pack.

| File | Role |
|---|---|
| `surveyor.md` | Step 1: independent survey from one stance, writing 14-section `SURVEY.md` |
| `stances.md` | Survey stances (`## <name>` sections: default `practice`, `theory`, `outside`; minimum two sections) |
| `editor.md` | Step 2: synthesizes surveys into draft `topic.md`, `domain.md`, and `PROVENANCE.md` |
| `critic.md` | Step 3: independently audits the draft, producing `CRITIQUE.md` and structured JSON verdicts |
| `revise.md` | Step 4: applies one revision pass, writing final `topic.md`, `domain.md`, updated `PROVENANCE.md`, and `CHANGES.md` |
| `controls.md` | Step 5: authors calibration controls across the types in `control_types.md` |
| `controls_check.md` | Step 6: independently verifies and repairs each control in place |
| `report.md` | Step 7: writes the human-review report `REPORT.md` |
| `pack_format.md` | Shared specification injected as `{{pack_format}}` into `editor.md`, `critic.md`, and `revise.md` |
| `control_types.md` | Shared control-type taxonomy and fixed `expect:` lines injected as `{{control_types}}` |

All setup tasks accept `{{brief}}`, `{{attachments}}`, `{{time_rule}}`, and `{{network_rule}}`. Additional placeholders: `surveyor.md` (`{{stance}}`, `{{stance_name}}`), `editor.md` (`{{survey_files}}`, `{{n_surveys}}`, `{{pack_format}}`), `critic.md` (`{{survey_files}}`, `{{pack_format}}`), `revise.md` (`{{survey_files}}`, `{{pack_format}}`, `{{critique}}`), `controls.md` (`{{topic_card}}`, `{{rubric}}`, `{{control_types}}`), `controls_check.md` (`{{topic_card}}`, `{{control_types}}`, `{{control_files}}`), and `report.md` (`{{pack_name}}`, `{{run_defaults}}`).

## Inner-Engine Handoff Templates (`inner/`)

When the inner proof-search engine is enabled (`inner.explore_with` set to `"ramulus"` or `"both"`), `qloop` uses the four templates in `prompts/inner/` to hand off a question to the engine and translate its campaign records back into a standard exploration report. Like `setup/`, these files do not affect `prompts_version` or `scoring_version`; they are copied into `runs/<run>/prompts/inner/` and tracked under `inner.prompts_version` in `run.json`.

| File | Role |
|---|---|
| `question.md` | Research question handed to the engine (`Engine.create_from_question`). The rendered first line must be the title (the engine uses the first 120 characters of line 1 as the campaign title) |
| `baseline.md` | Statement-only baseline document (`problem-statement.md`) filed under `references/baseline/problem-statement/` when `inner.probe_baselines` includes `"statement"` |
| `context.md` | Unverified background document (`question-context.md`) filed under `references/context/`, containing the full card, scout report, proposer notes, prior attempts, and existing exploration record |
| `report.md` | Read-only reporter prompt (`<id>/explore-ramulus`) that reads the copied `campaign/` workspace and programmatic `digest.md` and outputs an exploration report JSON with four extra fields (`supporting_nodes`, `argument`, `pack_fidelity`, `pack_note`) |

Placeholders for `inner/` templates:

| File | Available placeholders | Required |
|---|---|---|
| `question.md` | `{{title}}`, `{{statement}}`, `{{type_line}}`, `{{context_name}}` | `{{title}}`, `{{statement}}` |
| `baseline.md` | `{{title}}`, `{{statement}}`, `{{type_line}}` | `{{title}}`, `{{statement}}` |
| `context.md` | `{{title}}`, `{{question}}`, `{{scout_report}}`, `{{proposer_notes}}`, `{{previous_attempts}}`, `{{exploration_record}}`, plus topic placeholders | `{{question}}` |
| `report.md` | `{{question}}`, `{{scout_report}}`, `{{probe_summary}}`, `{{digest}}`, `{{network_rule}}`, `{{time_rule}}`, plus topic placeholders | `{{question}}`, `{{digest}}` |

The program verifies that every node named in `supporting_nodes` was accepted by the engine's internal check (`CREDIBLE` with `PROVED` or `REFUTED`); otherwise `SETTLED` and `CONJECTURE_ONLY` are downgraded to `PARTIAL`. Evidence passed to external checkers is assembled programmatically from `argument` and the supporting nodes' files. `ramulus` is a reserved explorer identifier and cannot appear in `loop.explorers` or as `prompts/ramulus.md`.
