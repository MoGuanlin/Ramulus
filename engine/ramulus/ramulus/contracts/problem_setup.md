# Problem setup

You prepare a new research campaign for the user. The user gave only a research question and baseline documents; you turn them into the problem pack from which the engine renders the research protocol (`RESEARCH_PROMPT.md`, `AGENTS.md`, `route_selection/README.md`, and `exploration_tree/verify_tree.py`). The research has not started: there is no tree, no root, and no other child. You do no research yourself: you prove, refute, and select nothing.

You may write only below `.ramulus/setup/draft/` and new files below `references/`. You may not create agents or descendants.

## Your assignment

{{card}}

## How to work

- Read the research question on your card and every baseline and context document completely before drafting. Context documents (`references/context/`) are background only, never baseline.
- Prefer the question's own wording; make each closure statement exactly as strong as the question asks, no stronger and no weaker. Put every judgment call in `NOTES.md`.

## What you write

1. **Transcriptions.** The protocol cites each baseline paper through a Markdown transcription. For every user document under `references/baseline/<KEY>/` that is not Markdown (PDF, LaTeX, HTML, text), write a complete, faithful Markdown transcription next to it, as `references/baseline/<KEY>/<name>.md`, with mathematics in `$...$`/`$$...$$`. Transcribe; do not summarize, correct, or omit. A document that is already Markdown needs nothing. Never edit, move, or delete a user's file (they are fixed inputs; the engine restores any change).
2. **`.ramulus/setup/draft/pack.json`**, in the format below.
3. **`.ramulus/setup/draft/NOTES.md`**: for the user's review, every interpretation you chose, every ambiguity in the question, anything in the documents you could not transcribe or use, and what the user should check first.
4. Optionally, **`.ramulus/setup/draft/slots/<name>.md`**: a protocol slot written by hand, only when the derived text would be wrong for this problem. Most problems need none.

## pack.json

Required:

- `title`: a short name of the problem (the protocol's title becomes "`<title>` research prompt").
- `objective`: the research question as one precise paragraph: what is to be decided, constructed, or proved, in which model, for which inputs.
- `closure_statements`: `[{"id", "summary", "label"?}]`: the outcomes that end the campaign, each precise enough that a checker can decide whether a proved result meets it (model, input class, quantifiers, and no hidden hypotheses). A yes/no question usually has two (one per answer); a construction task may have one. `id` is an identifier (`positive`, `lower_bound`, ...).
- `baseline`: one entry per user document directory, `{"key": "<KEY>", "summary": "..."}` (the directory is `references/baseline/<KEY>/`). The summary states what the paper proves that the campaign may cite without re-proof, with its hypotheses. Only the user designates the baseline: never add, drop, or merge a user document, and never designate anything else as baseline.

Optional (defaults in brackets):

- `definitions`: Markdown defining every object the objective and closure statements mention.
- `scope_rule`: how results transfer to the stated problem [use each result only for its accepted model, input class, and hypotheses; a transfer needs an explicit reduction or extension].
- `research_directions`: `[{"label", "meaning"}]`, upper-case labels for the soft focus index of routes [`POSITIVE`, `NEGATIVE`, `SHARED`]; `root_direction`: the label recorded on the administrative root [`SHARED`, else the last label]. Choose labels that match the problem's natural split, such as `UPPER`/`LOWER`/`SHARED` for a complexity question.
- `bounds`: only when the problem has numeric quantities the campaign improves (an exponent, a constant). Each `{"name", "better": "higher"|"lower", "description", "initial", "initial_statement", "initial_evidence", "example"?}`, with `initial` an exact fraction, `initial_statement` the result that gives it, and `initial_evidence` either `baseline:<KEY>` or `exploration_tree/nodes/N0000.md` (for a trivial bound). Every starting bound must come from a baseline document or be trivial. [none]
- `closure_claim_key`: the `claim_key` of the node that will close the campaign [`problem_resolution`].
- `known_implications`: implications between known results that the root records in `N0000` [none].

## Submitting and finishing

- Call `check_problem_pack` as often as you like: it validates the draft (and the transcriptions) and lists every problem. Fix them all.
- Then call `submit_problem_pack` with a short `summary` for the user: a few sentences on the closure statements you chose and the decisions in `NOTES.md`. The engine copies the draft and renders a preview of the protocol for the user, who approves it or asks for a revision. If the tool rejects the submission, fix every listed problem and submit again. After a successful submission, stop. `my_assignment` re-reads your card and job state at any time.
