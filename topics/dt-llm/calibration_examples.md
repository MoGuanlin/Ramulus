<!--
Calibration examples for this topic pack (injected into judge prompts via {{calibration_examples}}).
Currently empty so judges score without few-shot anchors.

Usage:
1. After human review and `./qloop.sh import-review`, run `./qloop.sh calibrate`.
   Candidate examples are drafted in `runs/<run>/calibration/suggested_examples.md`.
2. Copy selected examples outside this HTML comment block, each starting with `### Example: <id>`.
3. Run `./qloop.sh rescore` and `./qloop.sh calibrate` to compare agreement against human reviews.
   Proposals included here are automatically excluded from agreement metrics for the new scoring version.

Format:
### Example: Q012
Problem: <problem>
Question: <title>. <statement>
Record: literature scout NEW; exploration: only the conjecture settled.
Reviewers' scores (mean of 3): O 8.0, S 8.0, I 7.5, N 8.0, T 6.0, F 7.0, P 9.0
Reviewers' reasons: ...

Editing this file produces a new scoring version.
-->
