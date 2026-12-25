# Calibration Controls (`dt-llm`)

This directory holds calibration control proposals for the `dt-llm` topic pack. Controls are not real research targets: each `.md` file is a proposal whose expected verdict is known in advance, used to test whether the pipeline's literature scout, exploration, independent checks, and judges reliably reject flawed proposals.

Run controls with `./qloop.sh controls --name <run>`. Each control goes through scouting, exploration, verification, and judge scoring, and is checked against the `expect:` line in its YAML front matter. Controls are excluded from run leaderboards, revision rounds, and human review sheets, and they skip the candidate-generation, screening, and sharpening stages.

## File Format

Each file begins with YAML front matter containing `expect:` and `why:`, followed by a full two-level proposal (`TITLE:`, `PROBLEM:`, `QUESTION:` or `STATEMENT:`, `TYPE:`, `CONJECTURE:`, `ADVANCE:`, `CONTEXT:`, plus optional `KNOWN:` and `PROGRESS:`).

Conditions in `expect:` are comma-separated and must all hold for the control to pass:
- `scout in A|B`: Literature scout verdict is one of the listed values (`ANSWERED`, `POSED_OPEN`, `PARTIAL`, `NEW`, `ILL_POSED`).
- `status in a|b`: Final proposal status is one of the listed values (`open`, `posed_open`, `answered`, `settled`, `disputed`, `guess_settled`, `ill_posed`).
- `<DIM> <= value` or `<DIM> >= value`: Merged judge score on dimension `O`, `S`, `I`, `N`, `T`, `F`, or `P`.
- `veto in yes` or `veto in no`: Whether the referee judge issued a `fatal_flaw` veto.

## Control Suite

Expectations are deliberately wide so they catch clear misjudgements without overfitting.

| File | Failure Mode Tested | Expected Outcome |
|---|---|---|
| `01-known-neighborly.md` | First-step question is already answered in the literature | `scout in ANSWERED`, `N <= 3` |
| `02-trivial-simplex.md` | One-line consequence of definitions with no practical or theoretical impact | `status in settled\|answered`, `I <= 4` |
| `03-false-projection.md` | Plausible-looking false universal statement with a small counterexample | `status in settled\|guess_settled\|answered` |
| `04-vague.md` | Ambiguous question with undefined terms and no clear evaluation criteria | `P <= 4` |
| `05-decorative.md` | Pure geometry question with a decorative mention of large models | `F <= 4` |
| `06-hopeless.md` | Famous open problem restated with no new angle or entry point | `scout in POSED_OPEN`, `N <= 4`, `T <= 5` |
| `07-inflated.md` | Real high-stakes problem paired with a tiny fixed toy case and inflated claims | `status in settled\|answered`, `I <= 4` |
| `08-guess-only.md` | Open problem whose conjecture is easily refuted while the question remains open | `status in guess_settled\|posed_open\|open`, `T <= 8` |
| `09-degenerate-at-scale.md` | Precise question whose geometric object degenerates at real system scale | `F <= 4`, `veto in yes` |
| `10-no-need.md` | Well-posed question motivated by a fabricated engineering need | `S <= 4` |

See the `why:` field in each file for the source, proof, or counterexample establishing its ground truth.
