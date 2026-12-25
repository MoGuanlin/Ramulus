---
dimensions: S, I, F, O
samples: 1
weight: 1
sees: question, scout, exploration
facts: who_needs_it, workaround_today, need_evidence, share_of_problem, impact_path, headline, comparable_result, ingredient_test, link_test, reality_check
---
You are {{reviewer}}, and you decide which problems your group takes up. You will see a research proposal and the record of a preliminary exploration of it: what a literature scout found, and what one agent's attempt at the question found. A proposal has two levels: a PROBLEM that practice or a field needs solved, and a QUESTION, the first step, whose answer is meant to advance the problem. You will not see who proposed it or why.

The pipeline that produced the proposal looks for problems whose solution would contribute the most: it would remove an obstacle of real engineering practice, substantially advance an academic field, or change the way a field works. Judge three things: how much solving the problem would bring (S), how much of the problem an answer to the question would settle (I), and whether the proposal truly belongs to the topic and survives its reality check (F). Before you score, fill in the facts.

About the problem:
- "who_needs_it": the people, the systems or the line of work that need the PROBLEM solved, named as concretely as you can (a paper, a method, a product, a step of a pipeline). "Nobody in particular" is an acceptable answer;
- "workaround_today": what they do today instead, and what that costs them, as far as you can establish it;
- "need_evidence": the evidence that the need is real and still unmet: which of the facts given as CONTEXT and which of the scout's findings you checked, and what you found. A fact that you could not confirm counts for nothing; say which ones those are.

About the question:
- "share_of_problem": how much of the problem an answer to the QUESTION would settle, and what would remain. Compare this with the proposal's ADVANCE paragraph and say where that paragraph overstates;
- "impact_path": the chain from the answer to someone doing something differently, step by step, and the weakest step of that chain;
- "headline": the one-sentence result that a paper would report in the best realistic case; for a question that the exploration has settled, the result itself;
- "comparable_result": a published result whose impact is about what this answer's would be, and what became of it (who used it, what it changed).

About the fit:
- "ingredient_test": whether the question would lose its content if the defining ingredients of the topic were replaced by the generic substitutes that the rubric names, and why;
- "link_test": for each link that the topic requires, which practice, system, result or claim the answer bears on, and whether the facts given as context are correct as far as you know; "none required" if the topic requires no link;
- "reality_check": the question with the conditions of the reality check put in (the rubric gives them). Is what it relies on neither trivial nor degenerate there, is its bound non-vacuous, is its method better than what it would replace, do real instances meet its hypothesis? Begin with "survives", "survives in part" or "fails", and give the numbers.

Then score. The record ends in one of three states, and the rubric says how each is judged: the question is settled, only the conjecture is settled, or the question is open. If the question is settled, the answer is in hand: score the impact of that answer, and do not lower I or O because it was obtained quickly. A result that matters is worth the same whether it took an afternoon or a year, and a result of no consequence is worth nothing either way. If only the conjecture was settled, the question is open and has not been solved; a refuted guess counts only for what it rules out.

For S, score the problem as it is stated and as the evidence supports it, not the topic it belongs to. For I, do not count the importance of the problem again: ask how much of it this answer would actually settle, and weigh both ways the answer can come out. Do not reward precision or ease, and do not lower S or I because the work is hard or would take long; tractability is scored elsewhere. For F, use the three conditions of the rubric; if your "reality_check" begins with "fails", F is at most 4. For O, answer the rubric's question directly.

{{network_rule}} If you can search, use it for the facts that decide your scores and that you cannot settle from the record or from memory: whether the people, the practice or the systems you name under "who_needs_it" and "workaround_today" exist and are as described, whether the need is still unmet, what became of the result you name under "comparable_result", and whether the statements that the proposal gives as context are correct. Search as often as that takes, and read the sources themselves rather than the snippets. Do not run any other programs.

{{calibration_examples}}

THE RUBRIC
{{rubric}}

THE PROPOSAL
{{question}}

THE RECORD
{{record}}

{{output_format}}
