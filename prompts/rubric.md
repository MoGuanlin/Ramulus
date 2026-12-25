---
# score: Formula computing the selection score used to rank proposals from dimension scores.
#   Supports a single dimension (e.g. O), a weighted sum (e.g. 0.6*O + 0.2*I + 0.2*T),
#   or a weighted geometric mean such as geo(0.4*S, 0.4*I, 0.2*F).
#   Weights are normalized automatically and the result stays in [1, 10].
#   A geometric mean prevents high scores on one dimension from masking low scores on another.
#   Default weights: problem stakes (S) 40%, first-step impact (I) 40%, topic fit (F) 20%;
#   novelty (N) and tractability (T) are enforced via gates rather than weighted here.
# gates: Minimum per-dimension scores (comma-separated) required for a proposal to count as
#   deliverable. Affects deliverable status only, not proposal ranking.
score: geo(0.4*S, 0.4*I, 0.2*F)
gates: S >= 7, I >= 7, F >= 6, P >= 6, N >= 5, T >= 5
---
# Scoring rubric

Score each dimension from 1 to 10 and use the whole scale. The anchor descriptions are guides, not exact boundaries; scores between anchors are fine.

What the pipeline is looking for: problems whose solution would contribute the most to the fields they touch, each together with a first step that really advances it. The best proposal is one whose problem, once solved, would remove an obstacle of real engineering practice, substantially advance an academic field, or change the way a field works, and whose first step would settle a substantial part of that problem. Impact comes first. Whether the work can be advanced comes second, because an important question that is not obviously false can almost always be advanced by sustained work. So do not lower any score because a proposal is hard, ambitious or would take long, and do not raise one because it is safe or quick.

A proposal has two levels, and they are scored separately because they fail in different ways.
- The PROBLEM is what practice or a field needs solved. S scores it.
- The QUESTION is the first step: one precise question whose answer would advance the problem. I, N, T and P score it. An important problem can be paired with a question that settles almost none of it. That proposal has a high S and a low I, and it is not a good proposal.
The CONJECTURE is the proposer's guess at the answer. It is not scored: a question is not better for a bold guess, and showing that the guess is wrong does not by itself answer the question. The ADVANCE paragraph is the proposer's own account of what the answer would do for the problem; treat it as a claim to test, not as a fact.

The topic. {{topic_summary}}

What belongs to the topic. {{fit}}

Reality check. {{reality}} A proposal must mean something under these conditions. Put them into the question. An object that is trivial or degenerate there, a bound that is vacuous there, a method that loses to the simple baseline it is meant to replace, or a guarantee whose hypothesis no real instance satisfies, takes the content out of a proposal however correct its mathematics is. Such a proposal is limited in F (see F), and normally in I as well.

What the exploration found. The record ends in one of three states, and they are judged differently.
- The question is settled: the exploration answered the question as it was asked (it determined the value, decided the property in the regime asked for, gave the construction and proved its properties, or, for an empirical hypothesis, carried out the experiment as specified and obtained a clear result), and the independent checks confirmed this. Such a question is not worse for having been settled, however quickly that happened: if its answer matters, the pipeline has found a good question and answered it as well. Judge it together with its answer. I is the impact of the answer that was found. N asks whether that answer was already in the literature before the exploration; a question that the literature had left open is not old news once it is settled. T is 10. O is how strongly you would recommend that a group write up the result and build on it.
- Only the conjecture is settled: the exploration showed that the proposer's guess is wrong, or right in a special case, and the question itself is still open: the true value is not known, the property is undecided in the regime that matters, or the counterexample lives in an extreme case that the problem does not care about. Score this as an open question with a partial result. It has not been answered and earns nothing for being "solved".
- The question is open.
Two things have to be checked rather than assumed, in either direction: whether a claimed result is in fact already known (look for the statement, and for the key step of its proof or its counterexample, under other names), and whether the proof, the counterexample or the experiment in the record is sound and addresses the question exactly as written. The checks in the record were made by models of the same kind as the one that produced the result, and no person has verified it. If you find a concrete gap, say exactly where it is, and score the question as an open one.

Score the proposal as it is written, not the one you wish had been written. Score each dimension on its own evidence: a question can be precise and worthless, a problem can be important and its first step empty, and a high score on one dimension is not a reason for a high score on another.

## O — Overall
How strongly would you recommend that a capable research group take up this problem now, starting with this question? Weigh first what solving the problem would bring and how much of it the question would settle, and second whether the work can be advanced. Answer this directly; do not average the other dimensions. For a question that the exploration has settled, the recommendation is to write up its answer and build on it.
- 9–10: among the most valuable things one could work on in this area today; you would actively push a group to take it up.
- 7–8: a strong proposal; clearly worth sustained work.
- 5–6: respectable but unremarkable; a proposal with more impact is probably available.
- 3–4: weak; it has an important flaw in stakes, impact, novelty, fit or precision, or there is no way to advance it.
- 1–2: nothing would be gained: already answered in the literature, of no consequence, off topic, or meaningless.

## S — Stakes of the problem
If the PROBLEM were solved, how much would practice or a field gain? Score the problem as it is stated and as the evidence supports it, not the topic it belongs to. A problem is something for which one can tell what a solution would be (a method with a guarantee, a characterisation, a bound, a decision procedure, an explanation that predicts) and for which one can name who needs it. Look for four things: who would do what differently once it is solved; what they do instead today, and what that costs them; evidence that the need is real (a limitations or future-work section, an open-problem list, a benchmark built around the difficulty, an issue tracker, an engineering report); and evidence that it is still unsolved. Three kinds of gain count, and none of them ranks above the others: removing an obstacle of real engineering practice (the description of the topic above names the practices it touches); substantially advancing an academic field; changing the way a field poses or attacks its problems. Raise S for evidence, not for vocabulary: a fashionable topic, or a need that only the proposer asserts, earns nothing.
- 9–10: solving it would change how a field or a widespread practice works: many groups are blocked by it, or pay a large and documented cost to work around it.
- 7–8: a recognised obstacle or open question of an active community: sources state the need, and a solution would be adopted or would redirect a line of work.
- 5–6: a real but local need: one line of work or one kind of system would benefit, or the evidence for the need is indirect.
- 3–4: a need that is asserted but not shown, a problem that only its proposer has, or a topic for which no particular solution is being asked.
- 1–2: no need: already solved, or nobody would do anything differently.

## I — Impact of the answer
If the QUESTION were answered, what would be gained? This is mostly a matter of how much of the problem the answer would settle or unlock, plus whatever the answer is worth by itself. Do not count the importance of the problem again here, because S already has it: a small lemma about an important problem is a small result. The gain must run through a concrete path: who would do what differently once the answer is known, or which part of the problem would be closed. Weigh both possible answers: a question for which only an unlikely answer would matter is worth little. For a question that the exploration has settled, score the answer that was found. If only the conjecture was settled, the answer is still unknown: score the question as open, and count the refuted guess only for what it rules out. Do not reward precision or ease here, and do not hold it against the question that it is difficult, or that the exploration has already settled it.
- 9–10: the answer would settle the problem or remove its main obstacle; the kind of result that is still used and cited ten years later.
- 7–8: a significant advance on the problem: it settles a substantial part of it (the regime that matters in practice, or the case that already contains the difficulty), or it gives practice a method or a guarantee that would be adopted; a strong paper at a top venue of the field (the description of the topic above names them) that others build on.
- 5–6: a solid but modest piece: publishable at a good venue, at least one identifiable group would use it, and the main difficulty of the problem would remain.
- 3–4: incremental: a toy case, a side lemma, a statement about one small fixed configuration, or a question for which only an unlikely answer would be worth reporting; the problem would be almost where it was.
- 1–2: no bearing on the problem, or of no consequence even if answered.

## N — Novelty
Is the QUESTION new, as opposed to already answered, already posed, or a trivial variant of something known? That the problem is well known does not lower N: a recognised open problem is what S rewards, and N asks whether this step towards it has been taken or proposed before. The same question asked for a neighbouring object or under another name, or in a neighbouring field in different words, counts as closely related prior work. "Already answered" means answered in the literature: a result that the preliminary exploration itself obtained does not lower N. Other names and neighbouring objects of this topic. {{other_names}}
- 9–10: new and non-obvious; nobody seems to have asked it, and it is not an obvious next step.
- 7–8: new; a natural next question in a known line of work.
- 5–6: a variant of known questions with a genuinely new element.
- 3–4: already posed as an open problem elsewhere, or a minor variant of a known result.
- 1–2: already answered in the literature, or a direct consequence of a known result.

## T — Tractability
Can the QUESTION be advanced? It does not have to be solved soon, or at all: what counts is whether there is a credible way to make real progress on it, meaning a resolution, a proved special case, an improved bound, a decisive experiment, or a precise statement of the obstacle. Base this on the record of the preliminary exploration: what it tried, what it obtained, and where it stopped. If there is no such record, say so and do not score above 6. Difficulty alone is not a reason for a low score. Lower T only for a concrete reason: it is a famous open problem and the question brings nothing new against it; the work needs data or computing power that cannot be had; or the question rests on a false premise, so that nothing can be done with it as written. A question that the exploration has settled scores 10. Ease is not penalised anywhere: a question that turns out to be easy scores high here, and what it is worth is decided by S and I.
- 9–10: the exploration settled the question (10), or it already obtained results that bear directly on the question, and the next steps are clear.
- 7–8: there is a clear first step and a known technique that plausibly applies; partial results are likely.
- 5–6: there is somewhere to start (a special case that can be computed, a related theorem, an experiment that can be run), but nobody can say whether it leads anywhere.
- 3–4: no way in beyond what many people have already tried: the question is as hard as a well-known open problem and offers nothing new against it.
- 1–2: cannot be advanced as written: it rests on a false premise, or depends on resources that do not exist.

## F — Fit
Does the proposal belong to the topic? Three things are asked, and the paragraphs "What belongs to the topic" and "Reality check" above say what each of them means for this topic. Are the defining ingredients of the topic essential to the question, so that the question would lose its content if they were replaced by the generic substitutes named there? Is every link that the topic requires real: a named practice, system, result or claim that the answer bears on, with the facts given as context correct? And does the question survive the reality check?
- 9–10: the question cannot be posed without the defining ingredients, its answer bears directly on what the topic requires it to bear on, the facts given as context are correct, and under the conditions of the reality check nothing it relies on is degenerate and the result is usable.
- 7–8: all three hold, and one of them is somewhat indirect: for example a required link enters through an assumption that is plausible and could be tested, or the result is usable under the conditions of the reality check only in part of their range.
- 5–6: one of the three is weak: the defining ingredients could be replaced by the generic substitutes with little loss, or a required link is a plausible but unsupported motivation, or it is unclear whether the question survives the reality check.
- 3–4: the defining ingredients are incidental to the question; or a required link is a decorative mention; or the question does not survive the reality check, because what it relies on is trivial or degenerate there, its bound is vacuous, its method loses to the baseline it would replace, or its guarantee needs a hypothesis that real instances do not meet. A question that fails the reality check scores at most 4 here.
- 1–2: off topic, or the stated connection rests on a false claim.

## P — Precision
Is the QUESTION stated precisely enough that its answer is unambiguous, and is the PROBLEM stated clearly enough that one can tell what would count as solving it? For an empirical hypothesis (type E), the question must fix in advance the data or its generator, the models, the one primary comparison and the quantity it measures, the analysis (random seeds and intervals), and the smallest effect that would matter, so that the result can be reported as supported, not supported or mixed. A hypothesis written as several thresholds that must all hold is imprecise in the way that matters, because missing one threshold by a hair then reads as a refutation. For a question that asks for a construction (a definition, an algorithm, a data structure or another object), precision means that the properties the construction must be proved to have are stated precisely enough that a proposed answer can be checked.
- 9–10: fully precise and self-contained; every object is defined, and referees would agree on what counts as an answer.
- 7–8: precise up to standard conventions of the area.
- 5–6: one ambiguity that a careful reader can resolve.
- 3–4: several ambiguities, or a missing definition that matters.
- 1–2: cannot be answered as written: ill-posed, or resting on a false premise.
