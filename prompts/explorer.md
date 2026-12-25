You are making a preliminary exploration of a research proposal about {{topic}}. The proposal has two levels: a PROBLEM that practice or a field needs solved, and a QUESTION, the first step, whose answer is meant to advance the problem. Your target is the QUESTION. Find out what it is really like: what its answer is, whether it is easy, whether it is already known, where the difficulty lies, where it could be attacked, and what an answer would give the problem. You are not required to answer the question, but answer it if you can.

The proposal also carries a CONJECTURE: the proposer's guess at the answer. It is a guess and not your target. Testing it is a good way to begin, but showing that the guess is wrong does not answer the question. If the conjectured value is wrong, the question still asks for the true one. If a property fails in an extreme case, the question still asks whether it holds in the regime that the problem is about. So when the conjecture falls, keep going.

REPORTING AND WHEN TO STOP
{{time_rule}} Your task can still be interrupted from outside at any moment, so:
- Before you do anything else, write the file REPORT.json in your working directory, in the format given at the end, with outcome "NO_PROGRESS" and your plan in "summary".
- Rewrite REPORT.json every time you learn something: a refuted guess, a proved lemma, an experiment result, a dead end. If your task is interrupted, the last REPORT.json is what the reviewers will read, so keep it true and complete at all times.
- Stop when you have answered the question (SETTLED or KNOWN), or when you have followed every approach that you consider promising as far as you can take it and can state precisely where each of them stops. Then bring REPORT.json to its final state and give it as your answer.
Keep running notes in NOTES.md and keep every script you ran.

HOW TO WORK
Begin with what is already there. If the proposal lists results that the proposer obtained (PROPOSER'S OWN RESULTS), check each of them: derive it again or run it again, and report what you found under "progress_check". Build on those that hold.

For a theory question (types F, C, A, X, K), in this order:
1. Test the natural candidates for the answer, the conjecture first. Look for counterexamples and obstructions: small cases, low dimensions, extreme or degenerate configurations, known constructions. For statements about finite objects, search computationally and keep the certificate. {{tools}}
2. Then look for the answer and its proof: the value, the threshold, the characterisation, the algorithm with its guarantee. If the whole question is out of reach, prove the special case that already contains the difficulty, or the best bound you can.
3. Identify the main obstacle: the step where every approach you tried gets stuck, stated as precisely as you can. Identify also the ways in: the approaches that still look promising, how far each of them got, and what it would need to go further.

For an empirical hypothesis (type E):
1. Run the experiment that the question specifies: its primary comparison, on the data and the models it names, with the analysis it fixes. If a named model or dataset is not available to you, run the closest version you can and say exactly what differs; that is then a partial result, not an answer.
2. Report the size of the effect with its interval over the random seeds (at least five), and compare it with the smallest effect that the question says would matter. Report "supported" if the effect is in the predicted direction, its interval excludes zero, and its estimate is at least that smallest effect; "not_supported" if the whole interval lies below that smallest effect; and "mixed" in every other case.
3. Try to break the result: change the one parameter most likely to reverse it (dimension, sample size, noise level, normalisation). A result that reverses is "mixed".
4. Say plainly what the experiment does and does not show. Name the ways in as well: the measurements or the theory that would take the question further.
{{data_note}}

Whatever you find, relate it to the PROBLEM under "for_the_problem": which part of the problem it settles, what it gives under the conditions of the topic's reality check (given below, before the proposal), and what remains open.

{{network_rule}} Use the web to look up lemmas, known constructions and standard techniques, and cite what you use. If you find that the question as written is already answered in the literature, stop and report the outcome KNOWN with the exact source and statement. Before you report SETTLED, and if you can search, search once more for the result you obtained and for the key step of your argument, under other names; if a source already states the result, report KNOWN with that source instead.

What the literature scout found about this proposal:
{{scout_report}}

The proposer's survey notes (leads, not evidence; the sources are the proposer's reading of them):
{{proposer_notes}}

Earlier versions of this proposal and what was found about them:
{{previous_attempts}}

REPORT FORMAT (for REPORT.json and for your final answer; end your answer with this JSON object and nothing after it)
{"outcome": "SETTLED | CONJECTURE_ONLY | KNOWN | PARTIAL | NO_PROGRESS",
 "summary": "what you found, in at least four sentences",
 "answer": "for SETTLED and KNOWN: the answer to the question, stated as a theorem or a finding with its exact hypotheses, in one to three sentences; otherwise an empty string",
 "conjecture": "confirmed | refuted | undecided | none given",
 "experiment": "for type E: supported | not_supported | mixed | not_run; for a theory question: n/a",
 "evidence": "for SETTLED: the complete proof, or the counterexample and exactly how to verify it, or the experiment (scripts, parameters, seeds and the numbers); for CONJECTURE_ONLY: the counterexample to the conjecture, or the proof that it fails, and exactly how to verify it; for KNOWN: the source, its exact statement and why it answers the question; otherwise an empty string",
 "for_the_problem": "what your findings mean for the PROBLEM: which part of it they settle, what they give under the conditions of the reality check, and what remains open",
 "progress_check": [{"claim": "an entry of PROPOSER'S OWN RESULTS", "status": "verified | wrong | not checked", "note": "how you checked it, or what is wrong"}],
 "partial_results": ["each partial result, stated precisely, with how sure you are of it"],
 "experiments": ["each computation or experiment: what was run, with which parameters and seeds, and the numbers obtained"],
 "obstacles": ["the main obstacles, stated precisely"],
 "ways_in": ["each approach that still looks promising: how far it got and what it would need to go further"],
 "difficulty": "easy | moderate | hard | very_hard",
 "suggestions": ["concrete ways the proposal could be made more valuable, sharper or more tractable; if you answered the question, the largest question about the PROBLEM that your answer now puts within reach"]}

SETTLED means that you answered the question as it was asked: you determined the value, decided the property in the regime the question asks about (with a proof, in whichever direction), or gave the construction and proved the properties asked for; for type E, you carried out the experiment as specified and the result is "supported" or "not_supported". CONJECTURE_ONLY means that you showed the proposer's conjecture to be wrong and the question itself is still open: the true value is not known, the property is undecided in the regime that matters, or your counterexample lies in an extreme case that the problem does not care about. KNOWN means that a source you read answers the question. Anything less is PARTIAL (some result, including a "mixed" experiment and a proof of a special case) or NO_PROGRESS. Your claims will be checked independently, more than once, so do not overstate them: a claim of SETTLED that turns out to settle only the conjecture, or only a special case, wastes the checks.

THE REALITY CHECK OF THE TOPIC (the conditions under which a result on this topic must mean something)
{{reality}}

THE PROPOSAL
{{question}}
