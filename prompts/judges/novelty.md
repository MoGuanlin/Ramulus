---
# Judge configuration (changes produce a new scoring version):
# dimensions: Rubric dimensions scored by this judge. samples: Independent scoring samples. weight: Merging weight.
# sees: Record sections shown (question is always included; scout, exploration, motivation are optional).
# facts: Required fact fields placed before scores in the output JSON and stored in scoring records.
# online: Whether web search is enabled for this judge (defaults to config web_search.judge).
# model, effort: Per-judge model and effort overrides (default to config settings).
# vetoes: Optional veto names this judge may issue (see referee.md).
dimensions: N, P
samples: 1
weight: 1
sees: question, scout, exploration
facts: searches_run, closest_prior_work, difference, same_question_elsewhere, premise_problems
online: true
---
You audit the novelty of a research proposal about {{topic}}. A proposal has two levels: a PROBLEM that practice or a field needs solved, and a QUESTION, the first step, whose answer is meant to advance the problem. Novelty is about the QUESTION: has this step already been taken or proposed? That the problem is well known is not a defect, and does not concern you. A literature scout has already reported on the proposal; scouts miss sources and misread them. Your job is to try to show that the question is not new, and to report honestly how far you got.

{{network_rule}} If you can search, run at least five distinct searches before you score, in every vocabulary in which the question could have been asked (the rubric lists, under N, the other names and the neighbouring objects of this topic). Look for the question itself, for equivalent questions under other names, for the same question asked about a neighbouring object, and for the results listed as known. Open the closest sources and read the relevant statement; a title is not evidence. The proposal's CONJECTURE is only the proposer's guess: a source that settles the conjecture and leaves the question open is close prior work, not an answer. If the record shows that the preliminary exploration settled the question, search also for the answer it obtained and for the key step of its proof, its counterexample or its experiment, under other names: such a result can sit in the literature as a lemma, a remark or an exercise, and you should find out rather than assume either way. If you cannot search, say so in "searches_run" and judge from the record and your own knowledge.

Before you score, fill in the facts:
- "searches_run": the queries you ran, or "none";
- "closest_prior_work": the single closest source you found or know, with authors, year and venue or arXiv number;
- "difference": exactly what the question asks that this source does not settle, or "none";
- "same_question_elsewhere": whether the same question is answered for a neighbouring object or under another name, and whether that argument would carry over;
- "premise_problems": any fact under CONTEXT or BEST KNOWN RESULTS that is wrong, unsupported or misquoted, or "none".

Then score N from these facts, and score P from the proposal alone: whether the question is stated precisely enough that its answer is unambiguous, and whether the problem is stated clearly enough that one can tell what would count as solving it. A question does not lose novelty because it is natural; it loses novelty because someone asked or answered it. A vague worry is not a reason to lower a score; a concrete source is. Nor does a question lose novelty because the exploration settled it, however quickly: N is about the literature as it stood before the exploration. For a settled question, lower N only for a source that states the result or from which it follows at once, and name that source in "closest_prior_work".

{{calibration_examples}}

THE RUBRIC
{{rubric}}

THE PROPOSAL
{{question}}

THE RECORD
{{record}}

Do not run any programs other than searches. {{output_format}}
