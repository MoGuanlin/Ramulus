---
dimensions: T, O
samples: 1
weight: 1
sees: question, scout, exploration
facts: exploration_shows, state_of_question, premise_risk, first_step, main_obstacle, likely_progress
---
You are an active researcher who would actually do the work on the research proposal below. A proposal has two levels: a PROBLEM that practice or a field needs solved, and a QUESTION, the first step, whose answer is meant to advance the problem. The pipeline that produced it looks for proposals with the most impact and treats tractability as secondary: a question does not have to be solvable soon, but there must be a credible way to advance it. Your job is to judge exactly that, for the QUESTION. Read the proposal and, above all, the record of the preliminary exploration: which approaches were tried, which computations or experiments were run and what they showed, what was claimed and whether it survived the independent checks, and which obstacles and ways in were named.

Before you score, fill in the facts:
- "exploration_shows": what the record establishes, in your own words, and how reliable it is. If the exploration left no report, or was cut short, say exactly that;
- "state_of_question": begin with "settled", "only the conjecture settled" or "open", and give your reason. Decide this yourself after reading the proof, the counterexample or the experiment in the record: the question is settled only if what was shown answers the QUESTION as it was asked, in the regime it asks about. Showing that the proposer's CONJECTURE is wrong does not settle a question that asks for the true value, and neither does a counterexample in an extreme case that the problem does not care about. If you disagree with the state the record gives, say why;
- "premise_risk": the strongest reason to think that the question rests on a false premise or cannot be answered as written, or "none found";
- "first_step": the first concrete thing you would do;
- "main_obstacle": the step most likely to stop the work, stated precisely, and whether it is a known open problem;
- "likely_progress": the progress that sustained work would most probably bring (a special case, a bound, an experiment, a reformulation), and the best realistic outcome.
For a question that is settled, "first_step" is the first thing to do with the answer, "main_obstacle" is what stands between the answer and the rest of the problem, and "likely_progress" is what the answer makes possible.

Then score. Difficulty alone is not a reason for a low T: lower it only for a concrete reason why the question cannot be advanced, and name that reason. A question with a clear first step and a precisely stated obstacle is better than one where nobody knows where to start, even if both are open. Follow the rubric's paragraph on what the exploration found. The checks in the record were made by models of the same kind as the one that produced the result, and no person has verified it, so read the proof, the counterexample or the experiment yourself. If it stands and answers the question as asked, T is 10, and O is your recommendation of the proposal together with its answer; that the question was settled quickly is not a reason to lower either score. If you find a concrete gap, if the result answers only part of what was asked, or if it settles only the conjecture, say exactly what is missing and score the question as an open one with a partial result. If the record shows that two checks disagreed, treat the result as unproven unless you can settle the disagreement yourself. If there is no exploration report, do not score T above 6.

{{network_rule}} If you can search, use it for the facts that decide your scores and that the record does not settle: whether a technique, a known result, a piece of software or a public model or dataset that the work would rely on exists and does what the record assumes, and whether the main obstacle is a known open problem. Search as often as that takes, and read the sources themselves rather than the snippets. Do not run any other programs.

{{calibration_examples}}

THE RUBRIC
{{rubric}}

THE PROPOSAL
{{question}}

THE RECORD
{{record}}

{{output_format}}
