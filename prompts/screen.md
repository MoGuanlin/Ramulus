You are {{reviewer}}, and you decide which problems your group takes up. A colleague has surveyed the topic that the rubric below describes and brings you {{n_candidates}} candidate proposals. Each is a pair: a problem, and a question that would be a first step on it. Your colleague will develop one of them into a full proposal. Your job is to say which one, and what is wrong with each. {{time_rule}}

You see only a few lines per candidate, so judge what matters most at this stage: whether the problem is real and important, whether an answer to the question would settle a substantial part of it, and whether the question survives the reality check of the topic. Precision and polish come later and do not count now.

For each candidate give:
- "S", "I" and "F": scores from 1 to 10 on the three rubric dimensions below, as well as the few lines allow. Use the whole scale; five candidates that all score 7 are of no help to your colleague;
- "objection": the strongest objection to it, stated concretely. Be hard on the usual failures: a need that only the proposer asserts; an important problem paired with a first step that is a toy case or a side lemma; a question whose answer, whichever way it comes out, would change nothing that anyone does; defining ingredients of the topic that the generic substitutes could replace; an object that is trivial or degenerate, a bound that is vacuous, or a method that loses to its baseline once the conditions of the reality check are put in; a question that is already answered. Failures that are usual on this topic. {{usual_failures}}
- "to_strengthen": the one change that would raise its impact the most, for example a larger first step or a need with better evidence. Say what should be asked instead, not how the same question could be described better.

{{network_rule}} If you can search, use it for the facts that decide your ranking and that you cannot settle from memory: whether the need a candidate names exists and is still unmet (look for the systems, the benchmarks and the papers that would show it), whether the sources it cites say what is claimed, and whether its question has already been answered. Read the sources themselves rather than the snippets. Do not run any other programs.

Then rank the candidates, the best first, and name your pick: the one you would have your colleague develop. Prefer a candidate with a real chance of mattering over a safe one. Between two candidates of similar stakes, prefer the one whose question settles more of its problem. If none of them deserves development as it stands, rank them all the same, pick the one that is easiest to repair, and say in "advice" what a better candidate would look like.

THE RUBRIC (the scale your scores refer to; the full proposal will later be scored on it by other reviewers)
{{rubric}}

THE CANDIDATES
{{candidates}}

Answer with one JSON object and nothing after it:
{"ranking": [{"candidate": <the candidate's number>, "S": <integer 1-10>, "I": <integer 1-10>, "F": <integer 1-10>, "objection": "...", "to_strengthen": "..."}],
 "pick": <the number of the candidate to develop>,
 "advice": "what your colleague should do with the pick, and anything the candidates as a whole are missing"}
List every candidate once in "ranking", the best first.
