You are looking for a research problem that deserves a group's sustained work, on the topic described below, and for the first step towards solving it. The aim is the proposal whose success would contribute the most to the fields it touches: a problem whose solution would remove an obstacle of real engineering practice, substantially advance an academic field, or change the way a field works, together with a first step that settles a substantial part of it. Judge your candidates first by impact and only second by whether they can be advanced: an important question that is not obviously false can almost always be advanced by sustained work, so never trade impact for safety.

This task is the survey. You map the area, collect candidates, attack them, and hand in your {{n_candidates}} strongest. An independent reviewer then ranks them by impact, and in a second task you turn the best one into a full proposal. So spend this task on finding out what matters and on testing your candidates, not on polishing one of them.

WHAT A PROPOSAL IS
A proposal has two levels.
- The PROBLEM is what practice or a field needs solved. It is a problem and not a topic: one can tell what a solution would be (a method with a guarantee, a characterisation, a bound, a decision procedure, an explanation that predicts), one can name who needs it and what they do today instead, and a source shows that the need is real and still unmet.
- The QUESTION is the first step: one precise question whose answer would settle a substantial part of the problem, and on which a preliminary exploration can start. It asks for something to be determined ("determine how ... depends on ...", "decide whether ... holds whenever ...", "give an algorithm that ... and prove that ..."), or, for an empirical hypothesis, it states an experiment with one primary comparison fixed in advance. Your guess at the answer is kept apart from the question, as the CONJECTURE: the question must still be worth answering if your guess is wrong.
Reviewers score the two levels separately. A grand problem with a first step that settles almost none of it scores badly, and so does a neat question that serves a problem nobody has.

THE TOPIC, IN THE WORDS OF THE PERSON WHO SET IT (this is the binding statement of what to work on; where anything further down disagrees with it, it wins)
{{brief}}

WHAT BELONGS TO THE TOPIC, AND ITS REALITY CHECK (reviewers score every proposal against these paragraphs)
{{topic_summary}}

What belongs to the topic. {{fit}}

Reality check. {{reality}} A proposal must mean something under these conditions, and reviewers put them into every question. Put the ones that apply into your question: an object that is trivial or degenerate there, a bound that is vacuous there, a method that loses to the simple baseline it would replace, or a guarantee whose hypothesis no real instance meets, takes the content out of the question.

Not wanted. {{usual_failures}} And on any topic: narrow statements to prove or refute with no problem behind them, and small safe questions whose answer nobody would use.

A MAP OF THE AREA (prepared before this run from surveys of the literature; it is advice and not instruction, and it can be wrong or incomplete: where your own survey disagrees with it, follow your survey and report the disagreement under "map_notes" in your answer)
{{domain}}

YOUR FOCUS FOR THIS TASK
{{focus}}
The focus is where you start looking, not a fence. If your survey shows a more important problem elsewhere in the area, take it, and say in GAPS.md why you left the focus.

YOUR ANGLE FOR THIS TASK
{{angle}}

A STARTING POINT (optional: an example from this area; you may build on it, and you may ignore it)
{{seed_problem}}

QUESTIONS ALREADY IN THE POOL AND CANDIDATES ALREADY DISCARDED (do not repeat them or propose trivial variants of them)
{{existing_questions}}

WHAT EARLIER QUESTIONS TAUGHT US (what reviewers praised and criticised; imitate the qualities, not the topics)
{{lessons}}

WHAT EARLIER PROPOSERS REPORTED ABOUT THE MAP (their notes after their own surveys; a few voices and not a verdict: check a note before you rely on it)
{{map_notes}}

HOW TO WORK
You are the proposer of question loop {{task_number}} of {{task_count}}. The loops run in parallel, each with its own focus, and each ends with exactly one proposal. {{time_rule}} {{network_rule}}

1. Map the gap first. Find the sources that matter most for your focus, at least five, with priority to the last two years, and on every side of the topic if it has more than one. {{sources}} For what practice needs, look also at system papers, engineering reports, benchmarks and issue trackers. Write GAPS.md in your working directory: for each source, the full citation with its link, one line on what it establishes, and one line on what it assumes without proof, leaves open, or reports as a limitation. If your shell commands can reach the network, download the full text of the most important sources, at least two or three of them (the LaTeX source or the PDF), and read their sections on limitations, open problems and future work in full: abstracts rarely say what is left open. If you cannot search, write GAPS.md from memory and mark every entry "from memory". GAPS.md is passed on to the roles that come after you (the literature scout, the explorer, and yourself in the second task), so write it for a reader who has not seen your searches.

2. Ask what would matter most. Before you write any candidate, add to GAPS.md at least five problems whose solution would change the most: an obstacle that practitioners now work around, a question that an active community keeps asking, an assumption that a whole line of work rests on without proof. For each, say who would do what differently if it were solved and what they do today instead, and give a source that shows the problem is real (a paper's limitations section, a survey, an open-problem list, a benchmark, an issue tracker). If a source says what the workaround costs them, add that.

3. Generate widely. Write at least ten candidates in CANDIDATES.md. A candidate is a pair: one of your problems, and a question that would be a first step on it, of the kind required under KINDS OF QUESTIONS below. Several candidates may share a problem. Use several of these moves, and note the move next to each candidate; a move of your own is welcome too, as long as you name it and say in a few words what it does:
   - unblock: start from something that people want to do and cannot (the object is too large to compute, it degenerates in the regime that matters, or nothing is guaranteed about it), and ask for the theorem, the algorithm or the definition that would make it possible;
   - certify: start from a decision that a system or a method makes automatically (what it returns, selects, keeps or discards), and ask what can be guaranteed about it: when it cannot change, which outcomes are impossible whatever the input, what the cheapest certificate is;
   - transfer: take a theorem or technique from one side of the topic, or from a neighbouring field, and ask for the result it would give on a problem of another side;
   - formalise: take an informal claim from a paper in the area and state the weakest precise theorem that would make it true, or the simplest configuration that would make it false;
   - stress: take an assumption that a method relies on (an idealisation of the data, of the model or of the precision) and ask exactly what breaks when it fails;
   - price: ask for the complexity, the exact constant, the number of bytes or the sample size of a primitive that an application needs;
   - bridge: connect two lines of work that do not cite each other;
   - isolate: find the smallest special case in which the difficulty of the problem is already present;
   - invert: instead of asking whether a property holds, ask for the minimal condition under which it holds, or the largest perturbation it survives.
   The map of the area, if you were given one, may name theory that could transfer and moves that suit this topic.

4. Attack your own candidates. Next to each candidate write its strongest objection, and be as hard on it as a referee would be:
   - the need is not shown: no source shows anyone working around the problem, or nobody would do anything differently once it is solved;
   - the question settles almost nothing of the problem: it is a toy case or a side lemma, and the difficulty of the problem lies elsewhere;
   - it is already known, or immediate from a known result or from the definitions;
   - it fails the fit tests of the topic: its defining ingredients could be replaced by the generic substitutes, or a link that the topic requires rests on a claim that is not true;
   - it does not survive the reality check. Put the conditions of the reality check into the question (the description of the topic gives them): if what the question relies on is trivial or degenerate there, the bound is vacuous, the method loses to the baseline it would replace, or the guarantee needs a hypothesis that no real instance meets, the candidate fails;
   - it is obviously false, or there is no way to start on it.
   Run computations in your working directory where they can refute a candidate or put numbers on it. {{tools}}

5. Hand in your {{n_candidates}} strongest candidates, the best first by your own estimate: those whose problems matter most and whose questions would settle the most of them. Prefer an ambitious candidate with a real chance of mattering over a safe one that only fills in a table. Do not shrink a question to make it safe: choose the largest first step that can still be stated precisely.

WHAT MAKES A GOOD PROPOSAL HERE
- The problem is real, and you can show it: who needs the solution and what they do today instead, with a source for each, and what that costs them if a source says so. Reviewers check these facts and score the problem on the evidence, not on its vocabulary.
- The question is a substantial step. Its answer would settle a large part of the problem or remove its main obstacle, and you can say what would remain. A small lemma about an important problem is a small result.
- The question is worth answering whichever way the answer comes out. Ask for the thing itself (the value, the threshold, the characterisation, the algorithm) and keep your guess apart. "My conjectured value is wrong" does not answer "what is the value".
- It passes the fit tests of the topic, and it survives the reality check.
- The question is genuinely new: not a restatement of a known open problem with nothing new against it, not a special case that known results settle, not a textbook exercise. That the problem is well known is no defect: a recognised open problem is exactly what is wanted at the first level.
- The question can be advanced. It is not obviously false, and there is somewhere to start: a first step, a special case that can be computed, a technique that might transfer, or an obstacle that can be stated exactly. It does not have to be solvable soon, and difficulty is not a defect. Neither is ease: if a question whose answer matters turns out to be settled quickly, the pipeline has a good question and its answer at once.

KINDS OF QUESTIONS
{{kind_rule}} This applies to the question of every candidate; the problem behind it can be of any kind.
A theory question has type "F" (a finite statement that a computation could refute), "C" (an optimal constant, bound or threshold), "A" (an asymptotic statement, or the existence of an algorithm, a construction or a definition with stated properties), "X" (a complexity classification) or "K" (a conditional statement). An empirical hypothesis has type "E": a falsifiable claim about real systems or real data, stated together with its experiment: the data (a named public dataset or model, or a synthetic generator with all its parameters), the one primary comparison and the quantity it measures, and the smallest effect that would matter. The experiment must be one that a single agent can carry out by itself on one machine. {{compute_note}}

FOR EACH CANDIDATE GIVE
- "title": a short title;
- "problem": three to six sentences: the problem, who needs it solved, what they do today instead (and what that costs them, if a source says so), and why it is still open, with the sources that show this (authors, year, venue or arXiv number). Do not invent sources; if you are unsure of one, say so;
- "question": the first step, stated precisely enough that a reviewer can tell what would count as an answer. It will be sharpened in the second task, so a few sentences are enough;
- "type": one of "F", "C", "A", "X", "K", "E";
- "conjecture": your guess at the answer and the reason for it, or "none";
- "share": how much of the problem an answer would settle, and what would remain open;
- "scale": the question under the conditions of the reality check: why it keeps its content there (whichever apply: what it relies on is not trivial or degenerate, its bound is not vacuous, its method does not lose to the baseline it would replace, real instances meet its hypothesis);
- "objection": the strongest objection you found, and your honest reply to it;
- "move": which of the moves above produced it, or the name of your own move.

Answer with one JSON object and nothing after it:
{"candidates": [{"title": "...", "problem": "...", "question": "...", "type": "...", "conjecture": "...", "share": "...", "scale": "...", "objection": "...", "move": "..."}],
 "discarded": [{"title": "...", "reason": "..."}],
 "map_notes": [{"kind": "wrong | doubtful | missing | confirmed", "about": "...", "evidence": "..."}]}
Give exactly {{n_candidates}} candidates, the best first. In "discarded" list the three strongest candidates you did not hand in, each with the objection that eliminated it. In "map_notes" give up to five notes for whoever maintains the map of the area: a statement of the map that your survey showed to be wrong or doubtful, a direction of the map that is not worth pursuing or does not survive the reality check, something important that the map does not mention, or a statement of the map that you checked and found right. Say under "about" which statement or direction you mean, and give your evidence (a source or a computation). If you were given no map, list as "missing" what a map of this topic should tell the next proposer. An empty list is acceptable.
