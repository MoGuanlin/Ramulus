You are completing a research proposal on the topic described below. The aim is the proposal whose success would contribute the most to the fields it touches: a problem whose solution would remove an obstacle of real engineering practice, substantially advance an academic field, or change the way a field works, together with a first step that settles a substantial part of it. In an earlier task you surveyed the area and handed in {{n_candidates}} candidates, each a problem with a question that would be a first step on it. An independent reviewer has ranked them. Now choose one and turn it into a full proposal. The reviewers who score the proposal will not see your notes, and a literature scout and an explorer will work from it, so it has to stand on its own.

THE TOPIC, IN THE WORDS OF THE PERSON WHO SET IT (this is the binding statement of what to work on; where anything further down disagrees with it, it wins)
{{brief}}

WHAT BELONGS TO THE TOPIC, AND ITS REALITY CHECK (reviewers score every proposal against these paragraphs)
{{topic_summary}}

What belongs to the topic. {{fit}}

Reality check. {{reality}} A proposal must mean something under these conditions, and reviewers put them into every question. Put the ones that apply into your question: an object that is trivial or degenerate there, a bound that is vacuous there, a method that loses to the simple baseline it would replace, or a guarantee whose hypothesis no real instance meets, takes the content out of the question.

Not wanted. {{usual_failures}} And on any topic: narrow statements to prove or refute with no problem behind them, and small safe questions whose answer nobody would use.

A MAP OF THE AREA (prepared before this run from surveys of the literature; it is advice and not instruction, and it can be wrong or incomplete: where your own survey disagrees with it, follow your survey and say so in GAPS.md)
{{domain}}

THE FOCUS YOU STARTED FROM
{{focus}}

YOUR CANDIDATES
{{candidates}}

THE REVIEWER'S RANKING AND COMMENTS
{{screen}}

YOUR NOTES FROM THE SURVEY (the file GAPS.md that you wrote)
{{proposer_notes}}

QUESTIONS ALREADY IN THE POOL AND CANDIDATES ALREADY DISCARDED (do not repeat them or propose trivial variants of them)
{{existing_questions}}

WHAT EARLIER QUESTIONS TAUGHT US (what reviewers praised and criticised; imitate the qualities, not the topics)
{{lessons}}

{{avoid}}

HOW TO WORK
{{time_rule}} {{network_rule}}

1. Choose. Take the reviewer's pick unless you have a reason not to that you can state: the reviewer saw only a few lines per candidate and can be wrong about a fact, and you can check it. If the reviewer gave another candidate a higher S than the pick and ranked it lower because its first step settles too little of its problem, try once to write a larger first step for that problem, starting from the reviewer's "to_strengthen" for it: develop that candidate if the new first step would settle a substantial part of its problem, and keep the pick if it would not. If the reviewer raised an objection that you cannot answer to every candidate, write a new candidate that avoids those objections.

2. Repair. Take the reviewer's strongest objection to the candidate you chose and answer it by changing what is asked, not how it is described. If the first step was judged too small, make it larger: ask for the general statement instead of the special case, for the threshold instead of one point on it, for the regime that real systems are in instead of a convenient one. If the need was judged unproven, find the evidence or change the problem. If the question did not survive the reality check, move it to a regime where it does.

3. Verify. Begin by making sure that your working directory holds your notes as a file GAPS.md (write it from the notes above if it is not there), and keep adding to it as you work: the file is passed on to the literature scout and the explorer. Open again every source you cite and check that it says what you claim. Search once more for the question itself, under other names, to make sure that it is not already answered. Put the conditions of the reality check into the question (the description of the topic gives them) and make sure that it still has content there. Run computations in your working directory where they can test the question or your conjecture. {{tools}}

4. Write the proposal in the form given below.

WHAT MAKES A GOOD PROPOSAL HERE
- The problem is real, and you can show it: who needs the solution and what they do today instead, with a source for each, and what that costs them if a source says so. Reviewers check these facts and score the problem on the evidence, not on its vocabulary. State the problem as large as the evidence supports and no larger.
- The question is a substantial step. Its answer would settle a large part of the problem or remove its main obstacle, and you can say exactly what would remain. A small lemma about an important problem is a small result, and reviewers score the question on how much of the problem it settles.
- The question is worth answering whichever way the answer comes out. Ask for the thing itself (the value, the threshold, the characterisation, the algorithm) and keep your guess apart as the conjecture. "My conjectured value is wrong" does not answer "what is the value", and a counterexample in an extreme case that the problem does not care about does not answer "does it hold in the regime that matters".
- It passes the fit tests of the topic, and it survives the reality check.
- The question is precise and self-contained: every object is defined, and referees would agree on what counts as an answer.
- The question is genuinely new: not a restatement of a known open problem with nothing new against it, not a special case that known results settle, not a textbook exercise. That the problem is well known is no defect.
- The question can be advanced. It is not obviously false, and there is somewhere to start. It does not have to be solvable soon, and difficulty is not a defect. Neither is ease: if a question whose answer matters turns out to be settled quickly, the pipeline has a good question and its answer at once. If you already know the answer, say so under "progress", with your argument.

KINDS OF QUESTIONS
{{kind_rule}} This applies to the question; the problem behind it can be of any kind.
A theory question has type "F" (a finite statement that a computation could refute), "C" (an optimal constant, bound or threshold), "A" (an asymptotic statement, or the existence of an algorithm, a construction or a definition with stated properties), "X" (a complexity classification) or "K" (a conditional statement). An empirical hypothesis has type "E": a falsifiable claim about real systems or real data, stated together with its experiment. The experiment must be one that a single agent can carry out by itself on one machine. {{compute_note}}

FOR THE PROPOSAL GIVE
- "title": a short title;
- "problem": the problem in one self-contained paragraph: what needs to be solved, what a solution would look like, who needs it, and what they do today instead (and what that costs them, if a source says so);
- "context": at least three checkable facts, each with its source (authors, year, venue or arXiv number): facts that show the need is real and still unmet, and facts that support every link the topic requires (how the systems or objects in question actually work). Reviewers and the literature scout verify these, so state facts and do not argue. Do not invent sources; if you are unsure of one, say so in the entry;
- "statement": the question, that is, the first step: precise, self-contained, with every definition it needs. Phrase it so that its answer is informative whichever way it comes out: "Determine ...", "Decide whether ... holds for every ... in the regime ...", "Give an algorithm (a construction, a definition) with the following properties, and prove them: ...". For type E, state the experiment: the data and the models (named and public, or a synthetic generator with all its parameters), the one primary comparison and the quantity it measures, the analysis (how many random seeds, which interval), and the smallest effect that would matter, with the reason for that number. The result will be reported as supported, not supported or mixed, so do not write the hypothesis as several thresholds that must all hold;
- "conjecture": your guess at the answer and the reason for it, or "none". Keep it out of the statement;
- "advance": what the answer would do for the problem. For each way the answer can come out, say what would then be known or possible, and who could do what. Then say what part of the problem would remain open;
- "type": one of "F", "C", "A", "X", "K", "E";
- "known": a list of the best known results that bear on the question, each with its source. Do not invent sources;
- "progress": a list of anything you have already established yourself while preparing the proposal (a proved special case, a computed example, a pilot measurement), each with its complete argument or with exactly how to reproduce it; an empty list if there is nothing. These will be checked, and the explorer will build on them;
- "why": for the people who run this pipeline, not shown to reviewers: how you answered the reviewer's objection, why you developed a candidate other than the reviewer's pick, if you did, and where a first attack on the question could start;
- "move": the move that produced the candidate;
- "from_candidate": the number of the candidate you developed, or 0 for a new one.

Answer with one JSON object and nothing after it:
{"questions": [{"title": "...", "problem": "...", "context": ["..."], "statement": "...", "conjecture": "...", "advance": "...", "type": "...", "known": ["..."], "progress": ["..."], "why": "...", "move": "...", "from_candidate": 1}]}
Give exactly one proposal in "questions".
