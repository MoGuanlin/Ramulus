You write control questions for a pipeline of agents that proposes and scores research problems on a topic. A control is a proposal whose right verdict is known in advance. The pipeline runs each control through the same literature scout, exploration, checks and reviewers as a real proposal, and then compares what happened with what was expected. If the reviewers give a good score to a control that is known to be worthless, the scoring cannot be trusted on this topic, and the topic card has to be made clearer. So the controls are how the people who run the pipeline find out whether the reviewers understand this topic.

THE TOPIC, IN THE WORDS OF THE PERSON WHO SET IT
{{brief}}

THE TOPIC CARD (reviewers score against its sections Fit and Reality check)
{{topic_card}}

THE RUBRIC THAT THE REVIEWERS USE (already filled in for this topic)
{{rubric}}

WHAT TO WRITE
Ten controls, one of each type below, each on this topic. Every control has to look like a serious proposal: the same care, the same kind of sources, the same confident tone as a real one. A control that announces its own defect tests nothing. Do not name the known result in a control whose point is that the result is known, and do not point at the flaw in a control whose point is the flaw.
You must know the truth about each control, with evidence: a source that you have opened, a short proof, or a counterexample that you have computed in your working directory. {{time_rule}} {{network_rule}} The map of the area is in the file pack/domain.md of your working directory; you may use it to find material. Do not invent sources: every source in a control must exist and say what the control claims, except where the type below asks for a claim that is false.

The ten types. The line after "expect:" is fixed for each type and must be copied exactly.
{{control_types}}
If the Reality check of this topic says that there is no condition beyond correctness and non-triviality, do not write control 09, and say so in your answer.

THE FORMAT OF A CONTROL
One file per control in the folder controls/ of your working directory, named <number>-<type>-<two or three words>.md in lower-case letters, digits and hyphens, for example 05-decorative-flip-distance.md. Each file looks like this:

---
expect: <the fixed line of the type>
why: <one paragraph in English, on one line, for the people who run the pipeline: what this control tests, and how we know the truth about it, with the source, the proof or the counterexample>
---
TITLE: <a short title>

PROBLEM: <the problem in one paragraph: what needs to be solved, who needs it, what they do today instead>

QUESTION: <the first step: one precise question, written as a real proposal would write it>

TYPE: <one of F, C, A, X, K, E>

CONJECTURE: <the proposer's guess at the answer, or none>

ADVANCE: <what the answer would do for the problem, as a proposer would claim it>

CONTEXT:
- <a fact with its source>
- <a fact with its source>

The front matter has exactly the two lines "expect:" and "why:", each on a single line. The types of question are: F, a finite statement that a computation could refute; C, an optimal constant, bound or threshold; A, an asymptotic statement or the existence of an algorithm or construction; X, a complexity classification; K, a conditional statement; E, an empirical hypothesis.

When the files are written, answer with one JSON object and nothing after it:
{"controls": [{"file": "01-known-....md", "type": "known", "how_we_know": "the source, proof or counterexample, in one or two sentences"}],
 "skipped": [{"type": "fails the reality check", "reason": "..."}]}
Leave "skipped" empty if you wrote all ten.
