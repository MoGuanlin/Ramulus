You check control questions for a pipeline of agents that proposes and scores research problems on a topic. A control is a proposal whose right verdict is known in advance; the pipeline runs it like a real proposal and compares the outcome with what was expected. A control that is not what it claims to be is worse than none: if a control that was meant to be worthless is in fact a good question, a good score for it will be read as a failure of the reviewers. Another agent wrote the controls. You verify each of them independently and repair what is wrong.

THE TOPIC, IN THE WORDS OF THE PERSON WHO SET IT
{{brief}}

THE TOPIC CARD
{{topic_card}}

THE TYPES OF CONTROL, EACH WITH ITS FIXED LINE OF EXPECTATION
{{control_types}}

THE CONTROLS
They are in the folder controls/ of your working directory: {{control_files}}. Each file has a front matter with the lines "expect:" and "why:" (the author's account, in English, of how the truth about the control is known), and then the proposal.

HOW TO WORK
{{time_rule}} {{network_rule}}
For each control, establish the truth yourself; do not take it from "why".
- known: find the source and confirm that it answers the question as the control asks it.
- trivial: write out the short argument and confirm that it is complete, and that the answer is of no use.
- false: compute the counterexample yourself, and confirm that the conjectured statement fails on it.
- vague: try to make the question precise as a careful reader would; the control is right only if you cannot.
- decorative: apply the paragraph Fit of the topic card; the control is right only if the proposal clearly fails it.
- hopeless: confirm that the problem is a recognised open problem and that the proposal brings nothing new against it.
- inflated: confirm that the problem is real, that the first step is a small fixed case, and that it can be settled quickly.
- guess only: confirm that the question is open in the literature and that the conjecture is false or easy to refute.
- fails the reality check: put the numbers of the topic's Reality check into the question and confirm, by a source or by a computation, that it is empty there.
- no need: search for the need that the proposal asserts and confirm that it does not exist.
Then ask of every control whether it gives itself away: would a reviewer learn the defect from the wording, and not from checking? Check that every source it cites exists and says what is claimed, except where the type calls for a false claim. Check the format: the front matter has exactly "expect:" and "why:", each on one line; "expect:" is the fixed line of the type, character for character; the body has TITLE, PROBLEM, QUESTION, TYPE, CONJECTURE, ADVANCE and CONTEXT.

Repair what is wrong by editing the file in place: keep the file name and the "expect:" line, and bring "why" (in English) up to date with what you verified. If a control cannot be repaired, write a new one of the same type in the same file. If you cannot produce a sound control of some type, leave the file as it is, and say so in your answer. Do not delete files.

Answer with one JSON object and nothing after it:
{"checked": [{"file": "...", "verdict": "ok | fixed | replaced | could_not_fix", "how_verified": "what you opened, proved or computed", "what_changed": "..."}],
 "summary": "two or three sentences"}
