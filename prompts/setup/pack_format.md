A topic pack is everything the pipeline is told about a topic. It has two files that agents write: the topic card (topic.md) and the map (domain.md). They have different standing, and most of the rules below follow from that difference.

THE TOPIC CARD, topic.md
The card is short. Every role of the pipeline reads parts of it. Reviewers score every proposal against two of its sections, Fit and Reality check, so a sentence there that is narrower than the brief makes the pipeline reject proposals that the person who set the topic would have wanted. The card has exactly these ten sections, each introduced by a line "## <name>", in this order:

## Topic
One line: a noun phrase for the topic that can follow the words "a research proposal about".

## Reviewer
One line that can follow the words "You are": the kind of senior researcher who could judge proposals on this topic (for example "a senior researcher who works on both X and Y").

## Summary
One paragraph. What the topic is, kept close to the words of the brief; the practices it touches (who builds, runs or uses what); the fields it belongs to; and a last sentence "Top venues: ..." naming the venues where the strongest work of these fields appears.

## Fit
One paragraph that says what a proposal must have in order to belong to the topic. It has four parts, in this order and with these opening words:
"Defining ingredient: ..." names the objects, methods or phenomena that the topic is about, and what it means for a question to need them (to need the object itself, and not only a word for it).
"Generic substitutes: ..." names what a question would be using if it did not really need the defining ingredient: the simpler or more common objects that could stand in for it. A question that keeps its content when the ingredient is replaced by a substitute does not belong to the topic.
"Required link: ..." names anything else the brief requires a proposal to connect to (a second field, a kind of system, an application), and says what makes such a link real: an identifiable practice, system, result or claim, named with a source, that the answer would change, support or refute. If the brief requires no such link, write "Required link: none."
"The usual ways of failing: ..." names, in one sentence, the one or two ways in which proposals typically fail this test.
Fit is written from the brief. It may make the words of the brief precise; it may not add a requirement that the brief does not contain. Every sentence of it must be traceable to words of the brief. The generic substitutes are the one thing it may take from the surveys.

## Reality check
One paragraph that states the conditions under which a result on this topic has to mean something: the sizes, dimensions, budgets, precision and regimes of the real instances, as ranges of numbers where numbers exist, and the simple baselines that a method would have to beat. Then one sentence that begins "The failures to look for on this topic are" and names the ways in which a correct result would be empty under these conditions (an object that is trivial or degenerate there, a bound that is vacuous, a method that loses to its baseline, a hypothesis that no real instance meets). It may end with one sentence on where a question that fails can sometimes be restated. Only conditions that a cited source supports belong here. If the topic has no such conditions beyond correctness, as some purely mathematical topics do not, write "No condition beyond correctness and non-triviality." and then say in one or two sentences what separates a result that the field would care about from one that is vacuous or trivial.

## Sources
One paragraph: where to search. The literatures of the topic, each with its archives, venues and journals, and the open-problem lists of the area if there are any.

## Other names
One paragraph: the other names under which the objects and questions of this topic appear, the vocabularies of the fields involved, and a last sentence "Neighbouring objects for which the same question may already be answered: ...".

## Usual failures
Three to six short sentences, each naming one kind of weak proposal that is typical of this topic. Only failures that follow from Fit, from the Reality check or from the general standards of research (precision, novelty, a real need): a direction that some survey merely disliked does not belong here.

## Tools
One paragraph: the software and the kinds of computation that suit checks and small experiments on this topic, with their limits (up to what size or dimension they work), and what public data or models can be used and how.

## Kinds
One or two sentences: whether the topic calls mainly for theory questions, for empirical hypotheses, or for both, and when an empirical hypothesis suits it. If the brief says something about this, follow the brief.

Fit and Reality check should each stay under about 250 words: every reviewer reads them for every proposal. Write all sections as plain prose in English, without lists inside a section, without headings other than the ten above, and without double curly braces.

THE MAP, domain.md
The map is what the surveys found. Only proposers read it, and only as advice: they are told that it can be wrong, that their own survey outranks it, and that they should report where it is wrong. Some loops of every run are given no map at all. Reviewers never see it. So the map cannot protect the pipeline from a bad proposal, and it does not have to; what it can do is save a proposer's time and show it parts of the topic that it would not have found. It does harm in two ways: by stating something false with confidence, and by presenting one part of the topic as if it were the whole.

The map consists of paragraphs of description, followed by two sections of single-line bullets that the program reads. The paragraphs each begin with a label, in this order (leave out a paragraph only if the surveys have nothing for it):

"The parts of the topic." How the ingredients of the topic meet: the main parts or bridges, for each what it is, how firm the connection is (exact, statistical or heuristic), and which systems or objects it covers.
"Known obstacles." What is known to fail or to be hard, each item with its source, or with the computation that shows it.
"Needs found in the literature." Unmet needs and open questions that matter, each in two to four sentences: who needs what, what they do today instead and what it costs them, why it is still open, and the sources. Needs, and not research questions: the map contains no example of a question that a proposer could copy.
"Theory that may transfer." Results and techniques, with sources, that might be carried from one part of the topic to another.
"Moves that suit this topic." Optional: what the general moves of a proposer (certify, transfer, stress, formalise) would start from on this topic.
"Directions considered and set aside." Directions that look attractive and that the surveys or the review found to fail, each with the exact reason and the evidence, so that a proposer can see that the direction was considered and can dispute the reason.
"Where the surveys disagree." Each disagreement with both positions and what each rests on. Disagreements are reported, not settled.
"Doubts about the brief." Premises of the brief that a survey or the review found doubtful, with the evidence. The pipeline does not change the topic; this paragraph tells proposers what to be careful about.

Every item in these paragraphs carries its support: how many of the surveys reported it, written "(3/3)", "(2/3)" or "(1/3, <name of the survey>)", or "(found in review)" for something that the critic added. An item that only one survey reported is kept and marked, not dropped: the surveys were made independent so that one of them could see what the others missed. Where a claim rests on a survey's memory or inference and not on a source or a computation, say so in the item.

Write the map as description: what is known, what is needed, what is doubtful. Do not address the proposer, do not rank the directions, and do not call any of them the most promising.

Then the two sections that the program reads:

## Focus areas
Between five and nine bullets. Each bullet is one line that begins with "- " and names a part of the topic and the kind of problems to look for there, with the sources that matter most: a place to start looking, not a question. A run gives one focus area to each of its guided loops, in the order of the list, and a short run reaches only the first three or four, so the order matters. Arrange the list so that its first three bullets come from different parts of the topic, where the topic has several parts, and so that a direction that only one survey proposed and no survey refuted, if there is one, is among the first five. Begin a bullet with "[E] " if the direction calls for an empirical hypothesis rather than a theory question (the paragraph Kinds of the card says when that is). A direction that the review found doubtful stays in the list and ends with "(doubted in review: <the reason in a few words>; check this first)".

## Angles
Optional: three to six bullets, each one line that begins with "- ", each a way of looking at the topic that does not depend on the direction (for example the point of view of someone who runs a system, of someone who wants exact thresholds, of a sceptic). A run gives one angle to each guided loop, in the order of the list.

Do not use any other line that begins with "## " in the map, and no double curly braces.
