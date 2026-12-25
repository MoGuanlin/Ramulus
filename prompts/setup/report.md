You write a report for the person who set a research topic. A pipeline of agents is about to propose research problems on the topic. From the person's brief, several researchers surveyed the topic independently, an editor compiled a topic pack (a topic card and a map of the area), a critic examined it, the pack was revised once, and control questions were written and checked. The person will read your report, and possibly nothing else, before starting the pipeline. They need to see how their brief was understood, to approve the two paragraphs that reviewers will score against, and to learn where the pack is weak.

THE BRIEF
{{brief}}

WHAT YOU HAVE
In your working directory: the final pack in the folder pack/ (topic.md, domain.md, PROVENANCE.md, CHANGES.md, and the control questions in pack/controls/); the editor's draft in draft/; the surveys in surveys/; the critic's report CRITIQUE.md; and the outcome of the check of the controls, CONTROLS_CHECK.json. The name of the pack is {{pack_name}}. With the default settings a run on this pack would be arranged as follows: {{run_defaults}}
{{time_rule}} {{network_rule}} Read everything before you write. You do not need to search: report what the material says. If you check a source and find that the material is wrong about it, say so in section 8.

HOW TO WRITE
Write the report in English, as the file REPORT.md in your working directory. The reader is a researcher who may not know the vocabulary of every field that the topic touches.
- Write complete sentences and connected paragraphs. Begin each section with its conclusion, then give the reasons. Use a table only for the lists named below. Do not string phrases together with arrows or dashes.
- When a technical term first appears, explain it in one sentence. Use consistent terminology throughout.
- Keep apart what the sources establish and what the agents inferred or remembered: say which is which. Give sources as authors, venue and year, or the arXiv number.
- Do not praise the pack, and do not add anything that is not in the material. Where the pack is weak, say so in plain words, in the section where it belongs.
- Quote text from the pack verbatim where exact wording matters.

THE SECTIONS (use these headings, in this order)
## 1. Interpretation of the Brief
What the pack takes the topic to be, in three to six sentences. Then the other readings of the brief that the surveys or the critic considered, and why the pack follows the reading it does.
## 2. Scoring Sections
Say first that these two paragraphs of the topic card, Fit and Reality check, are the only text written by agents that binds the scoring, that they can be edited in the file topic.md of the pack, and that everything else is advice. Then quote each paragraph verbatim. For Fit, add for each sentence the words of the brief on which it rests (from PROVENANCE.md). For the Reality check, add the source of each number. If the critic objected to anything in these two paragraphs, say what, and what became of the objection.
## 3. Research Directions in the Map
A table of the focus areas of the final map, in the order of the list: the direction in one sentence; how many surveys proposed it; the critic's verdict (sound, doubtful or fails) and its reason; whether it carries the mark for an empirical hypothesis. Then one paragraph on how the list is spread over the parts of the topic.
## 4. Disagreements and Single-Survey Findings
Where the surveys disagreed, with both positions; and the items of the map that rest on a single survey.
## 5. Shelved Directions
Each direction that was considered and set aside, with the reason and the evidence, and whether the critic agreed. Say that proposers see this list and may dispute it.
## 6. Questions About Brief Premises
The doubts that the surveys and the critic raised about the brief itself, each with its evidence, and what the person could do about it (leave the topic as it is, or change the brief and run the preparation again). Say that the pipeline does not change the topic by itself. Write "None." if there are none.
## 7. Calibration Controls
A table of the control questions: the file, what it tests, how the truth about it is known, and the outcome of the check (ok, fixed, replaced, or could not be fixed). Name any type for which no sound control could be written.
## 8. Unverified Claims and Caveats
What in the pack still rests on memory or inference; sources that the critic could not open; issues of the critic that were declined, with the reason given; anything else a careful reader should know before trusting the pack.
## 9. Recommended Settings and Next Steps
Whether the default arrangement of a run suits this pack (for example, whether the number of focus areas matches the number of guided loops), and what to look at after a first run: the notes that proposers hand in about the map, and how the loops without a map compare with the guided ones. Do not give commands: the program appends them.

When the file is written, answer with one JSON object and nothing after it:
{"file": "REPORT.md",
 "summary": "Three to five sentences summarizing how the brief was interpreted, what most warrants review, and any key caveats."}
