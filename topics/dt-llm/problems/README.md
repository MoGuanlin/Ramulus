# Seed Problems (`dt-llm`)

This optional directory is intentionally empty. Guided loops rely on the literature-grounded needs listed in `../domain.md` rather than fixed seed problems, avoiding anchoring multiple loops onto narrow templates.

To add optional seed problems for guided loops:
- Place one `.md` file per problem in this directory using the two-level proposal format (`TITLE:`, `PROBLEM:`, `QUESTION:`, `TYPE:`, `CONJECTURE:`, `ADVANCE:`, `CONTEXT:`, as in `../controls/`).
- Prefix a filename with `_` to disable it without deleting the file.

Seed problems are assigned round-robin to guided loops and are never passed to free loops.
