# Problem Packs

A problem pack isolates all problem-specific content for a research campaign. The core protocol—roles, exploration-tree semantics, evidence standards, and structural validator—is completely generic and lives in `ramulus/protocol/templates/`.

Most users do not need to author a problem pack by hand: `ramulus new <workspace> --question Q --baseline PATH...` launches a `problem_setup` child agent to draft the pack from your research question and source documents, followed by `ramulus review`, `ramulus approve`, and `ramulus revise`. This guide documents the pack schema for reviewing drafts or authoring packs manually; see the [Usage Guide](../docs/USAGE.md) for an end-to-end walkthrough.

```text
problems/<pack>/
  pack.json        problem definition (only title, objective, closure_statements, baseline required)
  slots/<name>.md  optional handwritten template slot overrides inserted verbatim
```

To author a pack manually, copy `problems/_skeleton/` and replace every `[bracketed placeholder]` in `pack.json`. Preview the four rendered protocol files with `ramulus render --pack problems/<pack> --out /tmp/preview`. `ramulus new` refuses any pack that fails the validation checks below.

## `pack.json`

Required keys:

| Key | Description |
|---|---|
| `title` | Short problem title. The protocol heading renders as `<title> research prompt`. |
| `objective` | Precise single-paragraph statement of the research objective for Section 1. May be omitted only if both `slots/objective_and_closure.md` and `slots/agents_objective_bullet.md` are handwritten. |
| `closure_statements` | `[{id, summary, label?}]`: one or more outcomes that close the campaign (Section 1). `close_campaign` references outcomes by `id`. |
| `baseline` | `[{key, summary, dir?}]`: accepted `CREDIBLE` baseline papers. `dir` defaults to `references/baseline/<key>`. |

Optional keys and defaults:

| Key | Default | Description |
|---|---|---|
| `definitions` | none | Markdown definitions opening Section 1 before the objective. |
| `scope_rule` | Each result applies only within its accepted model, input class, and hypotheses | Scope transfer rule inserted into Section 1 and `AGENTS.md`. |
| `research_directions` | `POSITIVE`, `NEGATIVE`, `SHARED` | `[{label, meaning}]`: soft classification tags (uppercase labels). |
| `root_direction` | `SHARED` (or last label if absent) | Direction recorded on `N0000`. |
| `bounds` | none | `[{name, better: higher\|lower, initial, initial_statement, initial_evidence, description?, example?, kind?, comparison: fraction\|none}]`: quantitative bounds tracked across the campaign. `initial_evidence` is a workspace path or `baseline:<key>` (resolving to that paper's first transcription). Default `comparison: fraction` accepts only strict improvements. |
| `closure_claim_key` | `problem_resolution` | Required `claim_key` on the node that closes the campaign, checked by `verify_tree.py`. |
| `pack_id` | lowercased `title` joined with `_` | Short pack identifier. |
| `references_index`, `context_dir` | `references/README.md`, `references/context` | Reference index file and background-only directory. |
| `known_implications` | none | Known starting implications recorded on `N0000` at initialization. |
| `golden_campaign_slots` | none | Path to the `workspace_path` and `workspace_note` values that `ramulus render --parity` uses. |

## Slots

Every template slot resolves in this order:

1. Handwritten `slots/<name>.md` in the problem pack, inserted byte-for-byte.
2. Derived text generated from `pack.json` by `ramulus/protocol/derive.py`.
3. Generic default text in `ramulus/protocol/defaults/<name>.md`.

Each workspace materializes all resolved slots into `.ramulus/pack/` at creation or approval, so future changes to defaults or derivation logic never alter active campaigns. The reference `three_dim_emst` pack provides handwritten files for all slots.

| Slot | Fallback Source | Target Location |
|---|---|---|
| `title`, `objective_and_closure` | Derived: title, definitions, objective, closure statements, scope rule | `RESEARCH_PROMPT.md` title and Section 1. |
| `baseline_list` | Derived: baseline entries | Section 2. |
| `baseline_intro`, `baseline_exclusions` | Default | Section 2. |
| `artifacts_description` | Default | Section 3. |
| `registry_bounds_item` | Derived: bounds | Section 3 registry bounds section. |
| `bound_names`, `bound_example` | Derived: bounds (empty when no bounds configured) | Sections 5 and 10 (prefixed with a leading space when non-empty). |
| `root_forbidden_formulations`, `root_forbidden_framework` | Default | Section 4.2 root boundary constraints. |
| `exhausted_missing_link_examples`, `scope_limited_examples`, `selector_scope_examples` | Default | Section 4.3 and `route_selection/README.md`. |
| `investigation_kinds`, `construction_deliverables`, `proved_meaning`, `artifact_requirements` | Default | Sections 5, 7, and 8 node deliverables and proof standards. |
| `direction_definitions`, `direction_enum_list`, `direction_enum_bar`, `validator_direction_set` | Derived: research directions | Prose, node schema, JSON contract, and validator direction set. |
| `root_direction` | Derived | Section 9 (`N0000` direction). |
| `root_baseline_phrase`, `initial_bounds_phrase`, `bound_update_rule` | Derived: baseline, bounds, closure statements | Sections 9 and 10 starting bounds and update rules. |
| `closure_outcomes_phrase`, `closure_proves_phrase`, `closure_claim_key` | Derived: closure statements and closure key | Section 10 and validator closure check. |
| `agents_objective_bullet`, `agents_scope_bullets` | Derived: objective, scope rule, bounds | `AGENTS.md` `Research scope` section (each ending with a newline). |
| `selector_nonclosure_sentence` | Default | `route_selection/README.md` non-closure progress guidance. |

Campaign-level slots (`workspace_path`, `workspace_note`, `max_children`, `max_open_nodes`, `max_open_nodes_ordinal`, `max_open_nodes_value`, `min_open_nodes`) are supplied by workspace configuration rather than the problem pack. Inspect all slots in context with:

```bash
rg -n '\{\{slot:' ramulus/protocol/templates
```

## Validation

`load_pack` rejects packs with any of the following errors:

- Missing required fields, empty `closure_statements` or `baseline`, or duplicate IDs, keys, direction labels, or bound names.
- A bound missing `name`, `better`, `initial`, `initial_statement`, or `initial_evidence`, or using an unknown `better` or `comparison` value.
- `root_direction` not listed in `research_directions`.
- Any slot with no available source or containing unresolved `{{slot:...}}` placeholders.
- Handwritten `closure_claim_key`, `root_direction`, `validator_direction_set`, or `direction_enum_bar` slots disagreeing with `pack.json`.
- A baseline directory pointing outside `references/` or a bound's `baseline:<key>` referencing an unknown baseline key.

Drafts submitted by `problem_setup` undergo additional checks: every supplied baseline document must map 1-to-1 to a baseline entry without omissions, merges, or invented entries; every baseline directory must contain a Markdown transcription; no unknown slot files or symlinks may be present; and the pack must render cleanly.
