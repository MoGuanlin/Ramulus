# Protocol Notes

## Origin of the Protocol Text

Workspace protocol files are rendered from generic templates in `ramulus/protocol/templates/` combined with problem-pack slots. When a campaign runs under the engine, the system insertions in `ramulus/protocol/system_additions/` are added to the text. They do not delete or rewrite any sentence of the protocol, and `ramulus render --parity` renders the protocol without them.

### System Insertions

| Insertion | Location | Purpose |
|---|---|---|
| `sys_workspace_interfaces` | `RESEARCH_PROMPT.md` Section 3, after `artifacts/NXXXX/` | Documents the `.ramulus/` engine state directory as runtime state rather than research evidence. |
| `sys_external_sources` | `RESEARCH_PROMPT.md` Section 2, after credible external papers | Specifies engine-managed downloads via `fetch_source` into `artifacts/NXXXX/sources/` with URL, timestamp, SHA-256 digest, immediate freezing, and submission through `external_sources` and `source_checks`. |
| `sys_agents_section` | End of `AGENTS.md` | Adds `System enforcement`: control state changes only through role-gated engine tools; points to role contract locations. |
| `sys_recommendation_fields` | `route_selection/README.md` JSON contract | Adds `closed_ancestors`, `dominating_node`, `missing_link`, and `missing_link_evidence`. |
| `sys_route_fields` | Same contract, per route | Adds `claim_key`, `precise_bounded_claim`, acceptance/rejection criteria, proof obligations, structural distinction, sources, check targets, assumptions, cross-dependencies, and prior-work comparison. |
| `sys_closure_fields` | Same contract, `closure_link` | Adds `mechanism`, `support`, `support_paths`, `outcome_effect`, `established_implications`, and `unproved_obligations`. |
| `sys_contract_notes` | Same file, after serialization note | Maps contract fields to Sections 4.3, 5, and 6, `TERMINATE` ancestor closure, and `submit_selector_report`. |
| `sys_root_contract_notes` | Same file, after `ROOT` field notes | Documents the root-level contract rules: `EXPAND` for a recommended route, `TERMINATE / EXHAUSTED` with per-candidate missing links for no route, both with `closed_ancestors: []`. |

Every added field captures information the protocol already requires in selector reports or node cards—such as ancestors closed by `TERMINATE` (Section 4.3, decision 2), dominating nodes and missing links (Section 4.3), closure-link support and remaining obligations (`Closure link and support`), and Section 6 node-card sections. These fields enable deterministic validation and engine-rendered node cards without adding mathematical requirements.

<a id="credible-external-papers"></a>

### Credible External Papers

Section 2 permits citing results from credible external papers directly without re-proof under strict verification rules:

- **Qualifying venues**: peer-reviewed journals, refereed conference proceedings, or standard textbooks. Preprints, unrefereed notes, theses, and results merely cited without proof inside another paper do not qualify.
- **Engine download**: the published version or authors' version must be downloaded from the publisher, authors, or an open archive such as arXiv (for textbooks, the chapters containing the cited statement and its definitions). Papers that cannot be downloaded cannot be cited, and downloaded copies never become baseline documents.
- **Transcription and bibliographic record**: the node's artifact directory must store a Markdown transcription of the cited statement with all required definitions and hypotheses, plus full reference metadata (authors, title, venue, year, and DOI or stable URL).
- **Independent checker audit**: the node's checker verifies venue eligibility, copy authenticity, transcription fidelity, and hypothesis satisfaction at the point of use. Any audit failure is a formal objection requiring `NOT_CREDIBLE`.

In the engine, `fetch_source` performs the download and freezes the file under `artifacts/NXXXX/sources/`; `submit_construction` validates `external_sources` against engine-downloaded copies, transcriptions, and reference fields; and `submit_check` requires a `source_checks` verdict for every cited source, permitting `CREDIBLE` only when all verdicts are `VERIFIED`.

The rule ledger records these constraints as `RP-2-21` through `RP-2-28` and `AG-scope-22` through `AG-scope-27`, enforced mechanically by `engine.citations`. Substantive verification of peer-review status and transcription fidelity remains with the independent checker.

<a id="route-admission-and-support-scoping"></a>

### Route Admission and Support Scoping

Section 4.3 separates two requirements on a route:

1. **Closure path**: every route (including root-level routes) must state how its result enters a proof or counterexample satisfying Section 1 along an explicit dependency chain—or end at a credible bound improvement or another Section 1 milestone, each of which is a concrete use in its own right.
2. **Next-proposition support**: concrete, checkable plausibility evidence is required **only** for the specific proposition to be tested next. Evidence about later steps is neither required nor a ground for rejection.

At `N0000`, any route that meets the route-content, closure-path, and next-proposition support requirements materially advances the objective. Root reports that recommend no route are held to the `TERMINATE / EXHAUSTED` standards.

### Root-Level Selection

The `Root-level selection` rules prevent vacuous `EXHAUSTED` reports at `N0000` while keeping the standards for continuing a route:

- **Complementary originality**: devising new approaches adds to—rather than replaces—candidates from the literature, completed work, and earlier reports; selectors recommend the most promising qualified candidate whether new or previously identified.
- **Next-step evaluation**: every candidate is judged by the next proposition its route tests, not by whether that single step resolves the entire problem. Refuting a stronger form of a candidate rejects only that stronger form and does not substitute for attempting to obtain support for the target proposition.
- **Required coverage for no-route reports**: a report recommending `EXPAND` needs only to justify its single chosen route. A no-route (`TERMINATE / EXHAUSTED`) report targeting `N0000` must evaluate the most promising next step of each open closure path left by completed work, the most promising route toward each standalone Section 1 progress target, the most promising literature directions, and the most promising unrefuted directions from earlier reports.
- **Non-tautological per-candidate missing links**: for each candidate rejected for lack of support, the report records the support attempt, its outcome, and the specific step the attempt needed and failed to supply. Prior reports' lack-of-support judgments are not negative evidence. A step required by every route to closure (such as one equivalent to a Section 1 closure statement) restates the problem's difficulty and does not qualify as a missing link.

The engine's contract structure remains uniform across root and non-root `EXHAUSTED` reports: `missing_link` records per-candidate missing links and `missing_link_evidence` records the completed work or attempts establishing them.

### Role- and Mode-Filtered Child Instructions

Full protocol files remain intact in the workspace, while each child's job home `AGENTS.md` receives verbatim excerpts of every `RESEARCH_PROMPT.md` block (and `route_selection/README.md` block for selectors) applicable to its role and assignment mode, preserving original section numbers. Constructors and checkers receive complete Sections 1, 2, and 7 minus root-only rules. Workspace `AGENTS.md` child rules are not repeated because they duplicate protocol rules tracked in the rule ledger.

When a single template paragraph spans multiple roles, `home_break_before` in `rules.json` marks exact sentence boundaries so the excerpt builder partitions complete sentences verbatim and labels sections with `home_headings`. Reassembling partitioned sentences and delimiters must reproduce the template byte-for-byte; matching text inside problem slots or code blocks never triggers a split.

For route selectors, `selector_modes` and `selector_part` organize procedures, decision rules, and root-owned tree transitions so each assignment displays only the workflow and report fields relevant to its active mode (`ROOT`, `NORMAL`, `REVIEW`, or `FOLLOW_UP`) alongside shared decision rules and the full JSON contract.

<a id="open-node-floor"></a>

### Open-Node Floor

An upper cap on open frontier nodes (`max_open_nodes`) prevents runaway breadth but does not prevent a frontier from shrinking to a handful of branches. Section 4.2 (RP-4.2-43) adds a per-campaign floor (`min_open_nodes`, default `1`, never exceeding `max_open_nodes`). Whenever the open frontier falls below this floor under the normal non-paused, pre-closure conditions, the root assigns fresh `N0000` selectors sequentially, handling no-route reports identically to the empty-frontier rule. With the default of `1`, this is the empty-frontier rule.

### Configurable Limits

Campaigns configure `max_children`, `max_open_nodes`, and `min_open_nodes` via campaign slots (`max_children`, `max_open_nodes`, `max_open_nodes_ordinal`, `max_open_nodes_value`, `min_open_nodes`), which populate both the protocol prose (defaults: six, ten, one) and the validator's `MAX_OPEN_NODES` constant. Template-form entries in the rule ledger (e.g., `RP-4.1-02`, `RP-4.2-03`, `RP-4.2-41`, `AG-roles-11`) ensure rule verification matches each campaign's configured limits. The two-repair-round threshold before salvage remains fixed.

### Problem Setup

The `problem_setup` role executes before any campaign protocol exists and introduces no new research rules. It drafts the pack and slots for operator approval prior to rendering; once approved, the research question, baseline documents, rendered protocol files, and transcriptions become fixed inputs governed by Section 3.

### Review and Progress Discipline

Section 4.3 (`RP-4.3-108`, `RP-4.3-113`–`RP-4.3-115`) enforces substantive progress checks during route reviews:

- Reviewing selectors compare each of the last three nodes' expected effect against its independent check verdict, stating what was resolved, what remains open, and any newly introduced assumptions or proof obligations.
- Strengthening a conditional claim whose key premise remains equally hard, or reducing the central obstacle to a special case without explaining how the remaining proof work shrinks, does not count as material progress.
- Even after material progress (`ADVANCED`), selectors weigh further refinement against a direct attack on the central obstacle; a previously refuted approach counts as a new alternative only when it explains how the revised mechanism avoids the earlier counterexample.

<a id="empty-frontier-during-route-selection"></a>

## Empty Frontier During Route Selection

Section 4.2 (RP-4.2-40) states that the open frontier may remain empty while route selection is underway—for example, when every active branch has terminated and the next `N0000` selector has not yet returned. Section 10 (RP-10-15) and `verify_tree.py` encode this exact exception: after initialization and before closure, an empty frontier is accepted if and only if:

1. `RESEARCH_REGISTRY.md`'s `## Pending queue` lists `route_selection/SXXXX/REPORT.md`;
2. the reserved directory `route_selection/SXXXX/` exists;
3. if `REPORT.md` has already been written, its recommendation targets `N0000`.

An empty frontier without a matching pending root selection is still rejected. The engine enforces these invariants atomically by queuing the next `N0000` selector inside any transition that empties the frontier, even when paused.

## Validator

`exploration_tree/verify_tree.py` validates workspace state against the current protocol specification:

**Node cards (Section 6):**
- All 20 YAML front-matter fields and the `# Claim` heading must be present.
- `owner` and `check_owner` must use `/root/child_name` identities (`N0000` may use `root`).
- `N0000` is always `COMPLETED` with `decision: EXPAND` (Sections 5 and 9).
- Every `cross_dependencies` item must carry exactly `node_id`, `result`, and `evidence_path`.

**Check reports (Section 7):**
- Every check report must reside under `artifacts/NXXXX/check/` and begin with YAML front matter containing `node_id`, `checker`, `constructor`, and `recommendation`. All listed check reports are validated, not only those on `CREDIBLE` nodes.
- For `CREDIBLE` nodes, the latest check report must recommend `CREDIBLE`, with `checker == check_owner` and `constructor == owner` (and the two distinct).

**Route-selector reports:**
- `REPORT.md` must begin with its fenced `json` contract block.
- Reports authorizing a child or replacement node must specify exactly one route, and each route authorizes at most one node.

**Link scanning.** Markdown link scanning skips fenced, indented, and inline code as well as LaTeX math (`$...$`, `$$...$$`, `\(...\)`, `\[...\]`) uniformly across all problems.

**Validation scope and problem independence:**
- The validator takes only the research direction labels, closure claim key, and `MAX_OPEN_NODES` from the pack and campaign configuration.
- Alongside node cards and selector reports, the validator verifies Section 7 check-report front matter and checks campaign status, closure consistency, and pending-root-selection entries in `RESEARCH_REGISTRY.md`.

## Prompt-Tier Rules

The 214 prompt-tier rules capture judgments intentionally assigned to agents, including:

- whether a closure link is mathematically sound;
- whether candidate routes are materially distinct;
- whether scouting prior to `EXHAUSTED` is sufficiently thorough;
- whether an independent check genuinely adopts a refutation-first stance.

The engine verifies that required sections and structured fields are present without replacing agent judgment. Run `ramulus rules --id RP-4.3-62` to inspect any rule's exact quote and enforcement mechanisms.
