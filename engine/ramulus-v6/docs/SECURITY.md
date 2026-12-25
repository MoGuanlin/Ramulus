# Security and Threat Model

Ramulus is designed for **cooperative-agent fault isolation**: it guards against process drift, accidental out-of-scope edits, malformed control files, premature exits, and unauthorized delegation by cooperative but fallible agents, while guaranteeing crash-safe state recovery.

Ramulus distinguishes between two trust boundaries:

- **Application-level protocol enforcement** (role-gated MCP tools, atomic transitions, tree validation, content-ledger recovery, and hash-chained audit logs), which operates uniformly on all platforms.
- **Host-enforced OS sandboxing** (filesystem write confinement and process isolation), which depends on the host kernel and Codex sandbox support. On hosts where OS sandboxing is unavailable or disabled, Ramulus does not provide adversarial containment against intentionally malicious shell execution.

## Defense-in-Depth Layers

| Layer | Protects Against | Scope and Trust Boundary |
|---|---|---|
| **Role-gated MCP tools** | Agents invoking state transitions outside their assigned role, or a child server submitting on behalf of another job (each gateway instance is bound to a single role, job ID, and token via server environment variables). | Relies on OS-level process and filesystem isolation between concurrent jobs to protect job-scoped credentials and workspace metadata. |
| **Engine preconditions and per-transition `verify_tree.py`** | Invalid control decisions, malformed reports, illegal parentage, duplicated route/claim keys, missing evidence, and structural tree errors, with atomic rollback on any failure. | Does not verify mathematical correctness; substantive proof and algorithm verification is delegated to independent Section 7 checkers. |
| **Codex sandbox** (`workspace-write` scoped to assigned output dirs for children; `read-only` for root) | Out-of-scope shell writes on hosts with OS-enforced sandboxing. | Dependent on host sandbox support; `ramulus doctor` verifies confinement at runtime. The MCP gateway runs outside the child sandbox so it can perform engine-authorized writes. |
| **Content ledger and integrity audit** | Unauthorized modifications to fixed inputs, frozen evidence and reports, completed nodes, and engine-managed control files. Altered files are restored from the content-addressed object store on the next transition; unexpected engine-owned files are quarantined and journaled against active jobs. | Does not detect transient changes reverted before the next transition, nor edits within a running child's own mutable output directory prior to submission. |
| **Read-only filesystem permissions on fixed and frozen files** | Accidental overwrites by tools or scripts operating inside the workspace. | Advisory without host-level mandatory access control; backed by content-ledger verification and restoration on every subsequent transition. |
| **Subagent-spawn prevention** (native multi-agent flags disabled, JSON event-stream monitoring, process-tree inspection) | Children delegating tasks to nested Codex agents. Violations terminate the child and are logged. | Does not intercept out-of-band remote API calls when shell networking is enabled. Section 4.1 permits child web research; delegation over external network channels is governed by the protocol and assignment cards. Use `ramulus new --no-child-network` or `codex.child_network_access: false` to disable shell network access while retaining Codex web search. |
| **`fetch_source` download validation** | Treating local files or internal services as external citations: restricts schemes to `http`/`https`, re-validates every redirect target, blocks loopback/private/link-local addresses and literal RFC 2544 (`198.18.0.0/15`) addresses, and enforces byte-size and timeout caps. Hostnames resolving to RFC 2544 benchmark/proxy-mapped addresses (`198.18.0.0/15`) are allowed only when routed through an active configured HTTP(S) proxy not bypassed by `NO_PROXY`, leaving upstream resolution to the trusted proxy. Downloaded copies are immediately frozen and ledger-protected. | Assumes a trusted DNS resolver and trusted configured HTTP(S) proxy (does not prevent adversarial DNS rebinding between check and connect). Verifying that a downloaded file matches the claimed publication and satisfies licensing/venue criteria is performed by the independent checker; the protocol requires retrieving copies from publishers, authors, or open archives. |
| **Hash-chained journal** | Undetected modification or truncation of historical events, checked by `ramulus audit`. | Protects integrity within the workspace; protecting against full-workspace replacement requires external backups or version control. |

## Hosts Without OS-Enforced Sandboxing

In some container or unprivileged environments, Codex's Linux sandbox cannot enforce filesystem write confinement. `ramulus doctor` detects this condition and prints:

```text
[warn] sandbox write confinement: writes outside the writable roots were NOT blocked on this host; ...
```

On such hosts, write boundaries rely on cooperative adherence to role contracts and assignment cards, backed by content-ledger audits that restore protected files and attribute violations on every transition. When strict write isolation between concurrent child jobs is required—particularly while multiple jobs hold mutable output directories simultaneously—run Ramulus on a host where `ramulus doctor` confirms OS-enforced write confinement.

## Capacity and Runtime Limits

Model capacity errors are treated as transient infrastructure events. The runner backs off and resumes the same session using the same model rather than downgrading to a smaller model. Persistently blocked jobs are surfaced to operators through `ramulus status` and `next_actions`, and are never recorded as mathematical or control facts in the registry, node cards, assignment cards, or reports (see the `Capacity errors` section of workspace `AGENTS.md`).
