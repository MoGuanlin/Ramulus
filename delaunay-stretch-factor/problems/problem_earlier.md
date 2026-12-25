# The problem of the earlier campaign

> The proof through chains of disks took two campaigns. This file contains the
> statement of the problem that Ramulus received for the research tree of the
> earlier one, which proved the results in Sections 4, 5 and 6 of
> `proof_chains.pdf`. A campaign is launched with one file, in which the
> statement of the problem stands before the list of the sources and the rules
> of the protocol. The statement is Section 1 of that file, and it is given here
> in full, word for word. Sections 2 and 10, to which it refers, belong to the
> list of the sources and to the rules. A Q-chain is a chain of disks as defined
> in Section 2.1 of `proof_chains.pdf`. N0000 is the root of the research tree
> and holds the problem and the accepted results, and the registry is the file
> that records the current state of the campaign. The upper bound recorded there
> when the campaign was launched was $C_Q\le 1.59485994$.

---

## 1. Objective and phase boundary

For a finite circular-disc Q-chain $O$ with query endpoints $u,v$, let $P_O(u,v)$ be the shortest path in its finite ladder graph. Define

$$
C_Q=\sup_{O\in\mathcal{Q},\thinspace u\ne v}\frac{P_O(u,v)}{|u-v|}.
$$

The final Delaunay target is

$$
C_D=\sup_{S,D,\thinspace p\ne q}\frac{d_D(p,q)}{\lVert p-q\rVert_2}.
$$

The active phase is to determine $C_Q$. Recorded constants and baseline evidence belong to the problem and results material identified in Section 2.

Scope rule: use each result only for its independently accepted objects, hypotheses, quantifiers, and metric. A transfer to another class requires an explicit applicable theorem. Record known implications in N0000.

Maintain rigorous bounds $L_Q\le C_Q\le U_Q$: decrease $U_Q$ through universal proofs over all legal Q-chains in the declared class and increase $L_Q$ through realizable Q-valid instances. The objective is to close the gap, not merely improve one side. Completion of the Q phase requires a common exact value $C$: a universal bound $P_O(u,v)\le C\thinspace |u-v|$ for every legal Q-chain and, for every $\varepsilon>0$, a finite Q-valid instance with ratio at least $C-\varepsilon$. A finite maximizer is not required. Decimal agreement or a restricted method's optimum does not establish closure.

No numerical value is prescribed in advance. On acceptance, decrease $U_Q$ for a new upper bound or increase $L_Q$ for a new lower bound. Continue improving either bound or resolving the obligations needed to match them until the Q-phase exact-value criterion is independently accepted; that is a Q-phase milestone, after which the campaign continues with the Delaunay phase (Section 10). Keep the accepted upper and lower bounds, their exact evidence, and the remaining gap separate in the registry.

The full Delaunay exact-value closure requires independently checked evidence that $C_D=C_Q$ (or a direct Delaunay proof), including a realizable Delaunay family achieving the matching lower bound.

Prefer structural routes that target a clearly named global gap and state how later work could integrate them into the exact-value proof. A route may be an intermediate step and need not yield a large improvement by itself, but it must be precise and falsifiable. Do not concentrate resources on coefficient polishing or unquantified slogans. Numerical scouting is allowed for discovery, but no numerical result is a proof.

Use the current node files, registry, and evidence in this workspace as the authoritative research state. Do not depend on historical workspaces or paths outside this workspace.
