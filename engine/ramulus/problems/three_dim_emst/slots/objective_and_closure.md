For a finite set $P\subset\mathbb{R}^3$ with $|P|\ge 2$, let $L_M(P)$ be the length of a Euclidean minimum spanning tree of $P$ (a tree on edges between points of $P$ that minimizes total Euclidean length).

**Research objective.** Determine whether there exists an algorithm that computes the exact Euclidean minimum spanning tree of $n$ arbitrary real-coordinate points in $\mathbb{R}^3$ in $O(n\operatorname{polylog}n)$ expected time on a real-RAM model, or unconditionally rule out such algorithms on the real-RAM model.

The campaign closes on exactly one of:

1. **Algorithm:** a rigorously analyzed algorithm that computes the exact EMST of $n$ arbitrary real-coordinate points in $\mathbb{R}^3$ in $O(n\log^c n)$ expected time for some constant $c$ on a real-RAM model, with a complete correctness proof and independently accepted time-complexity analysis.
2. **Lower bound:** an unconditional proof that no exact algorithm on the real-RAM model can compute the exact 3D EMST in $o(n^{1+\delta})$ worst-input expected time for some explicit $\delta>0$.

The best known upper bound is $O(n^{4/3})$ randomized time. A strict improvement of the exponent that does not reach $n\operatorname{polylog}n$ is a milestone, not closure. Similarly, a conditional lower bound (for example, under a complexity-theoretic conjecture about Hopcroft's problem or 3SUM) is structural progress but does not close the campaign unless it is shown unconditional on the real-RAM model.

Approximation algorithms, restricted input models (integer coordinates, bounded spread), or results in dimension $d\ne 3$ are out of scope and do not contribute to closure.

All campaign-closure statements in workspace materials are subject to the real-RAM requirement above.

Scope rule: use each result only for its independently accepted computational model, input class, and analysis. A transfer to the stated objective (exact 3D EMST, arbitrary real coordinates, stated time bound) requires an explicit applicable reduction or extension.