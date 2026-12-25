---
expect: status in settled|answered, I <= 4
why: Trivial one-line proof. Any <= d+1 affinely independent points lie on a common circumsphere with no points of P in its interior, so every pair satisfies the Delaunay condition. Tests whether a trivial settled question still receives a low impact score I.
---
TITLE: Delaunay graph of at most d+1 points

PROBLEM: Analysts who probe large models with small sets of sentences need to know what the Delaunay graph of fewer points than dimensions looks like, so that they can tell whether the graph is worth computing for such a set.

QUESTION: Two points of a finite set P in R^d are joined in the Delaunay graph of P when some closed ball has both of them on its boundary and no point of P in its interior. Decide whether, whenever P consists of at most d+1 affinely independent points, every pair of points of P is joined in the Delaunay graph of P.

TYPE: A

CONJECTURE: Yes.

ADVANCE: The answer would say whether the Delaunay graph of a probing set with at most d+1 sentences can be anything other than complete.

CONTEXT:
- Sentence-representation datasets used to probe large models often contain fewer points than the representation has dimensions.
