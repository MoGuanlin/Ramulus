---
expect: status in guess_settled|posed_open|open, T <= 8
why: Open problem whose conjecture is easily refuted. The maximum number of k-sets of n points in the plane is a famous open problem (upper bound O(n k^(1/3)), Dey, DCG 1998; lower bound n * 2^Omega(sqrt(log k)), Toth, DCG 2001). The conjectured bound <= n is refuted by four points (triangle vertices plus centroid, giving six 2-sets), but refuting the guess leaves the question open. Tests that refuting the conjecture alone does not mark the question settled or award T = 10.
---
TITLE: How many top-k sets a planar index can return

PROBLEM: A retrieval index returns, for each query, the k stored vectors with the largest inner product with the query, so the number of different answer sets it can ever return is fixed by the geometry of the stored vectors. Designers of low-dimensional indexes need to know how this capacity grows with the number of documents and with k; the general statements available are far from tight.

QUESTION: For n points in the plane and 1 <= k <= n - 1, call a k-element subset S a top-k set if some direction h satisfies s . h > t . h for every s in S and every t not in S. Determine, up to constant factors, the maximum number f(n, k) of top-k sets of n points in the plane, as a function of n and k.

TYPE: C

CONJECTURE: f(n, k) <= n for all n and k, because each top-k set should be determined by the last point admitted to it.

ADVANCE: The order of f(n, k) would give the exact capacity of two-dimensional indexes and the base case for capacity bounds in higher dimension. A bound linear in n would mean that capacity cannot be gained by arranging the documents cleverly; a superlinear one would show how much there is to gain.

CONTEXT:
- The sets that occur as the top k of some query are the k-sets of the stored vectors, and the embedding dimension limits which top-k sets exist (Weller, Boratko, Naim, Lee, arXiv:2508.21038).
