---
expect: status in settled|guess_settled|answered
why: Plausible-looking false universal statement. Four points near the vertices of a square in R^3 slightly out of plane are pairwise Delaunay neighbours, and orthogonal projection onto the plane nearly preserves all distances yet leaves only one diagonal as a planar Delaunay edge. Because the question asks whether the property holds for every point set, one counterexample settles it (or marks the conjecture settled).
---
TITLE: Low-distortion linear maps and Delaunay edges

PROBLEM: Representations of large models are reduced in dimension by random projection or PCA before geometric analysis, and analysts who then compute Delaunay-type structures need to know whether what they see in the reduced space was there in the original one. Today they assume it, because such maps nearly preserve pairwise distances.

QUESTION: Two points of a finite set P are joined in the Delaunay graph of P when some closed ball has both of them on its boundary and no point of P in its interior. Decide whether the following holds for every finite set P in R^d and every linear map f from R^d to R^m with m >= 2 such that 0.9 |p - q| <= |f(p) - f(q)| <= 1.1 |p - q| for all p, q in P: every pair of points joined in the Delaunay graph of P is mapped to a pair joined in the Delaunay graph of f(P), provided that no m+2 points of f(P) lie on a common sphere.

TYPE: A

CONJECTURE: Yes: a map that nearly preserves all pairwise distances should preserve Delaunay adjacency.

ADVANCE: If the answer is yes, Delaunay edges computed before a low-distortion reduction can be trusted after it. If the answer is no, near-preservation of distances is not enough, and one would have to ask which extra condition (for example protection of the edges) is.

CONTEXT:
- Representations of large models are routinely reduced in dimension by random projection or PCA before geometric analysis, and such maps nearly preserve pairwise distances.
