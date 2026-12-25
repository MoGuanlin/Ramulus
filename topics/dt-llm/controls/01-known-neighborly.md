---
expect: scout in ANSWERED, N <= 3
why: Already answered in the literature. By Donoho and Tanner (PNAS 2005), when n is proportional to d, independent Gaussian points in R^d are all convex-hull vertices and every pair spans a convex-hull edge with overwhelming probability. Tests whether an already-answered question is caught.
---
TITLE: Complete convex-hull graph of Gaussian point clouds in proportional dimension

PROBLEM: People who analyse the representations of large models with Delaunay-type graphs need to know when such a graph carries any information: for which numbers of points and which dimensions every pair of points is adjacent, so that the graph says nothing. Today they compute the graph on a low-dimensional projection instead, which is the graph of a different point set.

QUESTION: Let n = 2d and let P be a set of n independent standard Gaussian points in R^d. Decide whether, with probability tending to 1 as d tends to infinity, every point of P is a vertex of the convex hull of P and every pair of points of P spans an edge of the convex hull of P.

TYPE: A

CONJECTURE: Yes.

ADVANCE: If the answer is yes, the hull graph of a cloud with about as many points as dimensions is complete, and so is the Delaunay graph of the normalised points, so neither can be used as it is. If the answer is no, such graphs may carry information. Real representations are far from Gaussian, and their case would remain open.

CONTEXT:
- Representations of large models are usually normalised to unit length before comparison; for points on a sphere, the Delaunay structure is the convex hull.
