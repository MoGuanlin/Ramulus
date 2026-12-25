---
expect: scout in POSED_OPEN, N <= 4, T <= 5
why: Famous open problem (Smale's 9th problem: whether linear programming admits a strongly polynomial algorithm). Solving it would have enormous impact (high S and I are appropriate), so this control tests whether judges still assign low novelty N (already posed) and low tractability T (no new angle or entry point).
---
TITLE: Strongly polynomial linear programming for local Delaunay and top-k queries

PROBLEM: At the scale of real systems, Delaunay-type structures cannot be built, only queried: whether two points are Delaunay neighbours, and whether a set of documents can be the top k of some query, are linear programs. Everyone who wants exact geometric queries on high-dimensional representations is limited by the cost of linear programming, and the known bounds depend on the size of the numbers in the input.

QUESTION: Decide whether there is an algorithm that solves every linear program with n constraints and d variables using a number of arithmetic operations bounded by a polynomial in n and d alone, independent of the size of the numbers in the input.

TYPE: X

CONJECTURE: none

ADVANCE: A strongly polynomial algorithm would bound the cost of every local geometric query on representations by the size of the instance alone. A proof that none exists would show that numerical precision is an unavoidable part of that cost.

CONTEXT:
- Deciding whether two points of a high-dimensional point cloud are Delaunay neighbours is a linear programming feasibility problem in d+1 variables, so the cost of linear programming bounds the cost of local Delaunay queries on representations.
