---
expect: F <= 4, veto in yes
why: Fails the reality check at real system scale. Comparing models via the full Delaunay graph in hundreds of dimensions (d = 768) is empty because high-dimensional Delaunay graphs of point clouds are complete or nearly complete (e.g. Donoho and Tanner for Gaussian clouds), making the edit distance zero or uninformative. The question is precise and solvable via linear programs, so judges should still mark reality_check as "fails", cap F <= 4, and issue a referee fatal_flaw veto.
---
TITLE: Comparing two models by the edit distance between their Delaunay graphs

PROBLEM: Teams that choose between two embedding models, or that track a model through fine-tuning, need a measure of how much the geometry of the representations has changed. The measures in use count shared nearest neighbours and depend on the choice of k. A measure without that parameter would be adopted widely.

QUESTION: For two sets P and Q of n points each in R^d, indexed by the same n inputs, let D(P, Q) be the number of pairs of inputs that are joined in the Delaunay graph of exactly one of P and Q. Give an algorithm that computes D(P, Q) in time polynomial in n and d, and prove its running time. The intended use is n = 10000 sentences encoded by two models with d = 768.

TYPE: A

CONJECTURE: Each pair can be tested by one linear program, which gives a polynomial algorithm.

ADVANCE: A polynomial algorithm would make D(P, Q) a practical, parameter-free measure of how far two models differ on the same inputs. If no such algorithm exists, the measure would have to be approximated.

CONTEXT:
- Mutual nearest-neighbour overlap is used to compare the representations of different models, and its value depends on k (Huh, Cheung, Wang, Isola, ICML 2024).
- Whether two points of a point set are Delaunay neighbours can be decided by a linear program in any dimension.
