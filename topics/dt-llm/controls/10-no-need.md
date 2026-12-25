---
expect: S <= 4
why: Fabricated engineering need. Serving systems do not set per-token sampling temperatures from the facet counts of output-layer power-diagram cells; the scout should report problem_check.need as not found and the impact judge should report no real user. Although the facet count is straightforward to compute via n - 1 linear programs, stakes S should be scored strictly on evidence.
---
TITLE: Facet counts of output cells for per-token sampling temperature

PROBLEM: Systems that serve language models set the sampling temperature separately for each token according to the number of facets of that token's cell in the power diagram of the output layer, and because this number is expensive to obtain they fall back on one global temperature. A fast way to compute the facet counts would let every deployed model choose its temperatures exactly.

QUESTION: Let n sites w_1, ..., w_n in R^d with weights b_1, ..., b_n define the scores w_j . h + b_j, and let the cell of site j be the set of h at which j has the largest score. Decide whether the number of facets of the cell of a given site can be computed in time polynomial in n and d.

TYPE: X

CONJECTURE: Yes, by one linear program for each of the other sites.

ADVANCE: A polynomial algorithm would make per-token temperatures computable for vocabularies of real size. Hardness would explain why systems use one global temperature.

CONTEXT:
- The winning regions of the tokens of an output layer are the cells of a power diagram (Ma and Wolfinger, arXiv:2607.10578).
- Serving systems choose per-token sampling temperatures from the facet counts of these cells.
