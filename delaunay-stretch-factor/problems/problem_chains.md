# The problem of the proof through chains of disks

> This file contains the statement of the problem that Ramulus received in the
> later campaign of the proof through chains of disks. A campaign is launched
> with one file, in which the statement of the problem stands before the list of
> the sources and the rules of the protocol. The statement is given here in
> full, with two changes. We write "the earlier notes" where it names the notes
> of the earlier campaign, and we omit the names of the files and folders that
> hold the accepted sources. In the statement, "the MCD paper" is the paper of
> Guanlin Mo, Kangke Cheng and Hu Ding, *The Stretch Factor of Planar Delaunay
> Triangulations Is Nearly Determined*, https://arxiv.org/abs/2609.07979.

---

### Exact worst-case stretch factor of planar Delaunay triangulations

What is the exact value of the worst-case stretch factor $C_D$ of
Delaunay triangulations of finite planar point sets?

Seek smaller upper bounds that hold for every Delaunay triangulation.
Seek larger lower bounds realized by finite Delaunay triangulations.
Keep both objectives active until the exact value of $C_D$ is
determined.

We suspect that the latest lower bound constant for disk chains from
the earlier notes (called $U$ there, denoted $U_\ast$ below) may
correspond to both the achievable lower bound and the sharp upper
bound for planar Delaunay triangulations, though this remains open.

For the upper bound, we suggest keeping the potential method of the
MCD paper and replacing its numerically fitted function by an exact
potential at a sharp level. If the ratios of the chains in the earlier
notes approach the true worst case, almost nothing can be left over at
any of their steps, and the potential should have almost no freedom on
the gate states they visit. Elsewhere it only has to satisfy the
inequalities.

For the lower bound, we suggest turning the chains of the earlier
notes into genuine Delaunay triangulations by placing points on their
arcs, as Xia and Zhang do for their chains, and proving once for the
whole family that the disks stay empty and that no path outside the
chain is shorter.

These are suggestions about where to look. Every claimed result still
needs a complete proof and an independent check.

Strict improvements to either bound are welcome and valuable. Avoid
making repeated small numerical improvements within the same framework
the main focus of the research.

### Accepted starting point

The accepted baseline consists of four documents.

- **The MCD paper** (Mo, Cheng and Ding)
  proves $C_D\le 1.59485994$. It reduces the problem to disk chains
  (Definition 2.1, Theorem 2.4). It proves that a feasible potential
  of level $U\ge\pi/2$ (Definition 3.7) implies the chain inequality
  at level $U$ (Theorem 3.9), and that this criterion is exact for
  disk chains (Proposition 3.8).
- **The earlier notes** define a class of finite chains
  and a constant $U_\ast$, which they call $U$. They construct chains
  $Q_n$ of this class whose ratios $P_n/L_n$ are smaller than
  $U_\ast$ and tend to $U_\ast$.
- **Xia and Zhang 2011**
  gives a finite point set whose Delaunay triangulation has stretch
  factor at least $1.5932$ (Theorem 3).
- **Bose et al. 2011**
  gives finite point sets whose Delaunay triangulations have stretch
  factor at least $1.5810$ in convex position (Theorem 2) and $1.5846$
  in general (Theorem 3), and a theorem on random point sets
  (Theorem 4).

Use these results and their proofs directly within their stated
hypotheses. Justify any extension beyond those hypotheses.

By Theorems 2.4 and 3.9 of the MCD paper, any feasible potential of
level $U\ge\pi/2$ gives $C_D\le U$. The baseline contains no upper
bound below $1.59485994$ and no lower bound for $C_D$ beyond that of
Xia and Zhang, because the chains of the earlier notes are not
triangulations. A further note compares the chains
of the earlier notes with the disk chains of Definition 2.1 of the
MCD paper.

### Objects and conventions

Let $S$ be a finite set of points in the plane, not all on one line.
A triangulation $\mathcal D$ of $S$ is Delaunay if the open circumdisk
of each of its triangles contains no point of $S$. This is the
definition of the MCD paper (Section 1 and Appendix A). Four or more
points of $S$ may lie on one circle, and then $S$ has several
Delaunay triangulations.

For $u,v\in S$, let $d_{\mathcal D}(u,v)$ be the length of a shortest
path from $u$ to $v$ along the edges of $\mathcal D$. The stretch
factor of $\mathcal D$ is the maximum of
$d_{\mathcal D}(u,v)/\lVert u-v\rVert$ over all pairs $u\ne v$ in $S$,
and

$$
C_D=\sup_{S,\ \mathcal D}\ \max_{u\ne v}
\frac{d_{\mathcal D}(u,v)}{\lVert u-v\rVert},
$$

where the supremum is over all such $S$ and all Delaunay
triangulations $\mathcal D$ of $S$.

An upper bound must hold for every Delaunay triangulation of every
$S$, including point sets with cocircular points. A lower bound must
come from an explicit finite point set, with a proof that the stated
triangulation is a Delaunay triangulation of it and a proof of the
stated stretch factor.

Computer-assisted steps are acceptable when they use exact rational
arithmetic or interval arithmetic with outward rounding, as in the
MCD paper, and can be re-run from stored inputs.

Disk chains, their ladder graphs and the chain inequality are those
of Definitions 2.1 and 2.2 of the MCD paper. A bound for chains is a
bound for $C_D$ only through a proved transfer. Theorem 2.4 of the
MCD paper transfers upper bounds from disk chains to triangulations.
No accepted result transfers lower bounds.

### Bounds to track

- **Upper bound.** Start at $U_D=1.59485994$, proved in the MCD
  paper, and seek smaller constants $U_D$ such that
  $d_{\mathcal D}(u,v)\le U_D\lVert u-v\rVert$ for every Delaunay
  triangulation.
- **Lower bound.** Start at $L_D=1.5932$, from Xia and Zhang 2011,
  and seek larger constants $L_D$ that the stretch factor of some
  finite Delaunay triangulation reaches. A lower bound for chains
  alone, such as the one in the earlier notes, does not raise $L_D$.

The tracked values are rational numbers. Record an irrational bound
by a rational number on its safe side.

### Completion criteria

The following result resolves the question after independent
verification.

**Exact value.** Give a real number $C$, specified by explicit
equations together with a certified rational enclosure, and prove
both statements below. Then $C_D=C$.

- For every finite point set $S$, every Delaunay triangulation
  $\mathcal D$ of $S$ and all $u,v\in S$,
  $d_{\mathcal D}(u,v)\le C\lVert u-v\rVert$.
- For every $\varepsilon>0$ there is a finite point set with a
  Delaunay triangulation of stretch factor greater than
  $C-\varepsilon$.

A point set that attains $C$ is not required.
