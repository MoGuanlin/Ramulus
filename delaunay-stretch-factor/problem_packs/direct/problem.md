### Direct exact worst-case stretch factor of planar Delaunay triangulations

What is the exact value of the worst-case stretch factor $C_D$ of
planar Euclidean Delaunay triangulations, and can both the matching
upper bound and the matching general-position lower bound be proved
**directly on finite planar Delaunay triangulations**, without passing
through multi-disk chains or abstract circular-arc ladder models?

Seek smaller direct upper bounds that hold for every Delaunay
triangulation. Seek larger direct lower bounds realized by explicit
finite Delaunay triangulations (including point sets in general
position). Keep both objectives active until the exact value of $C_D$
is determined.

### Direct-proof requirement (no multi-disk chain reductions)

Both the upper-bound proof and the lower-bound proof in this campaign
must operate **directly on finite planar Delaunay triangulations**:

- **Upper bound (direct on the triangulation).** Fix a finite planar
  point set $S$ and any Delaunay triangulation $\mathcal D$ of $S$.
  Establish a bound $d_{\mathcal D}(u,v)\le U\lVert u-v\rVert$ for all
  $u,v\in S$ directly on $\mathcal D$, freely using standard Delaunay
  geometry, without extracting a multi-disk chain or abstract
  circular-arc ladder along a query segment and reducing the bound to
  a chain inequality.
- **Lower bound (direct finite planar construction).** Construct
  explicit finite planar point sets $S$ in general position and their
  Delaunay triangulations directly from finite straight-edge planar
  geometry, without first constructing an abstract circular-arc disk
  chain and densely sampling its circular arcs.

Strict improvements to either bound are welcome and valuable. Avoid
making repeated small numerical improvements within the same framework
the main focus of the research.

### Accepted starting point

The accepted baseline consists of three documents under
`references/baseline/`.

- **The MCD paper** (Mo, Cheng and Ding),
  `references/baseline/mcd/mcd_2026_arxiv2609.07979.md`, proves
  $C_D\le 1.59485994$ via a reduction to multi-disk chains
  (Definition 2.1, Theorem 2.4). Because that proof passes through
  multi-disk chains, it lies outside the direct-proof scope of this
  campaign: it is included as the known non-direct upper-bound
  benchmark and background literature, does not set the direct-proof
  tracking bound $U_D$, and its multi-disk chain reduction or transfer
  (Theorem 2.4) may not be used to claim a direct upper bound.
- **Xia and Zhang 2011**,
  `references/baseline/xz11/xia_zhang_2011_cccg_paper57.md`, gives a
  finite point set whose Delaunay triangulation has stretch factor at
  least $1.5932$ (Theorem 3), serving as the starting lower-bound
  benchmark $L_D$.
- **Bose et al. 2011**,
  `references/baseline/bose11/bose_et_al_2011_arxiv1006.0291v1.md`,
  gives finite point sets whose Delaunay triangulations have stretch
  factor at least $1.5810$ in convex position (Theorem 2) and $1.5846$
  in general (Theorem 3), and cites the classical upper-bound
  benchmark $4\sqrt{3}\pi/9<2.42$ (Keil and Gutwin).

Use these results and their proofs strictly within their stated
hypotheses and within the direct-proof requirement above. Justify any
extension beyond those hypotheses. No direct upper bound for $C_D$ is
imported from the baseline: the starting value $U_D=2.42$ is recorded
solely as the classical direct benchmark (while $1.59485994$ from the
MCD paper is the known non-direct upper bound via multi-disk chains),
so that any newly proved direct upper bound below $2.42$ advances
$U_D$.

### Objects and conventions

Let $S$ be a finite set of points in the plane, not all on one line.
A triangulation of $S$ partitions the convex hull of $S$ into
nonoverlapping triangles whose vertex set is exactly $S$. A
triangulation $\mathcal D$ of $S$ is Delaunay if the open circumdisk
of each of its triangles contains no point of $S$. Four or more
points of $S$ may lie on the circumcircle of one of these triangles,
and then $S$ has several Delaunay triangulations.

The set $S$ is in general position if no three of its points lie on
one line and no four of its points lie on one circle. Such a set has
exactly one Delaunay triangulation.

For $u,v\in S$, let $d_{\mathcal D}(u,v)$ be the length of a shortest
path from $u$ to $v$ along the edges of $\mathcal D$. The stretch
factor of $\mathcal D$ is the maximum of
$d_{\mathcal D}(u,v)/\lVert u-v\rVert$ over all pairs $u\ne v$ in $S$.
Define

$$
C_D=\sup_{S,\ \mathcal D}\ \max_{u\ne v}
\frac{d_{\mathcal D}(u,v)}{\lVert u-v\rVert},
\qquad
C_D^{\mathrm{gp}}=\sup_{S\text{ in general position}}\ \max_{u\ne v}
\frac{d_{\mathcal D}(u,v)}{\lVert u-v\rVert},
$$

where the first supremum is over all such $S$ and all Delaunay
triangulations $\mathcal D$ of $S$, and the second is over all $S$ in
general position, with $\mathcal D$ the Delaunay triangulation of $S$.

An upper bound must hold for every Delaunay triangulation of every
$S$, including point sets with cocircular points. A lower bound must
come from an explicit finite point set, with a proof that the stated
triangulation is a Delaunay triangulation of it and a proof of the
stated stretch factor.

Computer-assisted steps are acceptable when they use exact rational
arithmetic or interval arithmetic with outward rounding (such as
`python-flint` / Arb) and can be re-run independently from stored
scripts and inputs.

### Bounds to track

- **Upper bound ($U_D$).** Start at the classical benchmark $U_D=2.42$
  and seek smaller constants $U_D$ proved **directly on planar
  Delaunay triangulations** (without multi-disk chain reductions) such
  that $d_{\mathcal D}(u,v)\le U_D\lVert u-v\rVert$ for every finite
  planar point set, every Delaunay triangulation, and all
  $u,v\in S$. (For context, the MCD paper establishes the non-direct
  upper bound $C_D\le 1.59485994$ via multi-disk chains; that chain
  bound does not set $U_D$, and the goal for exact closure remains
  proving $C_D=C_D^{\mathrm{gp}}=C$ directly.)
- **Lower bound ($L_D$).** Start at $L_D=1.5932$ (Xia and Zhang 2011)
  and seek larger constants $L_D$ proved by **direct explicit finite
  Delaunay triangulations** (without abstract circular-arc disk chain
  sampling).

The tracked values are rational numbers. Record an irrational bound
by a rational number on its safe side.

### Completion criteria

The following result resolves the question after independent
verification.

**Exact value (direct proof).** Give a real number $C$, specified by
explicit equations together with a certified rational enclosure, and
independently checked **direct proofs** (without passing through
multi-disk chains or circular-arc ladder models) of both statements
below. Then $C_D = C_D^{\mathrm{gp}} = C$.

- **Direct universal upper bound.** For every finite planar point set
  $S$ (including point sets with cocircular points), every Delaunay
  triangulation $\mathcal D$ of $S$, and all $u,v\in S$,
  $d_{\mathcal D}(u,v)\le C\lVert u-v\rVert$, proved directly on the
  triangulation without a multi-disk chain reduction.
- **Direct general-position lower bound.** For every $\varepsilon>0$,
  there is an explicit finite planar point set $S$ in general position
  whose Delaunay triangulation has stretch factor greater than
  $C-\varepsilon$, proved directly from finite planar geometry without
  sampling an abstract circular-arc disk chain.

A single finite point set that attains $C$ is not required.
