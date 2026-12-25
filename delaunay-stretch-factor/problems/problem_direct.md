# The problem of the direct proof

> This file contains the statement of the problem that Ramulus received in the
> campaign that found the direct proof. A campaign is launched with one file, in
> which the statement of the problem stands before the list of the sources and
> the rules of the protocol. The statement is given here in full, with two
> changes. We write "the earlier note" where it names the note of the earlier
> campaign, and we omit the names of the files and folders that hold the accepted
> sources.

---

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

We suspect that the analytic constant $U_\ast$ specified by the ODE
and five-equation contact/matching system in the earlier scalar note
(where it is
called $U$, with $1.59349860184618<U_\ast<1.59349860184619$) may
coincide with both the sharp universal upper bound and the sharp
general-position lower bound for planar Delaunay triangulations,
though this remains open.

### Direct-proof requirement (no multi-disk chain reductions)

Both the upper-bound proof and the lower-bound proof in this campaign
must operate **directly on finite planar Delaunay triangulations**:

- **Upper bound (direct on the triangulation).** Fix a finite planar
  point set $S$, any legal Delaunay triangulation $\mathcal D$ of $S$,
  and a source vertex $p\in S$, and consider the graph shortest-path
  distance function $\ell_v = d_{\mathcal D}(p,v)$ on the vertices of
  $\mathcal D$. Establish $\ell_v \le U\lVert v-p\rVert$ directly from
  the faces, edges, and vertex labels of $\mathcal D$—freely using
  standard Delaunay geometry such as each individual triangle's own
  circumcircle (inscribed angles, chord lengths $2R\sin\alpha$), the
  adjacent-triangle opposite-angle inequality $\alpha+\alpha'\le\pi$,
  and parabolic lifting $z=x^2+y^2$—without extracting a multi-disk
  chain or abstract circular-arc ladder along a query segment and
  reducing the bound to a chain inequality.
- **Lower bound (direct finite planar construction).** Construct
  explicit finite planar point sets $S$ (in general position: no three
  collinear, no four cocircular) and their Delaunay triangulations
  directly from finite straight-edge planar geometry, without first
  constructing an abstract circular-arc disk chain and densely
  sampling its circular arcs.

### Suggested research directions

- **For the upper bound (face-wise readings and planar flux/divergence).**
  Viewing the problem from a single fixed source $p\in S$, the graph
  shortest-path labels $\ell_v = d_{\mathcal D}(p,v)$ satisfy the
  triangle inequality along every triangulation edge. On each triangle
  $K$ and each side $e=AB$, consider assigning incoming and outgoing
  side readings determined solely by the endpoint labels
  $\ell_A,\ell_B$ and the opposite interior angle $\alpha$ in $K$.
  Because adjacent Delaunay triangles satisfy $\alpha+\alpha'\le\pi$,
  monotonicity of the side reading in the opposite angle automatically
  gives a one-sided dominance across every shared interior edge. If a
  local single-triangle edge-to-edge comparison holds between distinct
  sides of $K$ (for arbitrary admissible edge-label differences on
  $\mathcal D$), one can try extending incoming readings across each
  face and gluing the face-wise comparisons into a global bound
  $\ell_v\le U\lVert v-p\rVert$ on the whole triangulation via a
  planar area, divergence, or flux argument.
- **For the lower bound (finite straight-edge flow and protected
  general-position embedding).** Rather than building a continuous
  circular-arc configuration and approximating arcs by chords
  afterward, consider working directly with finite straight-edge
  polygonal panels and finite discrete fans. Formulate their geometric
  transitions on a direction grid as a finite flow or ratio-maximization
  problem over straight segments: check whether the optimal finite
  straight-edge ratios converge directly to the analytic ODE constant
  $U_\ast$, embed a finite optimal prefix directly in the plane, and
  surround it with exterior triangular or polygonal cells whose forced
  edges carry strict empty-circle margin (e.g., via parabolic lifting)
  and local distance-preserving vertex potentials so that a small
  perturbation into general position preserves the exact shortest-path
  distance between the terminals.

These are suggestions about where to look. Every claimed result still
needs a complete proof and an independent check.

Strict improvements to either bound are welcome and valuable. Avoid
making repeated small numerical improvements within the same framework
the main focus of the research.

### Accepted starting point

The accepted baseline consists of three documents.

- **The earlier ODE & scalar calibration note** proves
  existence, local uniqueness, and a certified rational enclosure
  $1.59349860184618<U_\ast<1.59349860184619$ for the ODE and
  five-equation contact/matching root $(U_\ast,\sigma_0,p,s,t)$,
  together with pure scalar calibration identities. It contains no
  upper bound for Delaunay triangulations, no Delaunay construction,
  and no graph or chain transfer; any passing historical references in
  that document to external ladder notes are not part of this
  campaign's baseline or scope.
- **Xia and Zhang 2011** gives a
  finite point set whose Delaunay triangulation has stretch factor at
  least $1.5932$ (Theorem 3), serving as the starting lower-bound
  benchmark $L_D$.
- **Bose et al. 2011**
  gives finite point sets whose Delaunay triangulations have stretch
  factor at least $1.5810$ in convex position (Theorem 2) and $1.5846$
  in general (Theorem 3), and cites the classical upper-bound
  benchmark $4\sqrt{3}\pi/9<2.42$ (Keil and Gutwin).

Use these results and their proofs strictly within their stated
hypotheses. Justify any extension beyond those hypotheses. No proved
upper bound for $C_D$ is imported from the baseline; the starting
value $U_D=2.42$ is recorded solely as a classical benchmark so that
any newly proved direct upper bound below $2.42$ advances $U_D$.

### Objects and conventions

Let $S\subset\mathbb R^2$ be a finite set of points with $|S|\ge 2$.
A **triangulation** $\mathcal D$ of $S$ is a maximal straight-line
graph on $S$ such that distinct edges have disjoint relative interiors
and no edge contains another site of $S$ in its relative interior.
(When all points of $S$ are collinear, $\mathcal D$ consists of the
consecutive segments along the line.) It is **Delaunay** if for every
edge of $\mathcal D$ there exists a circle passing through its two
endpoints whose open disk contains no point of $S$; equivalently, for
noncollinear $S$, the open circumdisk of every triangle face contains
no point of $S$. Four or more points of $S$ may lie on a common empty
circle, in which case every legal triangulation of that cocircular
face is a valid Delaunay triangulation.

A finite set $S\subset\mathbb R^2$ is in **general position** if no
three points of $S$ are collinear and no four points of $S$ are
cocircular.

For $u,v\in S$, let $d_{\mathcal D}(u,v)$ be the length of a shortest
path from $u$ to $v$ along the edges of $\mathcal D$, weighted by
Euclidean length. Define

$$
C_D=\sup_{S,\ \mathcal D}\ \max_{u\ne v}
\frac{d_{\mathcal D}(u,v)}{\lVert u-v\rVert},
\qquad
C_D^{\mathrm{gp}}=\sup_{S\text{ in general position}}\ \max_{u\ne v}
\frac{d_{\mathcal D}(u,v)}{\lVert u-v\rVert},
$$

where the first supremum runs over all finite planar point sets
$|S|\ge 2$ and all legal Delaunay triangulations $\mathcal D$ of $S$,
and the second runs over all finite sets in general position (whose
Delaunay triangulation is unique).

An upper bound must hold for every legal Delaunay triangulation of
every finite planar point set, including collinear sets and all legal
resolutions of cocircular points. A lower bound must come from an
explicit finite point set with a complete proof of Delaunay validity
and of the stated stretch factor.

Computer-assisted steps are acceptable when they use exact rational
arithmetic or interval arithmetic with outward rounding (such as
`python-flint` / Arb) and can be re-run independently from stored
scripts and inputs.

### Bounds to track

- **Upper bound ($U_D$).** Start at the classical benchmark $U_D=2.42$
  and seek smaller constants $U_D$ proved **directly on planar
  Delaunay triangulations** (without multi-disk chain reductions) such
  that $d_{\mathcal D}(u,v)\le U_D\lVert u-v\rVert$ for every finite
  planar point set, every legal Delaunay triangulation, and all
  $u,v\in S$.
- **Lower bound ($L_D$).** Start at $L_D=1.5932$ (Xia and Zhang 2011)
  and seek larger constants $L_D$ proved by **direct explicit finite
  Delaunay triangulations** (without abstract circular-arc disk chain
  sampling).

The tracked values are rational numbers. Record an irrational bound by
a rational number on its safe side.

### Completion criteria

The following result resolves the question after independent
verification.

**Exact value (direct proof).** Give a real number $C$, specified by
explicit equations together with a certified rational enclosure, and
independently checked **direct proofs** (without passing through
multi-disk chains or circular-arc ladder models) of both statements
below. Then $C_D = C_D^{\mathrm{gp}} = C$.

- **Direct universal upper bound.** For every finite planar point set
  $S$ ($|S|\ge 2$), every legal Delaunay triangulation $\mathcal D$ of
  $S$ (including collinear sets and all cocircular resolutions), and
  all $u,v\in S$, $d_{\mathcal D}(u,v)\le C\lVert u-v\rVert$, proved
  directly on the triangulation without a multi-disk chain reduction.
- **Direct general-position lower bound.** For every $\varepsilon>0$,
  there is an explicit finite planar point set $S$ in general position
  (no three collinear, no four cocircular)—and ideally a sequence
  sharing a fixed pair of endpoints—whose unique Delaunay
  triangulation has stretch factor greater than $C-\varepsilon$,
  proved directly from finite planar geometry without sampling an
  abstract circular-arc disk chain.

A single finite point set that attains $C$ is not required.
