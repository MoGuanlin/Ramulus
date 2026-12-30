module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonEdgeGraph
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.Parameters

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open EuclideanGeometry Real Set

variable {b : ℕ} {V : ℝ}

namespace Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {u v w z p q : P.vertices}

structure LegalPlacement (P : Polygon ι) (X : P.vertices → Point) : Prop where
  nondegenerate : P.Nondegenerate X
  opposite : P.OppositeTips X
  hinge : ∀ ⦃u v w z : P.vertices⦄, {u.val, v.val, w.val} ∈ P.faces →
    {u.val, v.val, z.val} ∈ P.faces → w ≠ z →
      ∠ (X u) (X w) (X v) + ∠ (X u) (X z) (X v) ≤ π

theorem Nondegenerate.angle_mem (hX : P.Nondegenerate X)
    (hf : {u.val, v.val, w.val} ∈ P.faces) : ∠ (X u) (X w) (X v) ∈ Ioo 0 π :=
  EdgeReading.angle_mem_of_side_ne_zero
    (mt EdgeReading.side_eq_zero_iff_collinear.mp (nondegenerate_iff.mp hX u v w hf))

theorem LegalPlacement.entry_le_exit (hX : P.LegalPlacement X)
    (hf : {u.val, v.val, w.val} ∈ P.faces) (hg : {u.val, v.val, z.val} ∈ P.faces)
    (hne : w ≠ z) : ∠ (X u) (X z) (X v) ≤ π - ∠ (X u) (X w) (X v) :=
  le_sub_iff_add_le'.mpr (hX.hinge hf hg hne)

structure TestPlacement (P : Polygon ι) (b : ℕ) (X : P.vertices → Point) : Prop
    extends P.LegalPlacement X where
  count : P.vertices.card ≤ vertexLimit b
  exposed : ∀ f ∈ P.faces, ∃ e ∈ P.boundary, e ∈ Geometry.faceSides f
  edge_ge_one : ∀ ⦃u v : P.vertices⦄, P.edgeGraph.Adj u v → 1 ≤ dist (X u) (X v)
  unit : ∀ ⦃u v : P.vertices⦄, s(u.val, v.val) ∈ P.boundary → dist (X u) (X v) = 1
  angle : ∀ ⦃u v w : P.vertices⦄, {u.val, v.val, w.val} ∈ P.faces →
    s(u.val, v.val) ∈ P.boundary →
      ∠ (X u) (X w) (X v) < π / 2 ∧ sin (∠ (X u) (X w) (X v)) ≤ 1 / R b

theorem TestPlacement.card_le (h : P.TestPlacement b X) : (P.vertices.card : ℝ) ≤ N b := by
  rw [← cast_vertexLimit]
  exact_mod_cast h.count

structure IsTest (b : ℕ) (X : P.vertices → Point) (p q : P.vertices) : Prop where
  placement : P.TestPlacement b X
  separation : R b / 100 ≤ dist (X p) (X q)
  lift : ∃ γ : Path (P.vertex p) (P.vertex q),
    IsStraightLift X γ ∧ MapsTo γ (Ioo 0 1) P.interiorRegion

def score (X : P.vertices → Point) (p q : P.vertices) : ℝ :=
  graphDist X p q / dist (X p) (X q)

theorem IsStraightLift.intrinsicDist_vertices {γ : Path (P.vertex p) (P.vertex q)}
    (h : IsStraightLift X γ) :
    intrinsicDist X (P.vertex p) (P.vertex q) = dist (X p) (X q) := by
  rw [intrinsicDist_eq_dist_of_straight_lift γ h.range_subset h.map_eq,
    develop_vertex, develop_vertex]

namespace IsTest

variable (h : IsTest b X p q)

include h

theorem dist_pos : 0 < dist (X p) (X q) :=
  lt_of_lt_of_le (div_pos (R_pos b) (by norm_num)) h.separation

theorem ne : p ≠ q := fun he => h.dist_pos.ne' (by rw [he, dist_self])

theorem intrinsicDist_eq : intrinsicDist X (P.vertex p) (P.vertex q) = dist (X p) (X q) := by
  obtain ⟨_, hγ, _⟩ := h.lift
  exact hγ.intrinsicDist_vertices

theorem score_le_iff : score X p q ≤ V ↔ graphDist X p q ≤ V * dist (X p) (X q) :=
  div_le_iff₀ h.dist_pos

end IsTest

theorem eq_of_eq_on_boundary {β : Type*} {f : ι → β} {x y : ι}
    (h : ∀ ⦃a c⦄, s(a, c) ∈ P.boundary → f a = f c)
    (hx : x ∈ P.vertices) (hy : y ∈ P.vertices) : f x = f y := by
  induction P using inductionOn generalizing x y with
  | @base a b c hab hac hbc =>
    have hab' : f a = f b := h (by simp [boundary_triangle])
    have hac' : f a = f c := h (by simp [boundary_triangle])
    simp only [vertices_triangle, Finset.mem_insert, Finset.mem_singleton] at hx hy
    grind
  | @step Q a b c hab hc ih =>
    have hac : f a = f c := h (by simp [boundary_attach])
    have hbc : f b = f c := h (by simp [boundary_attach])
    have hold : ∀ ⦃i j⦄, s(i, j) ∈ Q.boundary → f i = f j := by
      intro i j he
      by_cases heq : s(i, j) = s(a, b)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hac.trans hbc.symm
        · exact hbc.trans hac.symm
      · exact h (by simp [boundary_attach, heq, he])
    have eq_a {i} (hi : i ∈ (Q.attach hab hc).vertices) : f i = f a := by
      rw [vertices_attach, Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · exact hac.symm
      · exact ih hold hi (edge_vertices (Q.boundary_subset_edges hab)).2.1
    exact (eq_a hx).trans (eq_a hy).symm

def boundaryGraph (P : Polygon ι) : SimpleGraph P.vertices where
  Adj u v := s(u.val, v.val) ∈ P.boundary
  symm := ⟨fun _ _ h => by rw [Sym2.eq_swap]; exact h⟩
  loopless := ⟨fun _ h => (edge_vertices (P.boundary_subset_edges h)).1 rfl⟩

theorem boundaryGraph_adj : P.boundaryGraph.Adj u v ↔ s(u.val, v.val) ∈ P.boundary := Iff.rfl

instance (P : Polygon ι) : DecidableRel P.boundaryGraph.Adj :=
  fun _ _ => decidable_of_iff _ boundaryGraph_adj.symm

theorem boundaryGraph_connected (P : Polygon ι) : P.boundaryGraph.Connected := by
  have : Nonempty P.vertices := P.edgeGraph_connected.nonempty
  refine ⟨fun u v => ?_⟩
  let f (a : ι) := if ha : a ∈ P.vertices then P.boundaryGraph.connectedComponentMk ⟨a, ha⟩
    else P.boundaryGraph.connectedComponentMk u
  have he : ∀ ⦃a c⦄, s(a, c) ∈ P.boundary → f a = f c := by
    intro a c h
    obtain ⟨_, ha, hc⟩ := edge_vertices (P.boundary_subset_edges h)
    simp only [f, dite_eq_left ha, dite_eq_left hc]
    exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h
  apply SimpleGraph.ConnectedComponent.exact
  simpa only [f, dite_eq_left u.property, dite_eq_left v.property] using
    eq_of_eq_on_boundary he u.property v.property

theorem graphDist_lt_card_of_unit_boundary
    (hu : ∀ ⦃u v : P.vertices⦄, s(u.val, v.val) ∈ P.boundary → dist (X u) (X v) = 1)
    (p q : P.vertices) : graphDist X p q < P.vertices.card := by
  have bound {a c : P.vertices} (r : P.boundaryGraph.Walk a c) :
      graphDist X a c ≤ r.length := by
    induction r with
    | nil => simp
    | @cons i j k hij r ih =>
      refine (graphDist_triangle X i j k).trans ?_
      rw [graphDist_eq_dist_of_adj X (P.boundary_subset_edges hij), hu hij,
        SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact add_le_add ih le_rfl
  obtain ⟨r, hr⟩ := (P.boundaryGraph_connected p q).exists_isPath
  have hlt := hr.length_lt_natCard
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hlt
  exact (bound r).trans_lt (Nat.cast_lt.mpr hlt)

theorem IsTest.score_le_size_bound (h : IsTest b X p q) :
    score X p q ≤ N b / (R b / 100) := by
  have hg := (graphDist_lt_card_of_unit_boundary h.placement.unit p q).le.trans h.placement.card_le
  exact div_le_div₀ ((graphDist_nonneg X p q).trans hg) hg
    (div_pos (R_pos b) (by norm_num)) h.separation

end Polygon

open Polygon

def scoreSet (b : ℕ) : Set ℝ :=
  {r | ∃ (ι : Type) (_ : DecidableEq ι) (P : Polygon ι) (X : P.vertices → Point)
    (p q : P.vertices), IsTest b X p q ∧ score X p q = r}

def NoHigherScore (b : ℕ) (V : ℝ) : Prop := V ∈ upperBounds (scoreSet b)

def W (b : ℕ) : ℝ := sSup (insert 1 (scoreSet b))

theorem Polygon.IsTest.mem_scoreSet {ι : Type} [DecidableEq ι] {P : Polygon ι}
    {X : P.vertices → Point} {p q : P.vertices} (h : IsTest b X p q) :
    score X p q ∈ scoreSet b :=
  ⟨ι, inferInstance, P, X, p, q, h, rfl⟩

theorem bddAbove_scoreSet (b : ℕ) : BddAbove (scoreSet b) := by
  refine ⟨N b / (R b / 100), ?_⟩
  rintro _ ⟨_, _, _, _, _, _, h, rfl⟩
  exact h.score_le_size_bound

theorem isLUB_W (b : ℕ) : IsLUB (insert 1 (scoreSet b)) (W b) :=
  isLUB_csSup (insert_nonempty _ _) ((bddAbove_scoreSet b).insert 1)

theorem noHigherScore_iff_graphDist_le :
    NoHigherScore b V ↔ ∀ {ι : Type} [DecidableEq ι] {P : Polygon ι}
      {X : P.vertices → Point} {p q : P.vertices}, IsTest b X p q →
        graphDist X p q ≤ V * dist (X p) (X q) := by
  constructor
  · intro h ι _ P X p q ht
    exact ht.score_le_iff.mp (h ht.mem_scoreSet)
  · rintro h _ ⟨ι, inst, P, X, p, q, ht, rfl⟩
    exact ht.score_le_iff.mpr (h ht)

theorem W_le_iff : W b ≤ V ↔ 1 ≤ V ∧ NoHigherScore b V := by
  rw [isLUB_le_iff (isLUB_W b), upperBounds_insert]
  rfl

theorem W_le_of_vertexComparison (b : ℕ) (hV : 1 ≤ V)
    (hc : ∀ {ι : Type} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point},
      P.LegalPlacement X → ∀ p q : P.vertices,
        graphDist X p q ≤ V * intrinsicDist X (P.vertex p) (P.vertex q)) :
    W b ≤ V := by
  refine W_le_iff.mpr ⟨hV, noHigherScore_iff_graphDist_le.mpr ?_⟩
  intro ι _ P X p q ht
  rw [← ht.intrinsicDist_eq]
  exact hc ht.placement.toLegalPlacement p q

end DelaunayDirect.WeakPrice.UnitPolygon
