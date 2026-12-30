module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonDual
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {s t : Finset ι}
  {x : P.vertices → ℝ} {u v : P.vertices} {f g : P.faces} {e : Sym2 ι}

def vertex (P : Polygon ι) (v : P.vertices) : P.vertices → ℝ := Pi.single v 1

@[simp] theorem vertex_apply_self (v : P.vertices) : P.vertex v v = 1 :=
  Pi.single_eq_same _ _

theorem vertex_apply_of_ne (h : u ≠ v) : P.vertex v u = 0 :=
  Pi.single_eq_of_ne h _

theorem vertex_injective (P : Polygon ι) : Function.Injective P.vertex :=
  Pi.single_left_injective one_ne_zero

def simplex (P : Polygon ι) (s : Finset ι) : Set (P.vertices → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∀ v : P.vertices, v.val ∉ s → x v = 0}

theorem mem_simplex : x ∈ P.simplex s ↔
    (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∀ v : P.vertices, v.val ∉ s → x v = 0 :=
  Iff.rfl

@[simp] theorem vertex_mem_simplex : P.vertex v ∈ P.simplex s ↔ v.val ∈ s := by
  constructor
  · intro hv
    by_contra h
    exact one_ne_zero ((vertex_apply_self v).symm.trans (hv.2.2 v h))
  · intro hv
    refine ⟨fun w => ?_, by simp [vertex], fun w hw => ?_⟩
    · by_cases h : w = v
      · simp [h]
      · exact (vertex_apply_of_ne h).ge
    · exact vertex_apply_of_ne fun h => hw (h.symm ▸ hv)

theorem simplex_mono (P : Polygon ι) (h : s ⊆ t) : P.simplex s ⊆ P.simplex t :=
  fun _ hx => ⟨hx.1, hx.2.1, fun v hv => hx.2.2 v (fun hs => hv (h hs))⟩

theorem simplex_subset_iff (hs : s ⊆ P.vertices) :
    P.simplex s ⊆ P.simplex t ↔ s ⊆ t := by
  refine ⟨fun h a ha => ?_, P.simplex_mono⟩
  let v : P.vertices := ⟨a, hs ha⟩
  exact (vertex_mem_simplex (v := v)).mp (h (vertex_mem_simplex.mpr ha))

theorem simplex_inter (P : Polygon ι) (s t : Finset ι) :
    P.simplex s ∩ P.simplex t = P.simplex (s ∩ t) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (P.simplex_mono Finset.inter_subset_left)
    (P.simplex_mono Finset.inter_subset_right))
  rintro x ⟨hs, ht⟩
  refine ⟨hs.1, hs.2.1, fun v hv => ?_⟩
  by_cases h : v.val ∈ s
  · exact ht.2.2 v fun h' => hv (Finset.mem_inter.mpr ⟨h, h'⟩)
  · exact hs.2.2 v h

theorem convex_simplex (P : Polygon ι) (s : Finset ι) : Convex ℝ (P.simplex s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v => add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
  · intro v hv
    simp [hx.2.2 v hv, hy.2.2 v hv]

theorem simplex_eq_convexHull (P : Polygon ι) (s : Finset ι) :
    P.simplex s = convexHull ℝ (P.vertex '' {v : P.vertices | v.val ∈ s}) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (P.convex_simplex s))
  · intro x hx
    have hsum : ∑ᶠ v, x v = 1 := by rw [finsum_eq_sum_of_fintype, hx.2.1]
    rw [pi_eq_sum_univ' x, ← finsum_eq_sum_of_fintype]
    refine (convex_convexHull ℝ _).finsum_mem (z := P.vertex) hx.1 hsum fun v hv => ?_
    exact subset_convexHull ℝ _ ⟨v, of_not_not fun h => hv (hx.2.2 v h), rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact vertex_mem_simplex.mpr hv

theorem isCompact_simplex (P : Polygon ι) (s : Finset ι) : IsCompact (P.simplex s) := by
  rw [simplex_eq_convexHull]
  exact ((Set.toFinite _).image _).isCompact_convexHull ℝ

theorem isClosed_simplex (P : Polygon ι) (s : Finset ι) : IsClosed (P.simplex s) :=
  (P.isCompact_simplex s).isClosed

theorem simplex_singleton (v : P.vertices) : P.simplex {v.val} = {P.vertex v} := by
  have h : {w : P.vertices | w.val ∈ ({v.val} : Finset ι)} = {v} := by ext; simp
  rw [simplex_eq_convexHull, h, Set.image_singleton, convexHull_singleton]

theorem simplex_pair (u v : P.vertices) :
    P.simplex {u.val, v.val} = segment ℝ (P.vertex u) (P.vertex v) := by
  have h : {w : P.vertices | w.val ∈ ({u.val, v.val} : Finset ι)} = {u, v} := by ext; simp
  rw [simplex_eq_convexHull, h, Set.image_pair, convexHull_pair]

def realization (P : Polygon ι) : Set (P.vertices → ℝ) :=
  ⋃ f : P.faces, P.simplex f.val

theorem mem_realization : x ∈ P.realization ↔ ∃ f : P.faces, x ∈ P.simplex f.val :=
  Set.mem_iUnion

theorem face_subset_realization (f : P.faces) : P.simplex f.val ⊆ P.realization :=
  fun _ hx => mem_realization.mpr ⟨f, hx⟩

@[simp] theorem vertex_mem_realization (v : P.vertices) : P.vertex v ∈ P.realization := by
  obtain ⟨s, hs, hv⟩ := mem_vertices.mp v.property
  exact face_subset_realization ⟨s, hs⟩ (vertex_mem_simplex.mpr hv)

theorem isCompact_realization (P : Polygon ι) : IsCompact P.realization :=
  isCompact_iUnion fun f : P.faces => P.isCompact_simplex f.val

theorem isClosed_realization (P : Polygon ι) : IsClosed P.realization :=
  P.isCompact_realization.isClosed

theorem edge_subset_face (he : e ∈ Geometry.faceSides f.val) :
    P.simplex e.toFinset ⊆ P.simplex f.val := by
  obtain ⟨a, b⟩ := e
  obtain ⟨_, ha, hb⟩ := Geometry.mk_mem_faceSides.mp he
  rw [Sym2.toFinset_mk_eq]
  exact P.simplex_mono (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))

theorem edge_subset_realization (he : e ∈ P.edges) : P.simplex e.toFinset ⊆ P.realization := by
  obtain ⟨s, hs, he'⟩ := Finset.mem_biUnion.mp he
  exact (edge_subset_face (f := ⟨s, hs⟩) he').trans (face_subset_realization _)

theorem exists_segment_of_mem_edges (he : e ∈ P.edges) :
    ∃ u v : P.vertices, u ≠ v ∧ e = s(u.val, v.val) ∧
      P.simplex e.toFinset = segment ℝ (P.vertex u) (P.vertex v) := by
  obtain ⟨a, b⟩ := e
  obtain ⟨hne, ha, hb⟩ := edge_vertices he
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hne (congrArg Subtype.val h), rfl, ?_⟩
  rw [Sym2.toFinset_mk_eq]
  exact simplex_pair ⟨a, ha⟩ ⟨b, hb⟩

theorem hinge_nonempty (e : P.hinges) : (P.simplex e.val.toFinset).Nonempty := by
  have he : e.val ∈ P.edges := (Finset.mem_filter.mp e.property).1
  obtain ⟨u, v, _, _, h⟩ := exists_segment_of_mem_edges he
  rw [h]
  exact ⟨_, left_mem_segment ℝ (P.vertex u) (P.vertex v)⟩

theorem simplex_inter_of_dual_adj (h : P.dual.Adj f g) :
    P.simplex f.val ∩ P.simplex g.val =
      P.simplex (P.dualEdgeEquiv ⟨s(f, g), h⟩).val.toFinset := by
  rw [simplex_inter, shared_vertices_of_dual_adj h]

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
