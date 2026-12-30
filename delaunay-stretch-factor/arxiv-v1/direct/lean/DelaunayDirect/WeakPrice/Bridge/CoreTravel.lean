module

public import DelaunayDirect.WeakPrice.Bridge.CoreGraphDistance
public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.MinimizingTravel

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice

namespace UnitPolygon

open Polygon

theorem Faces.Route.mem_developedPathLengths {ι : Type*} [DecidableEq ι] {P : Polygon ι}
    {M : Type} {A : Faces M} {wall : M → M → Prop} {p q : M} {D : ℝ}
    (r : A.Route wall p q D) (X : P.vertices → Point) (φ : M → P.vertices → ℝ)
    (mem : ∀ a, φ a ∈ P.realization)
    (leg : ∀ ⦃a b d⦄, A.leg a b d → ENNReal.ofReal d ∈ developedPathLengths X (φ a) (φ b)) :
    ENNReal.ofReal D ∈ developedPathLengths X (φ p) (φ q) := by
  induction r with
  | refl a =>
    refine ⟨Path.refl (φ a), ?_, by simp⟩
    rintro _ ⟨t, rfl⟩
    exact mem a
  | single h _ => exact leg h
  | symm _ ih =>
    rw [developedPathLengths_comm]
    exact ih
  | join r s _ ih ik =>
    obtain ⟨γ, hγ, he⟩ := ih
    obtain ⟨η, hη, hf⟩ := ik
    refine ⟨γ.trans η, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, Path.trans_range]
      exact Set.union_subset hγ hη
    · rw [developedPathLength_trans, he, hf,
        ENNReal.ofReal_add (Faces.travel_nonneg r.travel) (Faces.travel_nonneg s.travel)]

namespace Core

variable {b n : ℕ} (C : Core b n) (hn : 0 < n)

theorem exists_mark (p : Mark n) : ∃ j z, C.mark j z = p := by
  rcases p with x | ⟨j, z⟩
  · exact C.exists_vertex_mark x
  · exact ⟨j, _, C.mark_interior j z⟩

def polygonMark : Mark n → (C.polygon hn).vertices → ℝ
  | .inl x => (C.polygon hn).vertex (C.polygonVertex hn x)
  | .inr (j, z) => AffineMap.lineMap
      ((C.polygon hn).vertex (C.polygonVertex hn (C.endpoint j false)))
      ((C.polygon hn).vertex (C.polygonVertex hn (C.endpoint j true))) z.val

@[simp] theorem polygonMark_vertex (x : Vertex n) :
    C.polygonMark hn (.inl x) = (C.polygon hn).vertex (C.polygonVertex hn x) := rfl

theorem polygonMark_mark (j : Fin (n + 1)) (z : unitInterval) :
    C.polygonMark hn (C.mark j z) = AffineMap.lineMap
      ((C.polygon hn).vertex (C.polygonVertex hn (C.endpoint j false)))
      ((C.polygon hn).vertex (C.polygonVertex hn (C.endpoint j true))) z.val := by
  by_cases h₀ : z = 0
  · simp [h₀]
  by_cases h₁ : z = 1
  · simp [h₁]
  simp [mark, h₀, h₁, polygonMark]

theorem polygonMark_mem_active (j : Fin (n + 1)) (z : unitInterval) :
    C.polygonMark hn (C.mark j z) ∈ (C.polygon hn).simplex (C.activeEdge j).toFinset := by
  rw [polygonMark_mark, activeEdge, Sym2.toFinset_mk_eq]
  exact ((C.polygon hn).convex_simplex _).lineMap_mem (by simp) (by simp) z.property

theorem activeEdge_mem_polygon_edges (j : Fin (n + 1)) :
    C.activeEdge j ∈ (C.polygon hn).edges :=
  (C.mem_polygon_edges_iff hn _).mpr (C.adj_active j)

theorem polygonMark_mem_realization (p : Mark n) :
    C.polygonMark hn p ∈ (C.polygon hn).realization := by
  obtain ⟨j, z, rfl⟩ := C.exists_mark p
  exact edge_subset_realization (C.activeEdge_mem_polygon_edges hn j)
    (C.polygonMark_mem_active hn j z)

@[simp] theorem develop_polygonMark (p : Mark n) :
    (C.polygon hn).develop (C.polygonPlacement hn) (C.polygonMark hn p) = C.developMark p := by
  obtain ⟨j, z, rfl⟩ := C.exists_mark p
  rw [polygonMark_mark, develop_lineMap, develop_vertex, develop_vertex,
    polygonPlacement_polygonVertex, polygonPlacement_polygonVertex,
    develop_endpoint, develop_endpoint, develop_mark]
  simp [position, AffineMap.lineMap_apply_module', add_comm]

variable {p q : Mark n} {D : ℝ}

theorem leg_common_face (h : C.Leg p q D) :
    ∃ f : (C.polygon hn).faces, C.polygonMark hn p ∈ (C.polygon hn).simplex f.val ∧
      C.polygonMark hn q ∈ (C.polygon hn).simplex f.val := by
  cases h with
  | along j z w =>
    obtain ⟨s, hs, he⟩ := Finset.mem_biUnion.mp (C.activeEdge_mem_polygon_edges hn j)
    have sub := edge_subset_face (P := C.polygon hn) (f := ⟨s, hs⟩) he
    exact ⟨⟨s, hs⟩, sub (C.polygonMark_mem_active hn j z), sub (C.polygonMark_mem_active hn j w)⟩
  | across i z w =>
    refine ⟨⟨C.faceLabels i, C.faceLabels_mem_polygon_faces hn i⟩, ?_, ?_⟩
    · exact edge_subset_face ((C.mem_faceSides_faceLabels _ i).mpr (Or.inl rfl))
        (C.polygonMark_mem_active hn i.castSucc z)
    · exact edge_subset_face ((C.mem_faceSides_faceLabels _ i).mpr (Or.inr (Or.inl rfl)))
        (C.polygonMark_mem_active hn i.succ w)

theorem dist_develop_polygonMark_of_leg (h : C.Leg p q D) :
    dist ((C.polygon hn).develop (C.polygonPlacement hn) (C.polygonMark hn p))
      ((C.polygon hn).develop (C.polygonPlacement hn) (C.polygonMark hn q)) = D := by
  rw [develop_polygonMark, develop_polygonMark]
  cases h with
  | along j z w => exact C.dist_develop_along j z w
  | across i z w => exact C.dist_develop_across i z w

theorem route_mem_developedPathLengths {wall : Mark n → Mark n → Prop}
    (r : C.faces.Route wall p q D) :
    ENNReal.ofReal D ∈ developedPathLengths (C.polygonPlacement hn)
      (C.polygonMark hn p) (C.polygonMark hn q) := by
  apply r.mem_developedPathLengths _ _ (C.polygonMark_mem_realization hn)
  intro a c d h
  obtain ⟨f, ha, hc⟩ := C.leg_common_face hn h
  refine ⟨Path.segment _ _, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, Path.range_segment]
    exact (((C.polygon hn).convex_simplex _).segment_subset ha hc).trans (face_subset_realization f)
  · rw [developedPathLength_segment, edist_dist, C.dist_develop_polygonMark_of_leg hn h]

theorem intrinsicDist_le_route {wall : Mark n → Mark n → Prop}
    (r : C.faces.Route wall p q D) :
    intrinsicDist (C.polygonPlacement hn) (C.polygonMark hn p) (C.polygonMark hn q) ≤ D :=
  (ENNReal.ofReal_le_ofReal_iff (Faces.travel_nonneg r.travel)).mp
    ((isLeast_ofReal_intrinsicDist _ (C.polygonMark_mem_realization hn p)
      (C.polygonMark_mem_realization hn q)).2 (C.route_mem_developedPathLengths hn r))

theorem polygonIntrinsicDist_le_travel {x y : Vertex n}
    (r : C.faces.Travel (.inl x) (.inl y) D) : C.polygonIntrinsicDist hn x y ≤ D :=
  C.intrinsicDist_le_route hn r

theorem adj_zero_steps (Z : Core b 0) {x y : Vertex 0} (hne : x ≠ y) : Z.graph.Adj x y := by
  rcases x with a | i
  · rcases y with c | i
    · cases a <;> cases c
      · exact (hne rfl).elim
      · exact Z.adj_active 0
      · exact (Z.adj_active 0).symm
      · exact (hne rfl).elim
    · exact i.elim0
  · exact i.elim0

theorem d_G_le_mul_of_travel_zero_steps (Z : Core b 0) {x y : Vertex 0} {V : ℝ}
    (hV : 1 ≤ V) (r : Z.faces.Travel (.inl x) (.inl y) D) : Z.d_G x y ≤ V * D := by
  by_cases h : x = y
  · subst y
    rw [d_G, WeightedGraph.d_G_self]
    exact mul_nonneg (zero_le_one.trans hV) (Faces.travel_nonneg r)
  exact Z.single_edge hV (Z.adj_zero_steps h) r

variable {U : ℝ} (h : Repair.PriceBounds U) (hatt : ∃ f, Repair.WeakReading f Repair.V_W)
include h hatt

theorem d_G_le_two_mul_of_travel {x y : Vertex n}
    (r : C.faces.Travel (.inl x) (.inl y) D) : C.d_G x y ≤ 2 * D := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact C.d_G_le_mul_of_travel_zero_steps one_le_two r
  · exact C.d_G_le_two_mul_of_polygonIntrinsicDist_le hn h hatt
      (C.polygonIntrinsicDist_le_travel hn r)

end Core

end UnitPolygon

namespace Repair

theorem PriceBounds.liftBound {U : ℝ} (h : PriceBounds U) (hatt : ∃ f, WeakReading f V_W)
    (b : ℕ) : UnitPolygon.Core.LiftBound b := by
  intro n C x y D hr
  exact C.d_G_le_two_mul_of_travel h hatt hr.2.2.travel

end Repair

end DelaunayDirect.WeakPrice
