module

public import DelaunayDirect.GPMotion.TriangleFormSum
import DelaunayDirect.GPMotion.GenericSegment
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open scoped Classical

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T U : Triangle}
    {i j : S} {x y z : Pt}

structure TriangleSegment (S : Finset Pt) (x y : Pt) : Prop where
  left : ∀ i j : S, x ∉ line[ℝ, i.val, j.val]
  right : ∀ i j : S, y ∉ line[ℝ, i.val, j.val]
  avoids : Disjoint (segment ℝ x y) (S : Set Pt)
  inside : segment ℝ x y ⊆ interior (convexHull ℝ (S : Set Pt))

theorem exists_triangleSegment (hT : T ∈ D.triangles) (hU : U ∈ D.triangles) :
    ∃ x ∈ interior T.region, ∃ y ∈ interior U.region, TriangleSegment S x y := by
  have hi (V : Triangle) : (interior V.region).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      (affineSpan_eq_top_iff_not_collinear.mpr V.noncollinear)
  let A (e : S × S) := line[ℝ, e.1.val, e.2.val]
  obtain ⟨ho, hd⟩ := open_dense_off_subspaces A fun _ h =>
    affineSpan_eq_top_iff_not_collinear.mp h (collinear_pair ℝ _ _)
  obtain ⟨x, hx, ht⟩ := hd.exists_mem_open isOpen_interior (hi T)
  let B (i : S) := line[ℝ, x, i.val]
  have hb := (open_dense_off_subspaces B fun _ h =>
    affineSpan_eq_top_iff_not_collinear.mp h (collinear_pair ℝ _ _)).2
  obtain ⟨y, ⟨hy, hl⟩, hu⟩ := (hd.inter_of_isOpen_left hb ho).exists_mem_open
    isOpen_interior (hi U)
  refine ⟨x, ht, y, hu, fun i j => hx (i, j), fun i j => hy (i, j), ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun z hz hs => ?_
    let i : S := ⟨z, hs⟩
    have hne : x ≠ z := fun he => hx (i, i) (he ▸ left_mem_affineSpan_pair ℝ z z)
    exact hl i ((mem_segment_iff_wbtw.mp hz).right_mem_affineSpan_of_left_ne hne)
  · exact (convex_convexHull ℝ _).interior.segment_subset
      (interior_mono (convexHull_mono (D.vertices_subset T hT)) ht)
      (interior_mono (convexHull_mono (D.vertices_subset U hU)) hu)

theorem TriangleSegment.crosses (h : TriangleSegment S x y) (hz : z ∈ segment ℝ x y)
    (he : z ∈ segment ℝ i.val j.val) :
    (line[ℝ, i.val, j.val]).SOppSide x y ∧
      z ∈ openSegment ℝ x y ∩ openSegment ℝ i.val j.val := by
  have hl := (mem_segment_iff_wbtw.mp he).mem_affineSpan
  have hs := Set.disjoint_left.mp h.avoids hz
  refine ⟨⟨(mem_segment_iff_wbtw.mp hz).wOppSide₁₃ hl, h.left i j, h.right i j⟩,
    mem_openSegment_of_ne_left_right ?_ ?_ hz, mem_openSegment_of_ne_left_right ?_ ?_ he⟩
  · exact fun e => h.left i j (e.symm ▸ hl)
  · exact fun e => h.right i j (e.symm ▸ hl)
  · exact fun e => hs (e ▸ i.property)
  · exact fun e => hs (e ▸ j.property)

theorem IncidentTriangle.region_inter_eq_segment {b d : Pt}
    (h : IncidentTriangle D i j T b) (k : IncidentTriangle D i j U d) (hne : T ≠ U) :
    T.region ∩ U.region = segment ℝ i.val j.val := by
  rw [D.common_face T h.mem U k.mem, h.vertices, k.vertices, Set.insert_inter_of_notMem,
    Set.inter_eq_left.mpr (Set.subset_insert _ _), convexHull_pair]
  obtain ⟨_, _, hw⟩ := (h.sOppSide_of_ne k hne).exists_sbtw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨hw.left_ne_right, ne₁₂_of_not_collinear h.noncollinear,
    ne₁₃_of_not_collinear h.noncollinear⟩

theorem exists_common_side_of_mem_inter (hT : T ∈ D.triangles) (hU : U ∈ D.triangles)
    (hne : T ≠ U) (hz : z ∈ T.region ∩ U.region) (hs : z ∉ S) :
    ∃ i j b d : S, IncidentTriangle D i j T b.val ∧ IncidentTriangle D i j U d.val ∧
      z ∈ segment ℝ i.val j.val := by
  rcases ((T.vertices : Set Pt) ∩ U.vertices).subsingleton_or_nontrivial with
    hc | ⟨p, hp, q, hq, hpq⟩
  · have hf := (D.common_face T hT U hU).subset hz
    rw [(hc.convex (𝕜 := ℝ)).convexHull_eq] at hf
    exact (hs (D.vertices_subset T hT hf.1)).elim
  · let i : S := ⟨p, D.vertices_subset T hT hp.1⟩
    let j : S := ⟨q, D.vertices_subset T hT hq.1⟩
    have hij : i ≠ j := fun he => hpq (congrArg Subtype.val he)
    obtain ⟨_, h⟩ := exists_incidentTriangle hij (mem_incidentTriangles.mpr ⟨hT, hp.1, hq.1⟩)
    obtain ⟨_, k⟩ := exists_incidentTriangle hij (mem_incidentTriangles.mpr ⟨hU, hp.2, hq.2⟩)
    exact ⟨i, j, h.thirdSite, k.thirdSite, h, k, (h.region_inter_eq_segment k hne).subset hz⟩

theorem TriangleSegment.exists_crossing (h : TriangleSegment S x y)
    {A B : D.triangles} (hx : x ∈ A.val.region) (hy : y ∈ B.val.region)
    {P : D.triangles → Prop} (ha : P A) (hb : ¬P B) :
    ∃ T U : D.triangles, P T ∧ ¬P U ∧ ∃ i j b d : S,
      IncidentTriangle D i j T.val b.val ∧ IncidentTriangle D i j U.val d.val ∧
      (line[ℝ, i.val, j.val]).SOppSide x y ∧
      (openSegment ℝ x y ∩ openSegment ℝ i.val j.val).Nonempty := by
  let piece (Q : D.triangles → Prop) := ⋃ V : D.triangles, ⋃ (_ : Q V), V.val.region
  have closed (Q) : IsClosed (piece Q) :=
    isClosed_iUnion_of_finite fun V => isClosed_iUnion_of_finite fun _ => V.val.isClosed_region
  have mem (Q) (p : Pt) : p ∈ piece Q ↔ ∃ V : D.triangles, Q V ∧ p ∈ V.val.region := by
    simp only [piece, Set.mem_iUnion, exists_prop]
  let N (V : D.triangles) := ¬P V
  have covers : segment ℝ x y ⊆ piece P ∪ piece N := by
    intro p hp
    obtain ⟨V, hV, hv⟩ := D.cover p (interior_subset (h.inside hp))
    by_cases hv' : P ⟨V, hV⟩
    · exact Or.inl ((mem P p).mpr ⟨⟨V, hV⟩, hv', hv⟩)
    · exact Or.inr ((mem N p).mpr ⟨⟨V, hV⟩, hv', hv⟩)
  obtain ⟨z, hz, hp, hn⟩ := isPreconnected_closed_iff.mp
    (convex_segment (𝕜 := ℝ) x y).isPreconnected _ _ (closed P) (closed N) covers
    ⟨x, left_mem_segment ℝ x y, (mem P x).mpr ⟨A, ha, hx⟩⟩
    ⟨y, right_mem_segment ℝ x y, (mem N y).mpr ⟨B, hb, hy⟩⟩
  obtain ⟨T, hT, ht⟩ := (mem P z).mp hp
  obtain ⟨U, hU, hu⟩ := (mem N z).mp hn
  have hne : T.val ≠ U.val := fun e => hU (Subtype.ext e ▸ hT)
  obtain ⟨i, j, b, d, h₁, h₂, he⟩ := exists_common_side_of_mem_inter T.property U.property
    hne ⟨ht, hu⟩ (Set.disjoint_left.mp h.avoids hz)
  obtain ⟨hop, hz'⟩ := h.crosses hz he
  exact ⟨T, U, hT, hU, i, j, b, d, h₁, h₂, hop, z, hz'⟩

def triangleGraph (D : DelaunayTriangulation S) : SimpleGraph D.triangles where
  Adj T U := T ≠ U ∧ ∃ i j b d : S,
    IncidentTriangle D i j T.val b.val ∧ IncidentTriangle D i j U.val d.val
  symm := ⟨by
    rintro T U ⟨hne, i, j, b, d, ht, hu⟩
    exact ⟨hne.symm, i, j, d, b, hu, ht⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem triangleGraph_connected (D : DelaunayTriangulation S) : (triangleGraph D).Connected := by
  let _ := D.nonempty.to_subtype
  refine ⟨fun T U => ?_⟩
  obtain ⟨x, hx, y, hy, h⟩ := exists_triangleSegment T.property U.property
  by_contra hu
  obtain ⟨A, B, ha, hb, i, j, b, d, hA, hB, _⟩ :=
    h.exists_crossing (P := (triangleGraph D).Reachable T) (A := T) (B := U)
      (interior_subset hx) (interior_subset hy) .rfl hu
  have hadj : (triangleGraph D).Adj A B := ⟨fun e => hb (e ▸ ha), i, j, b, d, hA, hB⟩
  exact hb (ha.trans hadj.reachable)

theorem triangle_induction {P : Triangle → Prop} (hT : T ∈ D.triangles) (base : P T)
    (step : ∀ ⦃A B : Triangle⦄ ⦃i j b d : S⦄, IncidentTriangle D i j A b.val →
      IncidentTriangle D i j B d.val → A ≠ B → P A → P B) :
    ∀ U ∈ D.triangles, P U := by
  suffices ∀ V : D.triangles, P V.val from fun U hU => this ⟨U, hU⟩
  intro V
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
    (triangleGraph_connected D ⟨T, hT⟩ V)
  induction path with
  | refl => exact base
  | tail _ he ih =>
    obtain ⟨hne, _, _, _, _, hA, hB⟩ := he
    exact step hA hB (Subtype.val_injective.ne hne) ih

variable {w : S → Pt} {ρ σ : ℝ}

theorem HasTriangleRate.eq_of_incident {b d : Pt}
    (hρ : HasTriangleRate T w ρ) (hσ : HasTriangleRate U w σ)
    (ht : IncidentTriangle D i j T b) (hu : IncidentTriangle D i j U d) : ρ = σ :=
  (hρ ht.ne ht.left ht.right).symm.trans (hσ hu.ne hu.left hu.right)

theorem exists_common_triangleRate
    (hall : ∀ T ∈ D.triangles, ∃ ρ, HasTriangleRate T w ρ) :
    ∃ ρ, ∀ T ∈ D.triangles, HasTriangleRate T w ρ := by
  obtain ⟨T, hT⟩ := D.nonempty
  obtain ⟨ρ, hρ⟩ := hall T hT
  refine ⟨ρ, triangle_induction (P := fun V => HasTriangleRate V w ρ) hT hρ ?_⟩
  intro A B i j b d hA hB _ ha
  obtain ⟨σ, hσ⟩ := hall B hB.mem
  rw [ha.eq_of_incident hσ hA hB]
  exact hσ

theorem forall_hasTriangleRate_iff (D : DelaunayTriangulation S) (w : S → Pt) (ρ : ℝ) :
    (∀ T ∈ D.triangles, HasTriangleRate T w ρ) ↔
      ∀ e ∈ D.graph.edgeFinset, edgeLogLengthRate Subtype.val e w = ρ := by
  constructor
  · intro h e he
    induction e using Sym2.inductionOn with
    | mk i j =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      obtain ⟨hne, T, hT, hi, hj⟩ := he
      exact h T hT hne hi hj
  · intro h T hT i j hij hi hj
    exact h s(i, j) (SimpleGraph.mem_edgeFinset.mpr
      (D.graph.mem_edgeSet.mpr ⟨hij, T, hT, hi, hj⟩))

theorem existsUnique_edgeLogLengthRate_of_edgeAngleRate_eq_zero
    (hw : ∀ e ∈ D.graph.edgeFinset, edgeAngleRate D e w = 0) :
    ∃! ρ, ∀ e ∈ D.graph.edgeFinset, edgeLogLengthRate Subtype.val e w = ρ := by
  obtain ⟨ρ, hρ⟩ := exists_common_triangleRate (exists_triangleRate_of_edgeAngleRate_eq_zero hw)
  refine ⟨ρ, (forall_hasTriangleRate_iff D w ρ).mp hρ, ?_⟩
  intro σ hσ
  obtain ⟨T, hT⟩ := D.nonempty
  obtain ⟨i, j, b, h⟩ := exists_incidentTriangle_of_mem hT
  exact ((forall_hasTriangleRate_iff D w σ).mpr hσ T hT).eq_of_incident (hρ T hT) h h

end DelaunayDirect.GPMotion
