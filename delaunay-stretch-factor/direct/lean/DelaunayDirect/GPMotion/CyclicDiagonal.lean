module

public import DelaunayDirect.GPMotion.PolygonAssembly
public import Mathlib.Analysis.Convex.Side
import Mathlib.Analysis.Convex.Radon

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

def PolygonTriangulation.single (T : Triangle) : PolygonTriangulation (T.vertices : Set Pt) where
  triangles := {T}
  vertices_subset := by simp
  cover := by simp [Triangle.region]
  common_face := by simp [Triangle.region]

namespace LiftPlane

variable {L : LiftPlane} {S V : Set Pt} {a c : Pt}

theorem exists_triangle_of_ncard_eq_three (hL : L.Below S) (hV : V ⊆ L.contacts S)
    (h3 : V.ncard = 3) : ∃ T : Triangle, (T.vertices : Set Pt) = V ∧ trianglePlane T = L := by
  have hf := Set.finite_of_ncard_pos (show 0 < V.ncard by rw [h3]; decide)
  obtain ⟨p, q, hp, hq, hpq⟩ := (Set.one_lt_ncard_iff hf).mp (by rw [h3]; decide)
  obtain ⟨O, _, _, he⟩ := contact_disk hL (hV hp) (hV hq) hpq
  let T : Triangle := ⟨hf.toFinset, (V.ncard_eq_toFinset_card hf).symm.trans h3, O,
    fun _ hx => (he.subset (hV (hf.coe_toFinset.subset hx))).2⟩
  exact ⟨T, hf.coe_toFinset,
    (eq_trianglePlane_of_vertices_subset (T := T) (hf.coe_toFinset.subset.trans hV)).symm⟩

theorem nonempty_polygonTriangulation_of_ncard_eq_three (hL : L.Below S)
    (hV : V ⊆ L.contacts S) (h3 : V.ncard = 3) : Nonempty (PolygonTriangulation V) := by
  obtain ⟨T, rfl, _⟩ := exists_triangle_of_ncard_eq_three hL hV h3
  exact ⟨PolygonTriangulation.single T⟩

theorem convexHull_inter_line (hL : L.Below S) (hV : V ⊆ L.contacts S)
    (ha : a ∈ V) (hc : c ∈ V) (hac : a ≠ c) :
    convexHull ℝ V ∩ (line[ℝ, a, c] : Set Pt) = segment ℝ a c := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hline⟩
    have endpoint {p q : Pt} (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q)
        (h : Wbtw ℝ z p q) : z = p := by
      by_contra hne
      have he := exposedPoints_subset_extremePoints
        (site_mem_exposedPoints hL hV (hV hp).1 (subset_convexHull ℝ V hp))
      exact hne ((mem_extremePoints.mp he).2 z hz q (subset_convexHull ℝ V hq)
        (mem_openSegment_of_ne_left_right hne hpq.symm h.mem_segment)).1
    rcases (collinear_insert_of_mem_affineSpan_pair hline).wbtw_or_wbtw_or_wbtw with h | h | h
    · rw [endpoint ha hc hac h]
      exact left_mem_segment _ _ _
    · rw [endpoint hc ha hac.symm h.symm]
      exact right_mem_segment _ _ _
    · exact h.symm.mem_segment
  · rw [← convexHull_pair]
    exact Set.subset_inter (convexHull_mono (Set.pair_subset ha hc))
      (convexHull_subset_affineSpan _)

theorem contacts_inter_line (hL : L.Below S) (ha : a ∈ L.contacts S)
    (hc : c ∈ L.contacts S) (hac : a ≠ c) :
    L.contacts S ∩ (line[ℝ, a, c] : Set Pt) = {a, c} := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (Set.pair_subset ha hc)
    (subset_affineSpan ℝ _))
  rintro z ⟨hz, hl⟩
  have h := (convexHull_inter_line hL (Set.Subset.refl _) ha hc hac).subset
    ⟨subset_convexHull ℝ _ hz, hl⟩
  rw [← convexHull_pair] at h
  exact (site_mem_convexHull_iff hL (Set.pair_subset ha hc) hz.1).mp h

theorem notMem_sites_of_mem_hulls_of_disjoint {A B : Set Pt} (hL : L.Below S)
    (hA : A ⊆ L.contacts S) (hB : B ⊆ L.contacts S) (hd : Disjoint A B)
    {z : Pt} (hzA : z ∈ convexHull ℝ A) (hzB : z ∈ convexHull ℝ B) : z ∉ S :=
  fun hz => Set.disjoint_left.mp hd ((site_mem_convexHull_iff hL hA hz).mp hzA)
    ((site_mem_convexHull_iff hL hB hz).mp hzB)

theorem exists_crossing_diagonals (hL : L.Below S) (hV : V ⊆ L.contacts S)
    (h4 : 4 ≤ V.ncard) :
    ∃ a b c d, a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ d ∈ V ∧ a ≠ c ∧ b ≠ d ∧
      Disjoint ({a, c} : Set Pt) {b, d} ∧
      (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty := by
  obtain ⟨W, hWV, hf, hn⟩ := Set.exists_subset_ncard_eq h4
  let _ := hf.fintype
  have hdep : ¬AffineIndependent ℝ (Subtype.val : W → Pt) := by
    intro hi
    have h := hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    rw [Set.fintypeCard_eq_ncard, hn, finrank_euclideanSpace_fin] at h
    exact (by decide : ¬4 ≤ 2 + 1) h
  obtain ⟨I, z, hzA, hzB⟩ := Convex.radon_partition hdep
  let A := Subtype.val '' I
  let B := Subtype.val '' Iᶜ
  have hA : A ⊆ V := fun _ ⟨p, _, he⟩ => he ▸ hWV p.property
  have hB : B ⊆ V := fun _ ⟨p, _, he⟩ => he ▸ hWV p.property
  have hd : Disjoint A B := Set.disjoint_image_of_injective Subtype.val_injective
    disjoint_compl_right
  have hz := notMem_sites_of_mem_hulls_of_disjoint hL (hA.trans hV) (hB.trans hV) hd hzA hzB
  have lower {U : Set Pt} (hu : U ⊆ V) (hfin : U.Finite) (h : z ∈ convexHull ℝ U) :
      1 < U.ncard := by
    apply Set.one_lt_ncard_iff_nontrivial_and_finite.mpr
    refine ⟨Set.not_subsingleton_iff.mp fun hs => hz (hV (hu ?_)).1, hfin⟩
    exact hs.convex.convexHull_eq.subset h
  have hsum : A.ncard + B.ncard = 4 := by
    unfold A B
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_add_ncard_compl,
      Nat.card_coe_set_eq, hn]
  have hAn := lower hA (I.toFinite.image _) hzA
  have hBn := lower hB (Iᶜ.toFinite.image _) hzB
  obtain ⟨a, c, hac, hAC⟩ := Set.ncard_eq_two.mp (show A.ncard = 2 by omega)
  obtain ⟨b, d, hbd, hBD⟩ := Set.ncard_eq_two.mp (show B.ncard = 2 by omega)
  obtain ⟨ha, hc⟩ := Set.pair_subset_iff.mp (hAC.symm.subset.trans hA)
  obtain ⟨hb, hd'⟩ := Set.pair_subset_iff.mp (hBD.symm.subset.trans hB)
  have ne {p} (hp : p ∈ V) : p ≠ z := fun he => hz (he ▸ (hV hp).1)
  refine ⟨a, b, c, d, ha, hb, hc, hd', hac, hbd, by rwa [← hAC, ← hBD], z,
    mem_openSegment_of_ne_left_right (ne ha) (ne hc) ?_,
    mem_openSegment_of_ne_left_right (ne hb) (ne hd') ?_⟩
  · rw [← convexHull_pair, ← hAC]
    exact hzA
  · rw [← convexHull_pair, ← hBD]
    exact hzB

theorem exists_separating_diagonal (hL : L.Below S) (hV : V ⊆ L.contacts S)
    (h4 : 4 ≤ V.ncard) :
    ∃ a c, a ∈ V ∧ c ∈ V ∧ a ≠ c ∧
      ∃ b ∈ V, ∃ d ∈ V, (line[ℝ, a, c]).SOppSide b d := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hac, _, hdis, z, hz, hz'⟩ :=
    exists_crossing_diagonals hL hV h4
  have off {p : Pt} (hp : p ∈ V) (h : p ∈ ({b, d} : Set Pt)) : p ∉ line[ℝ, a, c] :=
    fun hl => Set.disjoint_left.mp hdis ((contacts_inter_line hL (hV ha) (hV hc) hac).subset
      ⟨hV hp, hl⟩) h
  have on := (mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hz)).mem_affineSpan
  exact ⟨a, c, ha, hc, hac, b, hb, d, hd,
    (mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hz')).wOppSide₁₃ on,
    off hb (by simp), off hd (by simp)⟩

end LiftPlane
end DelaunayDirect.GPMotion
