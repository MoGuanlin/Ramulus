module

public import DelaunayDirect.Basic
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Convex.StrictConvexBetween

public noncomputable section
namespace DelaunayDirect.RetentionBridge

private theorem vertices_independent (T : Triangle) :
    AffineIndependent ℝ (Subtype.val : T.vertices → Pt) := by
  have hc : Fintype.card T.vertices = 1 + 2 := by rw [Fintype.card_coe, T.card_vertices]
  rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ _ hc, ← collinear_iff_finrank_le_one]
  exact (Subtype.range_val (s := (T.vertices : Set Pt))).symm ▸ T.noncollinear

theorem exists_side_of_mem_region_not_interior (T : Triangle) {z : Pt}
    (hz : z ∈ T.region) (hbd : z ∉ interior T.region) :
    ∃ E : Finset Pt, E ⊆ T.vertices ∧ E.card = 2 ∧ z ∈ convexHull ℝ (E : Set Pt) := by
  classical
  have hi := vertices_independent T
  let b : AffineBasis T.vertices ℝ Pt := ⟨Subtype.val, hi,
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      rw [Fintype.card_coe, T.card_vertices, finrank_euclideanSpace_fin])⟩
  have hr : T.region = convexHull ℝ (Set.range b) :=
    congrArg (convexHull ℝ) (Subtype.range_val (s := (T.vertices : Set Pt))).symm
  rw [hr, b.convexHull_eq_nonneg_coord, Set.mem_ofPred_eq] at hz
  rw [hr, b.interior_convexHull, Set.mem_ofPred_eq] at hbd
  obtain ⟨c, hc⟩ := not_forall.mp hbd
  have hzero : b.coord c z = 0 := le_antisymm (le_of_not_gt hc) (hz c)
  have hcard : (Finset.univ.erase c).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_coe, T.card_vertices]
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp hcard
  have hsum := b.sum_coord_apply_eq_one z
  have hval := b.linear_combination_coord_eq_self z
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), he, Finset.sum_pair huv,
    hzero, zero_add] at hsum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), he, Finset.sum_pair huv,
    hzero, zero_smul, zero_add] at hval
  refine ⟨{u.val, v.val}, Finset.insert_subset u.property (Finset.singleton_subset_iff.mpr v.property),
    Finset.card_pair (Subtype.val_injective.ne huv), ?_⟩
  rw [Finset.coe_pair, convexHull_pair]
  exact ⟨_, _, hz u, hz v, hsum, hval⟩

variable {S : Finset Pt} (D : DelaunayTriangulation S)

def oldSides : Finset (Finset Pt) :=
  D.triangles.biUnion fun T => T.vertices.powersetCard 2

theorem mem_oldSides {E : Finset Pt} :
    E ∈ oldSides D ↔ ∃ T ∈ D.triangles, E ⊆ T.vertices ∧ E.card = 2 := by
  simp only [oldSides, Finset.mem_biUnion, Finset.mem_powersetCard]

theorem segment_covered_by_oldSides (i j : S)
    (h : ∀ T ∈ D.triangles, Disjoint (segment ℝ i.val j.val) (interior T.region))
    {z : Pt} (hz : z ∈ segment ℝ i.val j.val) :
    ∃ E ∈ oldSides D, z ∈ convexHull ℝ (E : Set Pt) := by
  have hseg : segment ℝ i.val j.val ⊆ convexHull ℝ (S : Set Pt) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ i.property)
      (subset_convexHull ℝ _ j.property)
  obtain ⟨T, hT, hzT⟩ := D.cover z (hseg hz)
  obtain ⟨E, hE, hcard, hzE⟩ :=
    exists_side_of_mem_region_not_interior T hzT (Set.disjoint_left.mp (h T hT) hz)
  exact ⟨E, (mem_oldSides D).mpr ⟨T, hT, hE, hcard⟩, hzE⟩

private theorem side_subset_of_meeting_face {T : Triangle} {E F : Finset Pt}
    (hE : E ⊆ T.vertices) (hF : F ⊆ T.vertices) (hc : E.card = 2)
    {z : Pt} (hne : z ∉ E) (hzE : z ∈ convexHull ℝ (E : Set Pt))
    (hzF : z ∈ convexHull ℝ (F : Set Pt)) : E ⊆ F := by
  classical
  have hz : z ∈ convexHull ℝ (↑(E ∩ F) : Set Pt) := by
    rw [Finset.coe_inter, (vertices_independent T).convexHull_inter hE hF]
    exact ⟨hzE, hzF⟩
  by_contra hn
  have hlt : (E ∩ F).card < E.card :=
    Finset.card_lt_card ⟨Finset.inter_subset_left, fun h => hn (h.trans Finset.inter_subset_right)⟩
  rw [hc] at hlt
  have hs := Finset.card_le_one_iff_subsingleton.mp (Nat.le_of_lt_succ hlt)
  rw [hs.convex.convexHull_eq] at hz
  exact hne (Finset.inter_subset_left hz)

theorem oldSides_eq_of_meet_off_sites {E F : Finset Pt}
    (hE : E ∈ oldSides D) (hF : F ∈ oldSides D) {z : Pt} (hz : z ∉ S)
    (hzE : z ∈ convexHull ℝ (E : Set Pt)) (hzF : z ∈ convexHull ℝ (F : Set Pt)) :
    E = F := by
  classical
  obtain ⟨T, hT, hET, hcE⟩ := (mem_oldSides D).mp hE
  obtain ⟨U, hU, hFU, hcF⟩ := (mem_oldSides D).mp hF
  have hne : z ∉ E := fun h => hz (D.vertices_subset T hT (hET h))
  have hface : z ∈ convexHull ℝ (↑(T.vertices ∩ U.vertices) : Set Pt) := by
    rw [Finset.coe_inter, ← D.common_face T hT U hU]
    exact ⟨convexHull_mono (Finset.coe_subset.mpr hET) hzE,
      convexHull_mono (Finset.coe_subset.mpr hFU) hzF⟩
  have hEU : E ⊆ U.vertices :=
    (side_subset_of_meeting_face hET Finset.inter_subset_left hcE hne hzE hface).trans
      Finset.inter_subset_right
  exact Finset.eq_of_subset_of_card_le
    (side_subset_of_meeting_face hEU hFU hcE hne hzE hzF) (by rw [hcF, hcE])

theorem site_mem_oldSide {E : Finset Pt} (hE : E ∈ oldSides D)
    {z : Pt} (hz : z ∈ S) (h : z ∈ convexHull ℝ (E : Set Pt)) : z ∈ E := by
  classical
  obtain ⟨T, hT, hET, hc⟩ := (mem_oldSides D).mp hE
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
  rw [Finset.coe_pair, convexHull_pair, mem_segment_iff_wbtw] at h
  by_contra hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  have hstrict : Sbtw ℝ a z b := ⟨h, hn.1, hn.2⟩
  have ha := (T.circumdisk.mem_circle a).mp (T.on_circle (hET (by simp)))
  have hb := (T.circumdisk.mem_circle b).mp (T.on_circle (hET (by simp)))
  apply D.empty_disk T hT z hz
  rw [Disk.mem_openDisk]
  simpa only [ha, hb, max_self] using hstrict.dist_lt_max_dist T.circumdisk.center

end DelaunayDirect.RetentionBridge
