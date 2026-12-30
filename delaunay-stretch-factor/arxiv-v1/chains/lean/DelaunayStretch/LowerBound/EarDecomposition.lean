module

public import DelaunayStretch.LowerBound.EarSelection
import Mathlib.Analysis.Convex.Join

@[expose] public noncomputable section

namespace DelaunayStretch.Disk
open Set

variable {O : Disk} {T : Finset Pt} {a v b p q : Pt} {X : Set Pt}

theorem face_eq_convexHull_of_subset_circle (hT : (T : Set Pt) ⊆ O.circle) :
    O.face T = convexHull ℝ (T : Set Pt) := by
  rw [face, boundarySites, inter_eq_self_of_subset_left hT]

theorem IsFaceEdge.segment_inter_convexHull (he : O.IsFaceEdge T a b)
    (hX : X ⊆ O.boundarySites T) :
    segment ℝ a b ∩ convexHull ℝ X = convexHull ℝ ({a, b} ∩ X) := by
  rw [inter_comm, Transfer.convexHull_inter_of_isExtreme (O.convex_face T)
    (convex_segment a b) he.exposed.isExtreme (hX.trans (O.boundarySites_subset_face T)),
    inter_comm X, ← he.inter_boundarySites, inter_assoc, inter_eq_self_of_subset_right hX]

namespace ClockwiseNext

variable (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b) (hab : a ≠ b)

def earTriangle : Triangle where
  vertices := {a, v, b}
  card_vertices := Finset.card_eq_three.mpr ⟨a, v, b, hav.ne, hab, hvb.ne, rfl⟩
  circumdisk := O
  on_circle := by
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    exact insert_subset hav.left_mem.2
      (insert_subset hav.right_mem.2 (singleton_subset_iff.mpr hvb.right_mem.2))

theorem earTriangle_vertices : (hav.earTriangle hvb hab).vertices = {a, v, b} := rfl

theorem earTriangle_vertices_subset : (hav.earTriangle hvb hab).vertices ⊆ T := by
  rw [earTriangle_vertices, Finset.insert_subset_iff, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]
  exact ⟨hav.left_mem.1, hav.right_mem.1, hvb.right_mem.1⟩

theorem tip_mem_earTriangle : v ∈ (hav.earTriangle hvb hab).vertices := by
  simp [earTriangle_vertices]

theorem diagonal_subset_earTriangle : segment ℝ a b ⊆ (hav.earTriangle hvb hab).region := by
  apply segment_subset_convexHull <;> simp [earTriangle_vertices]

theorem chordSide_nonneg_of_mem_earTriangle (hp : p ∈ (hav.earTriangle hvb hab).region) :
    0 ≤ chordSide a b p := by
  have h : ((hav.earTriangle hvb hab).vertices : Set Pt) ⊆ chordSide a b ⁻¹' Ici 0 := by
    rw [earTriangle_vertices, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    refine insert_subset ?_ (insert_subset (hav.chordSide_pos_middle hvb hab).le
      (singleton_subset_iff.mpr ?_))
    · simp [chordSide_apply]
    · simp [chordSide_apply, mul_comm]
  exact convexHull_min h (Convex.affine_preimage (chordSide a b) (convex_Ici 0)) hp

theorem earTriangle_inter_face_erase :
    (hav.earTriangle hvb hab).region ∩ O.face (T.erase v) = segment ℝ a b := by
  have hnew := hav.erase_middle hvb hab
  refine Subset.antisymm ?_ (subset_inter (hav.diagonal_subset_earTriangle hvb hab)
    hnew.isFaceEdge.exposed.subset)
  rintro p ⟨hp, hp'⟩
  exact mem_segment_of_chordSide_eq_zero hav.left_mem.2 hvb.right_mem.2 hab
    (O.face_subset_closedDisk _ hp') ((hnew.chordSide_nonpos_of_mem_face hp').antisymm
      (hav.chordSide_nonneg_of_mem_earTriangle hvb hab hp))

private theorem segment_split {z : Pt} (hz : z ∈ segment ℝ p q) :
    segment ℝ p q = segment ℝ p z ∪ segment ℝ z q := by
  rw [segment_eq_image_lineMap] at hz ⊢
  obtain ⟨t, ht, rfl⟩ := hz
  rw [← Icc_union_Icc_eq_Icc ht.1 ht.2, image_union, ← segment_eq_Icc ht.1,
    ← segment_eq_Icc ht.2, image_segment, image_segment, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one]

theorem segment_subset_earTriangle_union (hp : p ∈ O.face (T.erase v)) :
    segment ℝ p v ⊆ (hav.earTriangle hvb hab).region ∪ O.face (T.erase v) := by
  obtain ⟨z, hz, hd⟩ := hav.segment_inter_diagonal_nonempty hvb hab hp
  rw [segment_split hz]
  have he := (hav.erase_middle hvb hab).isFaceEdge
  have ht := (hav.earTriangle hvb hab).vertex_mem_region (hav.tip_mem_earTriangle hvb hab)
  exact union_subset
    (((O.convex_face _).segment_subset hp (he.exposed.subset hd)).trans subset_union_right)
    (((convex_convexHull ℝ _).segment_subset (hav.diagonal_subset_earTriangle hvb hab hd) ht).trans
      subset_union_left)

theorem face_eq_earTriangle_union :
    O.face T = (hav.earTriangle hvb hab).region ∪ O.face (T.erase v) := by
  have hs : O.boundarySites T = insert v (O.boundarySites (T.erase v)) := by
    ext p
    by_cases hp : p = v
    · subst p
      exact iff_of_true hav.right_mem (mem_insert ..)
    · simp [boundarySites, hp]
  refine Subset.antisymm ?_ (union_subset (convexHull_mono ?_) (convexHull_mono ?_))
  · intro p hp
    rw [face, hs, convexHull_insert ⟨a, (hav.erase_middle hvb hab).left_mem⟩,
      convexJoin_comm, mem_convexJoin] at hp
    obtain ⟨q, hq, w, hw, hp⟩ := hp
    rw [mem_singleton_iff.mp hw] at hp
    exact hav.segment_subset_earTriangle_union hvb hab hq hp
  · exact fun _ hp => ⟨hav.earTriangle_vertices_subset hvb hab hp,
      (hav.earTriangle hvb hab).on_circle hp⟩
  · exact fun _ hp => ⟨Finset.mem_of_mem_erase hp.1, hp.2⟩

theorem convexHull_eq_earTriangle_union (hT : (T : Set Pt) ⊆ O.circle) :
    convexHull ℝ (T : Set Pt) =
      (hav.earTriangle hvb hab).region ∪ convexHull ℝ (T.erase v : Set Pt) := by
  have hr : (T.erase v : Set Pt) ⊆ O.circle := fun _ hp => hT (Finset.mem_of_mem_erase hp)
  rw [← face_eq_convexHull_of_subset_circle hT, ← face_eq_convexHull_of_subset_circle hr,
    hav.face_eq_earTriangle_union hvb hab]

theorem earTriangle_inter_convexHull (hX : X ⊆ O.boundarySites (T.erase v)) :
    (hav.earTriangle hvb hab).region ∩ convexHull ℝ X =
      convexHull ℝ (((hav.earTriangle hvb hab).vertices : Set Pt) ∩ X) := by
  have hx : convexHull ℝ X ⊆ O.face (T.erase v) := convexHull_mono hX
  have hv : v ∉ X := fun h => Finset.notMem_erase v T (hX h).1
  calc
    _ = segment ℝ a b ∩ convexHull ℝ X := by
      rw [← hav.earTriangle_inter_face_erase hvb hab, inter_assoc, inter_eq_self_of_subset_right hx]
    _ = convexHull ℝ ({a, b} ∩ X) :=
      (hav.erase_middle hvb hab).isFaceEdge.segment_inter_convexHull hX
    _ = _ := by
      rw [earTriangle_vertices, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        Set.insert_comm a v, insert_inter_of_notMem hv]

theorem earTriangle_inter_region (hT : (T : Set Pt) ⊆ O.circle)
    {U : Triangle} (hU : U.vertices ⊆ T.erase v) :
    (hav.earTriangle hvb hab).region ∩ U.region =
      convexHull ℝ (((hav.earTriangle hvb hab).vertices : Set Pt) ∩ (U.vertices : Set Pt)) :=
  hav.earTriangle_inter_convexHull hvb hab fun _ hp =>
    ⟨hU hp, hT (Finset.mem_of_mem_erase (hU hp))⟩

theorem earTriangle_or_erase_iff (hT : (T : Set Pt) ⊆ O.circle) (hc : 3 ≤ T.card)
    (hpq : p ≠ q) :
    (p ∈ (hav.earTriangle hvb hab).vertices ∧ q ∈ (hav.earTriangle hvb hab).vertices) ∨
        O.IsFaceEdge (T.erase v) p q ↔
      O.IsFaceEdge T p q ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  rw [isFaceEdge_erase_iff hT hc hav hvb]
  simp only [earTriangle_vertices, Finset.mem_insert, Finset.mem_singleton]
  by_cases hp : p = v
  · subst p
    simp [hav.isFaceEdge_iff_eq hvb, hav.ne.symm, hvb.ne, hpq.symm]
  by_cases hq : q = v
  · subst q
    rw [show O.IsFaceEdge T p v ↔ O.IsFaceEdge T v p from ⟨IsFaceEdge.symm, IsFaceEdge.symm⟩]
    simp [hav.isFaceEdge_iff_eq hvb, hav.ne.symm, hvb.ne, hp]
  grind

theorem earTriangle_bounds_iff {f : Pt → ℝ} (hT : (T : Set Pt) ⊆ O.circle)
    (hf : O.SideBounds T f) (hc : 4 ≤ T.card) :
    (∀ ⦃p q⦄, p ∈ (hav.earTriangle hvb hab).vertices → q ∈ (hav.earTriangle hvb hab).vertices →
      |f p - f q| ≤ dist p q) ↔ O.EligibleEar T f v := by
  rw [eligibleEar_iff hc hav hvb]
  refine ⟨fun h => h (by simp [earTriangle_vertices]) (by simp [earTriangle_vertices]), ?_⟩
  intro hd p q hp hq
  by_cases hpq : p = q
  · simp [hpq]
  rcases (hav.earTriangle_or_erase_iff hvb hab hT (by omega) hpq).mp (Or.inl ⟨hp, hq⟩) with
    he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hf he
  · exact hd
  · rwa [abs_sub_comm, dist_comm]

end ClockwiseNext
end DelaunayStretch.Disk
