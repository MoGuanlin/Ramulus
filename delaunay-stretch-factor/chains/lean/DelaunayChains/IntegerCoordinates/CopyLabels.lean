import DelaunayChains.IntegerCoordinates.SideIncidences
import DelaunayChains.IntegerCoordinates.FaceCount

namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {S : Finset Pt} (D : DelaunayTriangulation S) {T : Triangle} {p : Pt}
  {C : Disk} {H : Set Pt}

noncomputable def incidentCircles (p : Pt) : Finset Disk :=
  (incidentFaces D p).image Triangle.circumdisk

theorem mem_incidentCircles :
    C ∈ incidentCircles D p ↔ ∃ T ∈ D.triangles, p ∈ T.vertices ∧ T.circumdisk = C := by
  simp only [incidentCircles, mem_image, mem_incidentFaces, and_assoc]

theorem incidentCircle_data (h : C ∈ incidentCircles D p) :
    C ∈ D.circumdisks ∧ p ∈ C.circle := by
  obtain ⟨T, ht, hp, rfl⟩ := (mem_incidentCircles D).mp h
  exact ⟨D.circumdisk_mem ht, T.on_circle hp⟩

abbrev CopyKind := Disk ⊕ Set Pt

noncomputable def copyKinds (p : Pt) : Finset CopyKind :=
  (incidentCircles D p).disjSum (incidentSides S p)

@[simp] theorem inl_mem_copyKinds :
    Sum.inl C ∈ copyKinds D p ↔ C ∈ incidentCircles D p := inl_mem_disjSum

@[simp] theorem inr_mem_copyKinds :
    Sum.inr H ∈ copyKinds D p ↔ H ∈ incidentSides S p := inr_mem_disjSum

noncomputable def copyLabels : Finset (Pt × CopyKind) :=
  (S.sigma (copyKinds D)).map (Equiv.sigmaEquivProd Pt CopyKind).toEmbedding

@[simp] theorem mem_copyLabels {l : Pt × CopyKind} :
    l ∈ copyLabels D ↔ l.1 ∈ S ∧ l.2 ∈ copyKinds D l.1 := by
  rw [copyLabels, mem_map_equiv, mem_sigma]
  rfl

theorem face_copyLabel (ht : T ∈ D.triangles) (hp : p ∈ T.vertices) :
    (p, Sum.inl T.circumdisk) ∈ copyLabels D :=
  (mem_copyLabels D).mpr ⟨D.vertices_subset T ht hp, (inl_mem_copyKinds D).mpr
    ((mem_incidentCircles D).mpr ⟨T, ht, hp, rfl⟩)⟩

theorem side_copyLabel (hp : p ∈ S) (hH : H ∈ hullSides S) (hm : p ∈ H) :
    (p, Sum.inr H) ∈ copyLabels D :=
  (mem_copyLabels D).mpr ⟨hp, (inr_mem_copyKinds D).mpr (mem_incidentSides.mpr ⟨hH, hm⟩)⟩

def labelSite (l : copyLabels D) : S := ⟨l.val.1, ((mem_copyLabels D).mp l.property).1⟩

theorem labelSite_surjective : Function.Surjective (labelSite D) := by
  intro u
  obtain ⟨T, ht, hu⟩ := D.uses_sites u.val u.property
  exact ⟨⟨_, face_copyLabel D ht hu⟩, rfl⟩

theorem card_copyLabels :
    (copyLabels D).card =
      (∑ p ∈ S, (incidentCircles D p).card) + ∑ p ∈ S, (incidentSides S p).card := by
  rw [copyLabels, card_map, card_sigma]
  simp only [copyKinds, card_disjSum, sum_add_distrib]

theorem sum_card_incidentCircles_le :
    ∑ p ∈ S, (incidentCircles D p).card ≤ 3 * D.triangles.card := by
  rw [← sum_card_incidentFaces D]
  exact sum_le_sum fun _ _ => card_image_le

include D in
theorem sum_card_incidentSides_le :
    ∑ p ∈ S, (incidentSides S p).card ≤ 2 * (hullSites S).card := by
  have hs : hullSites S ⊆ S := fun _ hp => (mem_hullSites.mp hp).1
  refine (sum_le_sum fun p hp => card_incidentSides_le D hp).trans_eq ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, smul_eq_mul, mul_comm]

theorem card_copyLabels_bounds :
    S.card ≤ (copyLabels D).card ∧ (copyLabels D).card ≤ 6 * S.card - 6 - (hullSites S).card := by
  constructor
  · simpa using Fintype.card_le_of_surjective _ (labelSite_surjective D)
  rw [card_copyLabels]
  refine (add_le_add (sum_card_incidentCircles_le D) (sum_card_incidentSides_le D)).trans ?_
  have hf := card_triangles_add D
  omega

end DelaunayChains.IntegerCoordinates
