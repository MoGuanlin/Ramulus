import DelaunayChains.IntegerCoordinates.CopyLabels

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical InnerProductSpace

variable {S : Finset Pt} {p u z : Pt} {C C' : Disk} {H : Set Pt}

def circleDir (p : Pt) (C : Disk) : Pt := C.radius⁻¹ • (C.center - p)

theorem radius_smul_circleDir (p : Pt) (C : Disk) :
    C.radius • circleDir p C = C.center - p :=
  smul_inv_smul₀ C.radius_pos.ne' _

theorem norm_circleDir (hp : p ∈ C.circle) : ‖circleDir p C‖ = 1 := by
  rw [circleDir, norm_smul, Real.norm_of_nonneg (inv_pos.mpr C.radius_pos).le,
    ← dist_eq_norm, dist_comm, (C.mem_circle p).mp hp, inv_mul_cancel₀ C.radius_pos.ne']

theorem power_eq_circleDir (hp : p ∈ C.circle) (z : Pt) :
    C.power z = ‖z - p‖ ^ 2 - 2 * C.radius * ⟪circleDir p C, z - p⟫_ℝ := by
  have hr : ‖C.center - p‖ = C.radius := by
    rw [← dist_eq_norm, dist_comm, (C.mem_circle p).mp hp]
  rw [Disk.power, dist_comm, dist_eq_norm, ← sub_sub_sub_cancel_right C.center z p,
    norm_sub_sq_real, hr, mul_assoc, ← real_inner_smul_left _ _ C.radius, radius_smul_circleDir]
  ring

theorem chord_inner_circleDir (hp : p ∈ C.circle) (hu : u ∈ C.circle) :
    2 * C.radius * ⟪circleDir p C, u - p⟫_ℝ = ‖u - p‖ ^ 2 := by
  have he := (C.power_eq_zero_iff u).mpr hu
  rw [power_eq_circleDir hp, sub_eq_zero] at he
  exact he.symm

theorem inner_circleDir_pos (hp : p ∈ C.circle) (hu : u ∈ C.circle) (hne : u ≠ p) :
    0 < ⟪circleDir p C, u - p⟫_ℝ := by
  rw [← mul_pos_iff_of_pos_left (mul_pos two_pos C.radius_pos), chord_inner_circleDir hp hu]
  exact pow_pos (norm_sub_pos_iff.mpr hne) _

theorem power_of_circleDir_eq (hp : p ∈ C.circle) (hp' : p ∈ C'.circle)
    (hu : u ∈ C.circle) (he : circleDir p C = circleDir p C') :
    C'.power u = (1 - C'.radius / C.radius) * ‖u - p‖ ^ 2 := by
  rw [power_eq_circleDir hp', ← he, sub_mul, one_mul, sub_right_inj,
    ← chord_inner_circleDir hp hu, ← mul_assoc, mul_left_comm (C'.radius / C.radius) 2,
    div_mul_cancel₀ _ C.radius_pos.ne']

variable (D : DelaunayTriangulation S)

theorem exists_other_circle_site (hC : C ∈ D.circumdisks) (p : Pt) :
    ∃ u ∈ S, u ∈ C.circle ∧ u ≠ p := by
  obtain ⟨T, ht, rfl⟩ := D.mem_circumdisks.mp hC
  obtain ⟨u, hu, hne⟩ := exists_mem_ne (show 1 < T.vertices.card by rw [T.card_vertices]; decide) p
  exact ⟨u, D.vertices_subset T ht hu, T.on_circle hu, hne⟩

theorem circleDir_ne_of_radius_lt (hC : C ∈ D.circumdisks) (hC' : C' ∈ D.circumdisks)
    (hp : p ∈ C.circle) (hp' : p ∈ C'.circle) (hlt : C.radius < C'.radius) :
    circleDir p C ≠ circleDir p C' := by
  intro he
  obtain ⟨u, hus, hu, hne⟩ := exists_other_circle_site D hC p
  apply (D.power_nonneg_of_mem_circumdisks hC' hus).not_gt
  rw [power_of_circleDir_eq hp hp' hu he]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr ((one_lt_div C.radius_pos).mpr hlt))
    (pow_pos (norm_sub_pos_iff.mpr hne) _)

theorem eq_of_circleDir_eq (hC : C ∈ D.circumdisks) (hC' : C' ∈ D.circumdisks)
    (hp : p ∈ C.circle) (hp' : p ∈ C'.circle) (he : circleDir p C = circleDir p C') :
    C = C' := by
  have hr : C.radius = C'.radius :=
    le_antisymm (le_of_not_gt fun h => circleDir_ne_of_radius_lt D hC' hC hp' hp h he.symm)
      (le_of_not_gt fun h => circleDir_ne_of_radius_lt D hC hC' hp hp' h he)
  have hc : C.center = C'.center := by
    rw [← sub_left_inj (a := p), ← radius_smul_circleDir, ← radius_smul_circleDir, he, hr]
  cases C
  cases C'
  rw [Disk.mk.injEq]
  exact ⟨hc, hr⟩

theorem IsHullSide.exists_unit_normal (h : IsHullSide S H) :
    ∃ v : Pt, ‖v‖ = 1 ∧ H = (innerSL ℝ v).toExposed (convexHull ℝ (S : Set Pt)) := by
  obtain ⟨f, hf, he⟩ := h.support
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ Pt).surjective f
  have hv : v ≠ 0 := by
    rintro rfl
    exact hf (map_zero _)
  refine ⟨NormedSpace.normalize v, NormedSpace.norm_normalize hv, ?_⟩
  rw [he]
  simp only [ContinuousLinearMap.toExposed, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, NormedSpace.normalize, real_inner_smul_left,
    mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr hv))]

def sideNormal (S : Finset Pt) (H : Set Pt) : Pt :=
  if h : IsHullSide S H then h.exists_unit_normal.choose else 0

theorem IsHullSide.normal_spec (h : IsHullSide S H) :
    ‖sideNormal S H‖ = 1 ∧
      H = (innerSL ℝ (sideNormal S H)).toExposed (convexHull ℝ (S : Set Pt)) := by
  rw [sideNormal, dite_eq_left h]
  exact h.exists_unit_normal.choose_spec

theorem IsHullSide.inner_normal_nonpos (h : IsHullSide S H) (hp : p ∈ H)
    (hz : z ∈ convexHull ℝ (S : Set Pt)) : ⟪sideNormal S H, z - p⟫_ℝ ≤ 0 := by
  rw [h.normal_spec.2] at hp
  rw [inner_sub_right, sub_nonpos]
  exact hp.2 _ hz

theorem IsHullSide.inner_normal_eq_zero_iff (h : IsHullSide S H) (hp : p ∈ H)
    (hz : z ∈ convexHull ℝ (S : Set Pt)) : ⟪sideNormal S H, z - p⟫_ℝ = 0 ↔ z ∈ H := by
  rw [h.normal_spec.2] at hp
  rw [inner_sub_right, sub_eq_zero]
  constructor
  · intro he
    rw [h.normal_spec.2]
    exact ⟨hz, fun w hw => (hp.2 w hw).trans_eq he.symm⟩
  intro hm
  rw [h.normal_spec.2] at hm
  exact (hp.2 _ hz).antisymm (hm.2 _ hp.1)

theorem IsHullSide.inner_normal_neg (h : IsHullSide S H) (hp : p ∈ H)
    (hz : z ∈ convexHull ℝ (S : Set Pt)) (hne : z ∉ H) : ⟪sideNormal S H, z - p⟫_ℝ < 0 :=
  (h.inner_normal_nonpos hp hz).lt_of_ne (mt (h.inner_normal_eq_zero_iff hp hz).mp hne)

theorem sideNormal_injOn (S : Finset Pt) : Set.InjOn (sideNormal S) (hullSides S) := by
  intro H hH J hJ he
  have h := (mem_hullSides.mp hH).normal_spec.2
  rw [he, ← (mem_hullSides.mp hJ).normal_spec.2] at h
  exact h

theorem circleDir_ne_sideNormal (hC : C ∈ D.circumdisks) (hp : p ∈ C.circle)
    (hH : H ∈ incidentSides S p) : circleDir p C ≠ sideNormal S H := by
  obtain ⟨u, hus, hu, hne⟩ := exists_other_circle_site D hC p
  obtain ⟨hs, hm⟩ := mem_incidentSides.mp hH
  have hl := (mem_hullSides.mp hs).inner_normal_nonpos hm (subset_convexHull ℝ _ hus)
  intro he
  rw [← he] at hl
  exact (inner_circleDir_pos hp hu hne).not_ge hl

def directionKinds (p : Pt) : Finset CopyKind :=
  (D.circumdisks.filter fun C => p ∈ C.circle).disjSum (incidentSides S p)

@[simp] theorem inl_mem_directionKinds :
    Sum.inl C ∈ directionKinds D p ↔ C ∈ D.circumdisks ∧ p ∈ C.circle :=
  inl_mem_disjSum.trans mem_filter

@[simp] theorem inr_mem_directionKinds :
    Sum.inr H ∈ directionKinds D p ↔ H ∈ incidentSides S p := inr_mem_disjSum

theorem copyKinds_subset_directionKinds (p : Pt) : copyKinds D p ⊆ directionKinds D p :=
  disjSum_mono (fun _ hc => mem_filter.mpr (incidentCircle_data D hc)) (Subset.refl _)

def copyDirection (S : Finset Pt) (p : Pt) : CopyKind → Pt
  | .inl C => circleDir p C
  | .inr H => sideNormal S H

@[simp] theorem copyDirection_inl : copyDirection S p (.inl C) = circleDir p C := rfl
@[simp] theorem copyDirection_inr : copyDirection S p (.inr H) = sideNormal S H := rfl

variable {i j : CopyKind}

theorem norm_copyDirection_of_mem_directionKinds (hj : j ∈ directionKinds D p) :
    ‖copyDirection S p j‖ = 1 := by
  cases j with
  | inl C => exact norm_circleDir ((inl_mem_directionKinds D).mp hj).2
  | inr H =>
    have h := (inr_mem_directionKinds D).mp hj
    exact (mem_hullSides.mp (mem_incidentSides.mp h).1).normal_spec.1

theorem copyDirection_injOn (p : Pt) :
    Set.InjOn (copyDirection S p) (directionKinds D p) := by
  rintro (C | H) hi (C' | J) hj he <;>
    simp only [mem_coe, inl_mem_directionKinds, inr_mem_directionKinds] at hi hj
  · exact congrArg Sum.inl (eq_of_circleDir_eq D hi.1 hj.1 hi.2 hj.2 he)
  · exact (circleDir_ne_sideNormal D hi.1 hi.2 hj he).elim
  · exact (circleDir_ne_sideNormal D hj.1 hj.2 hi he.symm).elim
  · exact congrArg Sum.inr (sideNormal_injOn S (mem_incidentSides.mp hi).1
      (mem_incidentSides.mp hj).1 he)

theorem norm_copyDirection (hj : j ∈ copyKinds D p) : ‖copyDirection S p j‖ = 1 :=
  norm_copyDirection_of_mem_directionKinds D (copyKinds_subset_directionKinds D p hj)

theorem copyDirection_injOn_copyKinds (p : Pt) :
    Set.InjOn (copyDirection S p) (copyKinds D p) :=
  (copyDirection_injOn D p).mono (coe_subset.mpr (copyKinds_subset_directionKinds D p))

theorem direction_gap (hi : i ∈ directionKinds D p) (hj : j ∈ directionKinds D p)
    (hne : i ≠ j) : 0 < 1 - ⟪copyDirection S p i, copyDirection S p j⟫_ℝ :=
  sub_pos.mpr ((inner_lt_one_iff_real_of_norm_eq_one
    (norm_copyDirection_of_mem_directionKinds D hi)
    (norm_copyDirection_of_mem_directionKinds D hj)).mpr
      fun he => hne (copyDirection_injOn D p hi hj he))

theorem circle_copy_gap (hC : C ∈ D.circumdisks) (hp : p ∈ C.circle)
    (hj : j ∈ copyKinds D p) (hne : j ≠ .inl C) :
    0 < 1 - ⟪circleDir p C, copyDirection S p j⟫_ℝ :=
  direction_gap D (i := .inl C) ((inl_mem_directionKinds D).mpr ⟨hC, hp⟩)
    (copyKinds_subset_directionKinds D p hj) hne.symm

theorem side_copy_gap (hH : H ∈ incidentSides S p) (hj : j ∈ copyKinds D p)
    (hne : j ≠ .inr H) : 0 < ⟪sideNormal S H, sideNormal S H - copyDirection S p j⟫_ℝ := by
  rw [inner_sub_right, inner_self_eq_one_of_norm_eq_one
    (mem_hullSides.mp (mem_incidentSides.mp hH).1).normal_spec.1]
  exact direction_gap D (i := .inr H) ((inr_mem_directionKinds D).mpr hH)
    (copyKinds_subset_directionKinds D p hj) hne.symm

end DelaunayChains.IntegerCoordinates
