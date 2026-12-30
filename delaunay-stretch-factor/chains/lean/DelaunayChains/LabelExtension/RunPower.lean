module

public import DelaunayChains.LabelExtension.RunFrame
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension.PositiveRun

open Set
open scoped InnerProductSpace

variable (R : PositiveRun) {s x u v : ℝ}

theorem hasDerivWithinAt_power (X : Pt) (hs : s ∈ Icc R.a R.g) :
    HasDerivWithinAt (fun z => (R.disk z).power X)
      (-(2 * R.rate s) * ⟪X - R.site .short s, normal s⟫_ℝ) (Icc R.a R.g) s := by
  have hd := ((R.center_deriv s hs).const_sub X).norm_sq.fun_sub
    ((R.radius_deriv s hs).fun_pow 2)
  simp only [Disk.power, dist_eq_norm]
  convert hd using 1
  rw [inner_neg_right, real_inner_smul_right,
    ← sub_sub_sub_cancel_right X (R.site .short s) (R.disk s).center,
    inner_sub_left, R.radial_projection .short hs]
  ring

theorem continuousOn_power (X : Pt) :
    ContinuousOn (fun z => (R.disk z).power X) (Icc R.a R.g) :=
  fun _ hs => (R.hasDerivWithinAt_power X hs).continuousWithinAt

theorem power_strictAntiOn_of_projection (X : Pt) (hsub : Icc u v ⊆ Icc R.a R.g)
    (hproj : ∀ s ∈ Ioo u v, 0 < ⟪X - R.site .short s, normal s⟫_ℝ) :
    StrictAntiOn (fun z => (R.disk z).power X) (Icc u v) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..) ((R.continuousOn_power X).mono hsub)
    fun s hs => ?_
  have hm := hsub (interior_subset hs)
  have hd := (R.hasDerivWithinAt_power X hm).mono hsub
  rw [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
  rw [interior_Icc] at hs
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos zero_lt_two (R.rate_pos s hm)))
    (hproj s hs)

theorem power_strictMonoOn_of_projection (X : Pt) (hsub : Icc u v ⊆ Icc R.a R.g)
    (hproj : ∀ s ∈ Ioo u v, ⟪X - R.site .short s, normal s⟫_ℝ < 0) :
    StrictMonoOn (fun z => (R.disk z).power X) (Icc u v) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) ((R.continuousOn_power X).mono hsub)
    fun s hs => ?_
  have hm := hsub (interior_subset hs)
  have hd := (R.hasDerivWithinAt_power X hm).mono hsub
  rw [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
  rw [interior_Icc] at hs
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (mul_pos zero_lt_two (R.rate_pos s hm)))
    (hproj s hs)

variable (i : RunSite)

theorem power_strictAntiOn_before (hx : x ∈ Icc R.a R.g) :
    StrictAntiOn (fun s => (R.disk s).power (R.site i x)) (Icc R.a x) := by
  refine R.power_strictAntiOn_of_projection _ (Icc_subset_Icc le_rfl hx.2) fun s hs => ?_
  have hm : s ∈ Icc R.a R.g := ⟨hs.1.le, hs.2.le.trans hx.2⟩
  rw [inner_sub_left, sub_pos, ← R.projection_eq i hm]
  exact R.projection_strictMonoOn i hm hm hx hs.2

theorem power_strictMonoOn_after (hx : x ∈ Icc R.a R.g) :
    StrictMonoOn (fun s => (R.disk s).power (R.site i x)) (Icc x R.g) := by
  refine R.power_strictMonoOn_of_projection _ (Icc_subset_Icc hx.1 le_rfl) fun s hs => ?_
  have hm : s ∈ Icc R.a R.g := ⟨hx.1.trans hs.1.le, hs.2.le⟩
  rw [inner_sub_left, sub_neg, ← R.projection_eq i hm]
  exact R.projection_strictMonoOn i hm hx hm hs.1

theorem power_self (hx : x ∈ Icc R.a R.g) : (R.disk x).power (R.site i x) = 0 :=
  (Disk.power_eq_zero_iff ..).mpr (R.site_mem_circle i hx)

theorem power_pos_of_ne (hs : s ∈ Icc R.a R.g) (hx : x ∈ Icc R.a R.g) (hne : x ≠ s) :
    0 < (R.disk s).power (R.site i x) := by
  rw [← R.power_self i hx]
  rcases lt_or_gt_of_ne hne with h | h
  · exact R.power_strictMonoOn_after i hx (left_mem_Icc.mpr hx.2) ⟨h.le, hs.2⟩ h
  · exact R.power_strictAntiOn_before i hx ⟨hs.1, h.le⟩ (right_mem_Icc.mpr hx.1) h

theorem power_nonneg (hs : s ∈ Icc R.a R.g) (hx : x ∈ Icc R.a R.g) :
    0 ≤ (R.disk s).power (R.site i x) := by
  rcases eq_or_ne x s with rfl | h
  · exact (R.power_self i hx).ge
  · exact (R.power_pos_of_ne i hs hx h).le

theorem site_mem_closedDisk_iff (hs : s ∈ Icc R.a R.g) (hx : x ∈ Icc R.a R.g) :
    R.site i x ∈ (R.disk s).closedDisk ↔ x = s := by
  rw [← Disk.power_nonpos_iff]
  exact ⟨fun h => by_contra fun hne => (R.power_pos_of_ne i hs hx hne).not_ge h,
    by rintro rfl; exact (R.power_self i hx).le⟩

def sites : Set Pt := ⋃ i, R.site i '' Icc R.a R.g

theorem disjoint_openDisk_sites (hs : s ∈ Icc R.a R.g) :
    Disjoint (R.disk s).openDisk R.sites := by
  refine Set.disjoint_left.mpr fun X hX h => ?_
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp h
  exact (R.power_nonneg i hs hx).not_gt ((Disk.power_neg_iff ..).mpr hX)

theorem closedDisk_inter_sites (hs : s ∈ Icc R.a R.g) :
    (R.disk s).closedDisk ∩ R.sites = {R.site .short s, R.site .long s} := by
  ext X
  constructor
  · rintro ⟨hd, h⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp h
    obtain rfl := (R.site_mem_closedDisk_iff i hs hx).mp hd
    cases i <;> simp
  · have h (j : RunSite) : R.site j s ∈ (R.disk s).closedDisk ∩ R.sites :=
      ⟨(R.site_mem_closedDisk_iff j hs hs).mpr rfl, mem_iUnion.mpr ⟨j, s, hs, rfl⟩⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    · exact h .short
    · exact h .long

theorem time_eq_of_site_eq {i j : RunSite} (hx : x ∈ Icc R.a R.g) (hs : s ∈ Icc R.a R.g)
    (h : R.site i x = R.site j s) : x = s := by
  rw [← R.site_mem_closedDisk_iff i hs hx, h]
  exact (R.site_mem_closedDisk_iff j hs hs).mpr rfl

theorem site_injOn : InjOn (R.site i) (Icc R.a R.g) :=
  fun _ hx _ hs h => R.time_eq_of_site_eq hx hs h

theorem disjoint_site_images :
    Disjoint (R.site .short '' Icc R.a R.g) (R.site .long '' Icc R.a R.g) := by
  refine disjoint_image_image fun x hx s hs heq => ?_
  obtain rfl := R.time_eq_of_site_eq hx hs heq
  have ht : 0 < R.t x := lt_trans (by norm_num) (R.strip x hx).1
  have hd : 0 < dist (R.site .short x) (R.site .long x) := by
    rw [R.site_dist hx]
    exact mul_pos zero_lt_two (mul_pos (R.disk x).radius_pos ht)
  exact (dist_pos.mp hd) heq

end DelaunayChains.LabelExtension.PositiveRun
