import DelaunayChains.SignedPotential.Minimizer
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv

namespace DelaunayChains.SignedPotential

open ODEModel Set Filter
open scoped Topology

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S) {u v : ℝ}

theorem R_dual_slope_bounds (hu : u ∈ heightRange S) (hv : v ∈ heightRange S) (huv : u < v) :
    slope (S.R_dual B.b_zero) u v ∈
      Icc (-B_coef S.C (minAngle B v)) (-B_coef S.C (minAngle B u)) := by
  rw [slope_def_field, mem_Icc, le_div_iff₀ (sub_pos.mpr huv), div_le_iff₀ (sub_pos.mpr huv)]
  constructor
  · rw [R_dual_eq B hv]
    linarith only [R_dual_le B hu (minAngle_mem B hv)]
  · rw [R_dual_eq B hu]
    linarith only [R_dual_le B hv (minAngle_mem B hu)]

theorem continuousOn_B_minAngle :
    ContinuousOn (fun u => B_coef S.C (minAngle B u)) (heightRange S) := by
  have hc : Continuous (B_coef S.C) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_B S.C x).continuousAt
  exact hc.comp_continuousOn (continuousOn_minAngle B)

theorem hasDerivWithinAt_R_dual (hu : u ∈ heightRange S) :
    HasDerivWithinAt (S.R_dual B.b_zero) (-B_coef S.C (minAngle B u)) (heightRange S) u := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hp : Tendsto (fun v => -B_coef S.C (minAngle B v)) (𝓝[heightRange S \ {u}] u)
      (𝓝 (-B_coef S.C (minAngle B u))) :=
    ((continuousOn_B_minAngle B).neg u hu).mono sdiff_subset
  refine (hp.uIcc tendsto_const_nhds).of_smallSets ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  rcases lt_or_gt_of_ne (show v ≠ u from hv.2) with h | h
  · rw [slope_comm]
    exact Icc_subset_uIcc' (R_dual_slope_bounds B hv.1 hu h)
  exact Icc_subset_uIcc (R_dual_slope_bounds B hu hv.1 h)

theorem hasDerivWithinAt_D_dual (hu : u ∈ heightRange S) :
    HasDerivWithinAt (S.D_dual B.b_zero) (-1 - B_coef S.C (minAngle B u)) (heightRange S) u :=
  ((hasDerivWithinAt_R_dual B hu).fun_sub (hasDerivWithinAt_id u _)).congr_deriv (by ring)

theorem hasDerivWithinAt_R_dual_unit (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (S.R_dual B.b_zero) (-B_coef S.C (minAngle B u)) (Icc 0 1) u :=
  (hasDerivWithinAt_R_dual B (unit_subset_heightRange S hu)).mono (unit_subset_heightRange S)

theorem hasDerivWithinAt_D_dual_unit (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (S.D_dual B.b_zero) (-1 - B_coef S.C (minAngle B u)) (Icc 0 1) u :=
  (hasDerivWithinAt_D_dual B (unit_subset_heightRange S hu)).mono (unit_subset_heightRange S)

theorem contDiffOn_R_dual : ContDiffOn ℝ 1 (S.R_dual B.b_zero) (heightRange S) := by
  have hd : UniqueDiffOn ℝ (heightRange S) :=
    uniqueDiffOn_Icc (zero_lt_one.trans (correctedSlope_right S))
  refine (contDiffOn_one_iff_derivWithin hd).mpr ⟨fun _ hu =>
    (hasDerivWithinAt_R_dual B hu).differentiableWithinAt, ?_⟩
  exact (continuousOn_B_minAngle B).neg.congr fun u hu =>
    (hasDerivWithinAt_R_dual B hu).derivWithin (hd u hu)

theorem contDiffOn_D_dual : ContDiffOn ℝ 1 (S.D_dual B.b_zero) (heightRange S) :=
  (contDiffOn_R_dual B).sub contDiffOn_id

theorem continuousOn_R_dual : ContinuousOn (S.R_dual B.b_zero) (heightRange S) :=
  (contDiffOn_R_dual B).continuousOn

theorem continuousOn_D_dual : ContinuousOn (S.D_dual B.b_zero) (heightRange S) :=
  (contDiffOn_D_dual B).continuousOn

theorem antitoneOn_D_slope :
    AntitoneOn (fun u => -1 - B_coef S.C (minAngle B u)) (heightRange S) := by
  intro u hu v hv h
  exact sub_le_sub_left ((strictMonoOn_B S).monotoneOn (angle_subset B (minAngle_mem B hu))
    (angle_subset B (minAngle_mem B hv)) (monotoneOn_minAngle B hu hv h)) _

theorem concaveOn_D_dual : ConcaveOn ℝ (heightRange S) (S.D_dual B.b_zero) := by
  have hd := fun u (hu : u ∈ interior (heightRange S)) =>
    (hasDerivWithinAt_D_dual B (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)
  exact AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) (continuousOn_D_dual B)
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (((antitoneOn_D_slope B).mono interior_subset).congr fun u hu => (hd u hu).deriv.symm)

theorem minAngle_zero : minAngle B 0 = B.b_zero :=
  (minAngle_eq_b_iff B (unit_subset_heightRange S (left_mem_Icc.mpr zero_le_one))).mpr
    (correctedSlope_b_zero B).1.le

theorem R_dual_zero : S.R_dual B.b_zero 0 = 0 := by
  rw [R_dual_eq B (unit_subset_heightRange S (left_mem_Icc.mpr zero_le_one)),
    minAngle_zero B, B.hb_zero, zero_mul, sub_zero]

theorem D_dual_zero : S.D_dual B.b_zero 0 = 0 := by
  rw [ShootingBounds.D_dual, R_dual_zero B, sub_zero]

theorem D_dual_one_gt : 1 / 250 < S.D_dual B.b_zero 1 := by
  have h := unit_subset_heightRange S (right_mem_Icc.mpr zero_le_one)
  rw [ShootingBounds.D_dual, R_dual_eq B h, one_mul, sub_right_comm]
  exact Z_gt S (angle_subset B (minAngle_mem B h))

theorem R_dual_one_gt : 1 < S.R_dual B.b_zero 1 :=
  sub_pos.mp (lt_trans (by norm_num) (D_dual_one_gt B))

theorem D_dual_nonneg (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ S.D_dual B.b_zero u := by
  have h := (concaveOn_D_dual B).2
    (unit_subset_heightRange S (left_mem_Icc.mpr zero_le_one))
    (unit_subset_heightRange S (right_mem_Icc.mpr zero_le_one))
    (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  simp only [smul_eq_mul, D_dual_zero B, mul_zero, zero_add, mul_one] at h
  exact (mul_nonneg hu.1 (le_trans (by norm_num) (D_dual_one_gt B).le)).trans h

end

end DelaunayChains.SignedPotential
