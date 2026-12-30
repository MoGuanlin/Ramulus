module

public import DelaunayChains.LabelExtension.RunCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set
open scoped InnerProductSpace

theorem power_pos_of_left {D : Disk} {X : Pt} (hl : x X < x D.center - D.radius) :
    0 < D.power X := by
  have hd : dist (x D.center) (x X) ≤ dist D.center X := PiLp.dist_apply_le _ _ 0
  rw [Real.dist_eq, dist_comm] at hd
  rw [Disk.power, sub_pos, sq_lt_sq₀ D.radius_pos.le dist_nonneg]
  exact lt_of_lt_of_le (by linarith only [hl]) ((le_abs_self _).trans hd)

theorem PositiveRun.short_backward_projection_pos (R : PositiveRun) {t : ℝ} {V : Pt}
    (ht : t ∈ Ico R.a R.g)
    (hp : ∀ w ∈ Icc R.a R.g, 0 < ⟪tangent (w + arcsin (R.t w)), V⟫_ℝ) :
    0 < ⟪R.site .short t - R.site .short R.g, V⟫_ℝ := by
  let F (w : ℝ) := ⟪R.site .short t - R.site .short w, V⟫_ℝ
  let v (w : ℝ) := ⟪-RunSite.short.velocity w (arcsin (R.t w)) (R.disk w).radius, V⟫_ℝ
  have hsub : Icc t R.g ⊆ Icc R.a R.g := Icc_subset_Icc ht.1 le_rfl
  have hd (w : ℝ) (hw : w ∈ Icc t R.g) : HasDerivWithinAt F (v w) (Icc t R.g) w := by
    have hA := ((R.site_deriv .short w (hsub hw)).mono hsub).const_sub (R.site .short t)
    simpa only [inner_zero_right, zero_add] using
      hA.inner ℝ (hasDerivWithinAt_const w (Icc t R.g) V)
  have hc : ContinuousOn F (Icc t R.g) := fun w hw => (hd w hw).continuousWithinAt
  have hd' (w : ℝ) (hw : w ∈ Ioo t R.g) : HasDerivAt F (v w) w :=
    (hd w (Ioo_subset_Icc_self hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
  have hv (w : ℝ) (hw : w ∈ Ioo t R.g) : 0 < v w := by
    have hm := hsub (Ioo_subset_Icc_self hw)
    dsimp only [v, RunSite.velocity]
    rw [inner_neg_left, real_inner_smul_left, inner_neg_left, mul_neg, neg_neg]
    exact mul_pos (R.speeds_pos hm).1 (hp w hm)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg hc hd' (fun w hw => (hv w hw).le))
  have h := intervalIntegral.intervalIntegral_pos_of_pos_on hi hv ht.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le hc hd' hi] at h
  simpa only [F, sub_self, inner_zero_left, sub_zero] using h

theorem power_lt_of_inner_pos {D : Disk} {X V : Pt}
    (hp : 0 < ⟪X - V, V - D.center⟫_ℝ) : D.power V < D.power X := by
  rw [Disk.power, Disk.power, sub_lt_sub_iff_right, dist_eq_norm, dist_eq_norm,
    ← sub_add_sub_cancel X V D.center, norm_add_sq_real]
  linarith only [hp, sq_nonneg ‖X - V‖]

namespace Switch

theorem start_x_lt_of_angle {θ : ℝ} (hlo : 996 / 1000 < -θ) (hhi : -θ ≤ π / 2) :
    x (normal θ) < 544 / 1000 := by
  change cos θ < _
  rw [← cos_neg]
  refine (cos_lt_cos_of_nonneg_of_le_pi_div_two (by norm_num) hhi hlo).trans_le ?_
  refine (cos_le_sum _ (n := 5) (by decide)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem first_quadrant_polar {z : Pt} (hx : 0 < x z) (hy : 0 < y z) :
    ∃ φ ∈ Ioo 0 (π / 2), ∃ r : ℝ, 0 < r ∧ z = r • normal φ := by
  let φ := arctan (y z / x z)
  have hc : 0 < cos φ := cos_arctan_pos _
  refine ⟨φ, ⟨arctan_pos.mpr (div_pos hy hx), arctan_lt_pi_div_two _⟩,
    x z / cos φ, div_pos hx hc, ?_⟩
  ext k
  fin_cases k
  · change x z = x z / cos φ * cos φ
    rw [div_mul_cancel₀ _ hc.ne']
  · change y z = x z / cos φ * sin φ
    rw [div_mul_eq_mul_div, mul_div_assoc, ← tan_eq_sin_div_cos,
      show tan φ = y z / x z from tan_arctan _, mul_div_cancel₀ _ hx.ne']

theorem dist_normal_lt {z : Pt} {θ β : ℝ} (hx : 0 < x z) (hy : 0 < y z)
    (hdet : 0 < ⟪tangent β, z⟫_ℝ) (hβ : β ∈ Ioo 0 (π / 2))
    (hθ : θ ∈ Ioo (-(π / 2)) β) : dist (normal β) z < dist (normal θ) z := by
  obtain ⟨φ, hφ, r, hr, rfl⟩ := first_quadrant_polar hx hy
  rw [real_inner_smul_right, inner_tangent_normal] at hdet
  have hpos : 0 < φ - β := by
    by_contra! hle
    exact (pos_of_mul_pos_right hdet hr.le).not_ge
      (sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith only [hφ.1, hβ.2, pi_pos]))
  have hπ : φ - θ < π := by linarith only [hφ.2, hθ.1]
  have hc := cos_lt_cos_of_nonneg_of_le_pi hpos.le hπ.le (sub_lt_sub_left hθ.2 φ)
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
    norm_sub_sq_real, norm_sub_sq_real, norm_normal, norm_normal,
    real_inner_smul_right, real_inner_smul_right, inner_normal_normal, inner_normal_normal,
    ← cos_neg (β - φ), ← cos_neg (θ - φ), neg_sub, neg_sub]
  linarith only [mul_lt_mul_of_pos_left hc hr]

end Switch
end DelaunayChains.LabelExtension
