module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.PullbackBounds
import Mathlib.Analysis.Calculus.Taylor

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set MeasureTheory

variable {b : ℕ} {p : Center} {y V : ℝ} {x : State} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}

theorem taylor_quotient_bound {F : ℝ → ℝ} {h d C : ℝ} (hh : 0 < h)
    (hc : ContDiffOn ℝ 2 F (Icc 0 h)) (hd : HasDerivAt F d 0)
    (h₂ : ∀ r ∈ Icc 0 h, ‖iteratedDerivWithin 2 F (Icc 0 h) r‖ ≤ C) :
    |h⁻¹ * (F h - F 0) - d| ≤ h * C := by
  have hd₀ : derivWithin F (Icc 0 h) 0 = d :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hh 0 (left_mem_Icc.mpr hh.le))
  have ht := taylor_mean_remainder_bound (n := 1) hc (right_mem_Icc.mpr hh.le) h₂
  rw [taylorWithinEval_succ F 0, taylor_within_zero_eval, iteratedDerivWithin_one, hd₀] at ht
  norm_num [Real.norm_eq_abs, smul_eq_mul] at ht
  have he : h⁻¹ * (F h - F 0) - d = h⁻¹ * (F h - (F 0 + h * d)) := by
    rw [← sub_sub, mul_sub h⁻¹ (F h - F 0), inv_mul_cancel_left₀ hh.ne']
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh]
  exact ht.trans_eq (by ring)

theorem pullback_quotient_error (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hy : |y| ≤ Y b) (hx : x ∈ enlargedBox b p) :
    |(stepSize x.1)⁻¹ * (J (stepSize x.1) x.2.1 * Ψ b p (inverseStep y x) - Ψ b p x) -
      firstVariation b p y x| ≤
    stepSize x.1 * (10 ^ 16 * (1 + Y b) ^ 2 * (10 ^ 6 * (η b)⁻¹ ^ 5 / M b)) := by
  obtain ⟨hc, h₂⟩ := pullback_bounds_on_Icc hb hp hy hx
  simpa only [inverseStep, J_zero, ℐ_zero, one_mul] using
    taylor_quotient_bound (stepSize_pos x.1) hc (hasDerivAt_pullback_zero b p y x) h₂

theorem volume_real_enlargedBox (b : ℕ) (p : Center) :
    volume.real (enlargedBox b p) = (M b + 2) * (4 * η b) ^ 3 := by
  have hσ : M b - 1 ≤ 2 * M b + 1 := by linarith only [M_pos b]
  have hξ (u : ℝ) : volume.real (Icc (u - 2 * η b) (u + 2 * η b)) = 4 * η b := by
    rw [Real.volume_real_Icc_of_le (by linarith only [η_pos b])]
    ring
  simp only [enlargedBox, State, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Icc_of_le hσ, hξ]
  ring

theorem volume_real_enlargedBox_le (hb : 32 ≤ b) (p : Center) :
    volume.real (enlargedBox b p) ≤ 4 * M b := by
  have he : 4 * η b ≤ 1 := by linarith only [η_lt_s hb, s_le_one b]
  have hη := η_pos b
  have hm := M_pos b
  rw [volume_real_enlargedBox]
  calc
    _ ≤ M b + 2 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) he)
    _ ≤ _ := by linarith only [M_gt hb, T_large hb]

theorem weighted_pullback_error (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) (hx : x ∈ enlargedBox b p) :
    |valueAt Q x * (stepSize x.1)⁻¹ *
        (J (stepSize x.1) x.2.1 * Ψ b p (inverseStep y x) - Ψ b p x) -
      valueAt Q x * firstVariation b p y x| ≤
    2 * 10 ^ 22 * (2 : ℝ) ^ (-M b) * (1 + Y b) ^ 2 * (η b)⁻¹ ^ 5 / M b := by
  have hv := enlargedBox_subset_valueBox hb hp hx
  have hQ : |valueAt Q x| ≤ 2 := hq.bound hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  have hη := η_pos b
  have hm := M_pos b
  rw [mul_assoc, ← mul_sub]
  calc
    _ ≤ 2 * ((2 : ℝ) ^ (-M b) *
        (10 ^ 16 * (1 + Y b) ^ 2 * (10 ^ 6 * (η b)⁻¹ ^ 5 / M b))) :=
      abs_mul_bound hQ ((pullback_quotient_error hb hp hy hx).trans
        (mul_le_mul_of_nonneg_right (log_margins hb hx.1).2 (by positivity)))
    _ = _ := by ring

theorem integral_abs_weighted_pullback_error_le (hq : CoreValueSpec b V Q)
    (hb : 32 ≤ b) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) :
    (∫ x in enlargedBox b p, |valueAt Q x * (stepSize x.1)⁻¹ *
        (J (stepSize x.1) x.2.1 * Ψ b p (inverseStep y x) - Ψ b p x) -
      valueAt Q x * firstVariation b p y x|) ≤
    8 * 10 ^ 22 * (2 : ℝ) ^ (-M b) * (1 + Y b) ^ 2 * (η b)⁻¹ ^ 5 := by
  let C := 2 * 10 ^ 22 * (2 : ℝ) ^ (-M b) * (1 + Y b) ^ 2 * (η b)⁻¹ ^ 5
  have hm := M_pos b
  have hC : 0 ≤ C := by
    have hη := η_pos b
    unfold C
    positivity
  calc
    _ ≤ ∫ _ in enlargedBox b p, C / M b :=
      setIntegral_mono_of_nonneg (fun _ _ => abs_nonneg _)
        (fun _ hx => weighted_pullback_error hq hb hp hy hx)
        (integrableOn_const (isCompact_enlargedBox b p).measure_lt_top.ne)
    _ = C / M b * volume.real (enlargedBox b p) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ C / M b * (4 * M b) :=
      mul_le_mul_of_nonneg_left (volume_real_enlargedBox_le hb p) (by positivity)
    _ = _ := by
      rw [mul_comm 4, ← mul_assoc, div_mul_cancel₀ _ hm.ne']
      unfold C
      ring

theorem abs_integral_density_difference_sub_firstVariation_le (hq : CoreValueSpec b V Q)
    (hb : 32 ≤ b) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) :
    |(∫ x in enlargedBox b p, valueAt Q x * (stepSize x.1)⁻¹ *
        (J (stepSize x.1) x.2.1 * Ψ b p (inverseStep y x) - Ψ b p x)) -
      (∫ x, valueAt Q x * firstVariation b p y x)| ≤
    8 * 10 ^ 22 * (2 : ℝ) ^ (-M b) * (1 + Y b) ^ 2 * (η b)⁻¹ ^ 5 := by
  rw [integral_mul_firstVariation_eq_setIntegral (Ψ_support.trans testBox_subset_enlargedBox)
      y (valueAt Q),
    ← integral_sub (integrableOn_density_difference hq hb hp y)
      (integrable_valueAt_mul_firstVariation hq hb hp y).integrableOn]
  exact abs_integral_le_integral_abs.trans (integral_abs_weighted_pullback_error_le hq hb hp hy)

theorem integral_firstVariation_le_travelBound_add (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) :
    (∫ x, valueAt Q x * firstVariation b p y x) ≤
      (∫ x : State, (V * travelBound y x.1 x.2.1 x.2.2.2 + 4 * Real.exp x.1 / H₀ b) * Ψ b p x) +
        8 * 10 ^ 22 * (2 : ℝ) ^ (-M b) * (1 + Y b) ^ 2 * (η b)⁻¹ ^ 5 := by
  have h := abs_integral_density_difference_sub_firstVariation_le hq hb hp hy
  rw [abs_sub_comm] at h
  exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)).trans
    (add_le_add (integral_density_difference_le hq hb hp hy) le_rfl)

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
