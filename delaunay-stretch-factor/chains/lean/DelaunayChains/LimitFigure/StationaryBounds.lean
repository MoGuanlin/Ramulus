import DelaunayChains.LimitFigure.FanEndpointBounds
import DelaunayChains.LimitFigure.SwitchSensitivity
import DelaunayChains.LimitFigure.NumericAux

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

theorem mem_boxI_of_near {C : ℝ} (h : |C - c0_center| ≤ 1 / 10 ^ 13) : C ∈ boxI := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith

theorem c0_center_mem_boxI : c0_center ∈ boxI := mem_boxI_of_near (by norm_num)

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem w_q_bounds : w_q fig p.q ∈ Ico (0 : ℝ) (55 / 100) := by
  have hq := q_mem_quadrant p.hB
  have hc : 0 < cos p.q := cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hq.1, hq.2⟩
  have hd := (switch_denominators_pos fig hq).1
  refine ⟨div_nonneg (sub_nonneg.mpr (cos_le_one _)) hd.le, (div_lt_iff₀ hd).mpr ?_⟩
  change 1 - cos p.q < 55 / 100 * (1 + cos p.w)
  linarith only [hc, p.cos_w_bounds.1]

theorem abs_j_q_le : |j_q fig p.q| ≤ 1 := by
  obtain ⟨hl, hu⟩ := p.w_q_bounds
  rw [j_q, abs_le]
  constructor <;> linarith only [hl, hu]

theorem abs_rho_q_lt : |rho_q fig p.q| < 1 := by
  obtain ⟨hr, hr'⟩ := fig.hstrip_rho _ p.hB
  obtain ⟨hl, hu⟩ := p.w_q_bounds
  rw [rho_q, abs_div, abs_of_pos p.sin_q_pos, div_lt_iff₀ p.sin_q_pos, one_mul]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_pos hr]
  have hw := mul_le_of_le_one_left hl (abs_cos_le_one (fig.wfun p.q))
  have hq := mul_le_of_le_one_right hr.le (abs_cos_le_one p.q)
  linarith only [hw, hu, hq, hr', p.sin_q_bounds.1]

end RunTemplates

theorem StationaryBoxChecks.quadratic_gt {a b c : ℝ}
    (B : StationaryBoxChecks a b c) (ha : 0 < a - 3 / 1000) {v : ℝ × ℝ} (hv : v ≠ 0) :
    3 / 1000 * (v.1 ^ 2 + v.2 ^ 2) < a * v.1 ^ 2 + 2 * b * v.1 * v.2 + c * v.2 ^ 2 := by
  rw [← sub_pos, ← mul_pos_iff_of_pos_left ha]
  have he : (a - 3 / 1000) * (a * v.1 ^ 2 + 2 * b * v.1 * v.2 + c * v.2 ^ 2 -
      3 / 1000 * (v.1 ^ 2 + v.2 ^ 2)) =
      ((a - 3 / 1000) * v.1 + b * v.2) ^ 2 +
        ((a - 3 / 1000) * (c - 3 / 1000) - b ^ 2) * v.2 ^ 2 := by ring
  rw [he]
  by_cases h : v.2 = 0
  · have h₁ : v.1 ≠ 0 := fun h₁ => hv (Prod.ext h₁ h)
    rw [h, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' h₁)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos B.second_minor (sq_pos_of_ne_zero h))

end

end DelaunayChains.LimitFigure
