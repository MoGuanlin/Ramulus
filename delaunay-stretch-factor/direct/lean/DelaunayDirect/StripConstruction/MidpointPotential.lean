import DelaunayDirect.StripConstruction.BlockPotential
import DelaunayDirect.StripConstruction.PairSchedule

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set DirectModel

namespace PairControl

variable {μ v : ℝ} {V : ℝ → ℝ}

theorem dAt_zero (hs : sin v ≠ 0) : dAt v 0 = 1 := by simp [dAt, hs]

theorem lAt_zero (v : ℝ) : lAt v 0 = 0 := by simp [lAt]

theorem drop_zero (C : ℝ) (V : ℝ → ℝ) (μ : ℝ) (hs : sin v ≠ 0) :
    drop C V μ v 0 = 0 := by simp [drop, dAt_zero hs, lAt_zero]

theorem hasDerivAt_dAt (hs : sin v ≠ 0) : HasDerivAt (dAt v) (-2 / sin v) 0 := by
  have h := hasDerivAt_sin 0
  refine ((h.const_sub (sin v)).fun_div (h.const_add (sin v)) (by simpa using hs)).congr_deriv ?_
  simp only [sin_zero, cos_zero, sub_zero, add_zero]
  field_simp
  ring

theorem hasDerivAt_lAt (hv : v ∈ Ioo 0 (π / 2)) :
    HasDerivAt (lAt v) (tan (v / 2) / cos v) 0 := by
  have hπ : v < π := hv.2.trans (half_lt_self pi_pos)
  have hs := sin_pos_of_pos_of_lt_pi hv.1 hπ
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [hv.1, pi_pos], hv.2⟩
  have h := hasDerivAt_sin 0
  have hg := ((hasDerivAt_cos 0).div_const (cos v)).sub_const 1
  refine ((h.fun_mul hg).fun_div (h.const_add (sin v)) (by simpa using hs.ne')).congr_deriv ?_
  simp only [sin_zero, cos_zero, add_zero, zero_mul, one_mul, sub_zero]
  field_simp
  linarith only [sin_mul_tan_half hv.1 hπ]

def linearCoeff (C : ℝ) (V : ℝ → ℝ) (μ v : ℝ) : ℝ :=
  tan (v / 2) * (1 + C * cos (μ + v)) / cos v + 2 * deriv V μ - 2 * V μ / sin v

theorem linearCoeff_eq_zero {C : ℝ} (h : HasDerivAt V (odeObj C μ (V μ) v) μ) :
    linearCoeff C V μ v = 0 := by
  rw [linearCoeff, h.deriv, odeObj]
  ring

theorem hasDerivAt_drop (C : ℝ) (hV : DifferentiableAt ℝ V μ) (hv : v ∈ Ioo 0 (π / 2)) :
    HasDerivAt (drop C V μ v) (-linearCoeff C V μ v) 0 := by
  have hs := (sin_pos_of_pos_of_lt_pi hv.1 (hv.2.trans (half_lt_self pi_pos))).ne'
  have hm := HasDerivAt.comp_const_sub μ 0 (show HasDerivAt V (deriv V μ) (μ - 0) by
    simpa using hV.hasDerivAt)
  have hp := HasDerivAt.comp_const_add μ 0 (show HasDerivAt V (deriv V μ) (μ + 0) by
    simpa using hV.hasDerivAt)
  refine ((hm.fun_sub ((hasDerivAt_dAt hs).fun_mul hp)).fun_sub
    ((hasDerivAt_lAt hv).mul_const (1 + C * cos (μ + v)))).congr_deriv ?_
  rw [add_zero, dAt_zero hs, linearCoeff]
  ring

theorem drop_eq_remainders {C : ℝ} (hc : linearCoeff C V μ v = 0) (t : ℝ) :
    drop C V μ v t =
      (V (μ - t) - (V μ - t * deriv V μ)) -
      dAt v t * (V (μ + t) - (V μ + t * deriv V μ)) +
      (1 - 2 * t / sin v - dAt v t) * V μ + (1 - dAt v t) * t * deriv V μ -
      (lAt v t - t * tan (v / 2) / cos v) * (1 + C * cos (μ + v)) := by
  unfold drop
  unfold linearCoeff at hc
  linear_combination -t * hc

end PairControl

namespace PairSchedule

variable {n : ℕ} (M : MatchingRootBounds) (s : PairSchedule (GroupProfile.ofMatch M) n) (i : Fin n)

theorem midpoint_cancel :
    PairControl.linearCoeff M.C_circ (M.V_fam M.C_circ) (s.μ i) (s.q i).v = 0 :=
  PairControl.linearCoeff_eq_zero (s.hasDerivAt_midpoint M i)

theorem hasDerivAt_drop_zero :
    HasDerivAt (PairControl.drop M.C_circ (M.V_fam M.C_circ) (s.μ i) (s.q i).v) 0 0 := by
  have hv : (s.q i).v ∈ Ioo 0 (π / 2) := ⟨(s.q i).ht.trans (s.q i).htv, (s.q i).hv⟩
  have hd := PairControl.hasDerivAt_drop M.C_circ
    (s.hasDerivAt_midpoint M i).differentiableAt hv
  rwa [s.midpoint_cancel M i, neg_zero] at hd

end PairSchedule
end DelaunayDirect.StripConstruction
