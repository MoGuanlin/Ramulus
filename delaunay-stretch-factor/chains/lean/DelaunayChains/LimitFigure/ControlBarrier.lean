import DelaunayChains.ODEModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.Linarith

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

def controlBarrier (y : ℝ) : ℝ := 634 / 1000 - 66 / 100 * y + 12 / 100 * y ^ 2

namespace controlBarrier

def rate (y : ℝ) : ℝ := 66 / 100 - 24 / 100 * y

theorem hasDerivAt_sub (j x : ℝ) :
    HasDerivAt (fun s => controlBarrier (s - j)) (-rate (x - j)) x := by
  have hd := (hasDerivAt_id' x).sub_const j
  refine (((hd.const_mul (66 / 100)).const_sub (634 / 1000)).add
    ((hd.pow 2).const_mul (12 / 100))).congr_deriv ?_
  unfold rate
  ring

theorem end_lt {y : ℝ} (hy : y ∈ Ioo (1149 / 10000) (1151 / 10000)) :
    controlBarrier y < 56 / 100 := by
  unfold controlBarrier
  have hp : 0 ≤ y := le_trans (by norm_num) hy.1.le
  linarith only [hy.1, pow_le_pow_left₀ hp hy.2.le 2]

private def upperA (z : ℝ) : ℝ := 15935 / 10000 * (1 - z ^ 2 / 2 + z ^ 4 / 24)
private def upperB (z : ℝ) : ℝ := -(159349 / 100000 * (z - z ^ 3 / 6))

private theorem coeff_le {C x z : ℝ} (hC : C ∈ boxI) (hz : 0 ≤ z)
    (hzx : z ≤ -x) (hx : -x ≤ 1) :
    A_coef C x ≤ upperA z ∧ B_coef C x ≤ upperB z := by
  have h : C ∈ Ioo (159349 / 100000) (15935 / 10000) :=
    Icc_subset_Ioo (by norm_num [c0_center]) (by norm_num [c0_center]) hC
  have hxπ := hx.trans one_le_pi_div_two
  have hx' := hx.trans (one_le_two.trans two_le_pi)
  have hz' := (neg_nonpos.mpr pi_div_two_pos.le).trans hz
  have hc := (cos_le_cos_of_nonneg_of_le_pi hz hx' hzx).trans
    (cos_le_one_sub_sq_div_two_add_pow_four z)
  have hs := (sin_ge_sub_cube hz).trans (sin_le_sin_of_le_of_le_pi_div_two hz' hxπ hzx)
  constructor
  · rw [A_coef, ← cos_neg x]
    exact mul_le_mul h.2.le hc (cos_nonneg_of_mem_Icc ⟨hz'.trans hzx, hxπ⟩) (by norm_num)
  · rw [B_coef, ← neg_neg (sin x), ← sin_neg, mul_neg]
    exact neg_le_neg (mul_le_mul_of_nonneg h.1.le hs (by norm_num)
      (sin_nonneg_of_nonneg_of_le_pi (hz.trans hzx) hx'))

private theorem margin {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (116 / 1000)) :
    let t := controlBarrier y
    let l := rate y
    let z := 3989 / 10000 - y
    16 / 10000 < (1 - t ^ 2) * ((1 + l) * (1 - upperB z) - upperA z * t) -
      3 * l * t * (upperA z - t) := by
  have hu (n : ℕ) := pow_le_pow_left₀ hy.1 hy.2 n
  have hl (n : ℕ) := pow_nonneg hy.1 n
  dsimp only [controlBarrier, rate, upperA, upperB]
  ring_nf
  linarith only [hy.2, hl 2, hu 3, hu 4, hl 5, hl 6, hu 7, hl 8, hu 9, hl 10]

private theorem velocity_lt {C x t l a b : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hQ : Q_poly C x t < 0) (hl : 0 ≤ l) (ha : A_coef C x ≤ a) (hb : B_coef C x ≤ b)
    (hm : 16 / 10000 < (1 - t ^ 2) * ((1 + l) * (1 - b) - a * t) - 3 * l * t * (a - t)) :
    odeRHS C x t < -l := by
  have hc : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le)
  have h₁ := mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub_left hb 1) (add_nonneg zero_le_one hl))
      (mul_le_mul_of_nonneg_right ha ht.1.le)) hc
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right ha t)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hl) ht.1.le)
  rw [odeRHS, div_lt_iff_of_neg hQ]
  unfold Q_poly
  linarith only [hm, h₁, h₂]

theorem odeRHS_lt {C x t y : ℝ} (hC : C ∈ boxI) (hy : y ∈ Icc (0 : ℝ) (116 / 1000))
    (hzx : 3989 / 10000 - y ≤ -x) (hx : -x ≤ 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hQ : Q_poly C x t < 0) (he : t = controlBarrier y) :
    odeRHS C x t < -rate y := by
  obtain ⟨ha, hb⟩ := coeff_le hC (by linarith only [hy.2]) hzx hx
  refine velocity_lt ht hQ ?_ ha hb ?_
  · unfold rate
    linarith only [hy.2]
  · rw [he]
    exact margin hy

end controlBarrier

end

end DelaunayChains.LimitFigure
