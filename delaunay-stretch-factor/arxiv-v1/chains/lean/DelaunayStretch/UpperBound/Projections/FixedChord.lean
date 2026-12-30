module

public import DelaunayStretch.UpperBound.MarkReduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction.FixedChord
open Filter Real Set
open scoped ContDiff Topology

def rail (h y w : ℝ) : ℝ := 2 * h * WedgeCurvature.chord (y / h) w

def radicand (x w : ℝ) : ℝ := 1 + x ^ 2 - 2 * x * cos w

def radius (h y w : ℝ) : ℝ := h * √(radicand (y / h) w) / sin w

def k (x w : ℝ) : ℝ := x * sin w / radicand x w - cot w

def κ (h y w : ℝ) : ℝ := deriv (deriv (rail h y)) w / deriv (rail h y) w

variable {h y x w : ℝ}

theorem rail_eq (h y w : ℝ) : rail h y w = 2 * radius h y w * w := by
  unfold rail WedgeCurvature.chord radius radicand
  ring

private theorem radicand_pos (x : ℝ) (hw : w ∈ Ioo 0 π) : 0 < radicand x w := by
  rw [radicand, WedgeCurvature.radicand_eq]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (sin_pos_of_mem_Ioo hw))

theorem radius_pos (hh : 0 < h) (hw : w ∈ Ioo 0 π) (y : ℝ) : 0 < radius h y w :=
  div_pos (mul_pos hh (sqrt_pos.mpr (radicand_pos _ hw))) (sin_pos_of_mem_Ioo hw)

theorem contDiffAt_radius (h y : ℝ) (hw : w ∈ Ioo 0 π) : ContDiffAt ℝ ω (radius h y) w := by
  have hd : ContDiffAt ℝ ω (radicand (y / h)) w := by unfold radicand; fun_prop
  exact (contDiffAt_const.mul (hd.sqrt (radicand_pos _ hw).ne')).div
    contDiff_sin.contDiffAt (sin_pos_of_mem_Ioo hw).ne'

theorem contDiffAt_rail (h y : ℝ) (hw : w ∈ Ioo 0 π) : ContDiffAt ℝ ω (rail h y) w := by
  rw [show rail h y = fun t => 2 * radius h y t * t from funext (rail_eq h y)]
  exact (contDiffAt_const.mul (contDiffAt_radius h y hw)).mul contDiffAt_id

private theorem hasDerivAt_radicand (x w : ℝ) : HasDerivAt (radicand x) (2 * x * sin w) w := by
  refine (((hasDerivAt_cos w).const_mul (2 * x)).const_sub (1 + x ^ 2)).congr_deriv ?_
  ring

theorem hasDerivAt_radius (h y : ℝ) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (radius h y) (radius h y w * k (y / h) w) w := by
  have hs := sin_pos_of_mem_Ioo hw
  have hd := radicand_pos (y / h) hw
  have hd' := sqrt_pos.mpr hd
  have hr := (hasDerivAt_radicand (y / h) w).sqrt hd.ne'
  refine ((hr.const_mul h).fun_div (hasDerivAt_sin w) hs.ne').congr_deriv ?_
  rw [radius, k, cot_eq_cos_div_sin]
  generalize y / h = x at hd hd' ⊢
  field_simp
  rw [sq_sqrt hd.le]
  ring

theorem hasDerivAt_k (x : ℝ) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (k x) (1 - 3 * k x w * cot w - 2 * k x w ^ 2) w := by
  have hs := sin_pos_of_mem_Ioo hw
  have hd := radicand_pos x hw
  have hq := ((hasDerivAt_sin w).const_mul x).fun_div (hasDerivAt_radicand x w) hd.ne'
  have hc := (hasDerivAt_cos w).fun_div (hasDerivAt_sin w) hs.ne'
  unfold k
  simp only [cot_eq_cos_div_sin]
  refine (hq.fun_sub hc).congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_rail (h y : ℝ) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (rail h y) (2 * radius h y w * (1 + w * k (y / h) w)) w := by
  rw [show rail h y = fun t => 2 * radius h y t * t from funext (rail_eq h y)]
  refine (((hasDerivAt_radius h y hw).const_mul 2).fun_mul (hasDerivAt_id' w)).congr_deriv ?_
  ring

theorem hasDerivAt_deriv_rail (h y : ℝ) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (deriv (rail h y))
      (2 * radius h y w * (2 * k (y / h) w +
        w * (1 - 3 * k (y / h) w * cot w - k (y / h) w ^ 2))) w := by
  have hd := ((hasDerivAt_id' w).fun_mul (hasDerivAt_k (y / h) hw)).const_add 1
  have hv := ((hasDerivAt_radius h y hw).const_mul 2).fun_mul hd
  refine (hv.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [isOpen_Ioo.mem_nhds hw] with t ht
    exact (hasDerivAt_rail h y ht).deriv

private theorem pos_from_zero (hw : w ∈ Ioo 0 π) (f : ℝ → ℝ)
    (hf : Continuous f) (h0 : f 0 = 0) (hd : ∀ t ∈ Ioo 0 π, 0 < deriv f t) : 0 < f w := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 π) hf.continuousOn
    (by rw [interior_Icc]; exact hd)
  rw [← h0]
  exact hm (left_mem_Icc.mpr pi_pos.le) (Ioo_subset_Icc_self hw) hw.1

private theorem sin_gap (hw : w ∈ Ioo 0 π) : 0 < sin w - w * cos w := by
  refine pos_from_zero hw (fun t => sin t - t * cos t) (by fun_prop) (by simp) ?_
  intro t ht
  rw [((hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (hasDerivAt_cos t))).deriv]
  linarith only [mul_pos ht.1 (sin_pos_of_mem_Ioo ht)]

private def K (w : ℝ) := 1 - w * cot w

private theorem K_pos (hw : w ∈ Ioo 0 π) : 0 < K w := by
  rw [K, cot_eq_cos_div_sin, ← mul_div_assoc, sub_pos, div_lt_iff₀ (sin_pos_of_mem_Ioo hw),
    one_mul]
  exact sub_pos.mp (sin_gap hw)

theorem neg_cot_lt_k (hx : 0 < x) (hw : w ∈ Ioo 0 π) : -cot w < k x w := by
  rw [k, lt_sub_iff_add_lt, neg_add_cancel]
  exact div_pos (mul_pos hx (sin_pos_of_mem_Ioo hw)) (radicand_pos _ hw)

private theorem J_pos (hx : 0 < x) (hw : w ∈ Ioo 0 π) : 0 < 1 + w * k x w := by
  have h := K_pos hw
  unfold K at h
  linarith only [h, mul_lt_mul_of_pos_left (neg_cot_lt_k hx hw) hw.1]

theorem deriv_rail_pos (hh : 0 < h) (hy : 0 < y) (hw : w ∈ Ioo 0 π) :
    0 < deriv (rail h y) w := by
  rw [(hasDerivAt_rail h y hw).deriv]
  exact mul_pos (mul_pos two_pos (radius_pos hh hw y)) (J_pos (div_pos hy hh) hw)

theorem κ_add_k (hh : 0 < h) (hy : 0 < y) (hw : w ∈ Ioo 0 π) :
    κ h y w + k (y / h) w =
      (w + 3 * (1 - w * cot w) * k (y / h) w) / (1 + w * k (y / h) w) := by
  have hr := radius_pos hh hw y
  have hj := J_pos (div_pos hy hh) hw
  rw [κ, (hasDerivAt_deriv_rail h y hw).deriv, (hasDerivAt_rail h y hw).deriv]
  rw [mul_div_mul_left _ _ (mul_pos two_pos hr).ne', eq_div_iff hj.ne', add_mul,
    div_mul_cancel₀ _ hj.ne']
  ring

private theorem cubic_gap (hw : w ∈ Ioo 0 π) :
    0 < 3 * (sin w - w * cos w) - w ^ 2 * sin w := by
  refine pos_from_zero hw (fun t => 3 * (sin t - t * cos t) - t ^ 2 * sin t)
    (by fun_prop) (by simp) ?_
  intro t ht
  have hd := (hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (hasDerivAt_cos t))
  rw [((hd.const_mul 3).fun_sub ((hasDerivAt_pow 2 t).fun_mul (hasDerivAt_sin t))).deriv]
  norm_num
  linarith only [mul_pos ht.1 (sin_gap ht)]

private theorem sq_lt_three_K (hw : w ∈ Ioo 0 π) : w ^ 2 < 3 * K w := by
  rw [K, cot_eq_cos_div_sin]
  have hs := sin_pos_of_mem_Ioo hw
  field_simp
  linarith only [cubic_gap hw]

private theorem endpoint_gap (hw : w ∈ Ioo 0 π) :
    0 < w * (1 + 14 * cos w ^ 2) + (4 * w ^ 2 - 15) * sin w * cos w := by
  refine pos_from_zero hw (fun t => t * (1 + 14 * cos t ^ 2) + (4 * t ^ 2 - 15) * sin t * cos t)
    (by fun_prop) (by simp) ?_
  intro t ht
  have hl := (hasDerivAt_id' t).fun_mul ((((hasDerivAt_cos t).fun_pow 2).const_mul 14).const_add 1)
  have hr := ((((hasDerivAt_pow 2 t).const_mul 4).sub_const 15).fun_mul
    (hasDerivAt_sin t)).fun_mul (hasDerivAt_cos t)
  rw [(hl.fun_add hr).deriv]
  norm_num
  linarith only [sin_sq_add_cos_sq t, mul_pos (sin_pos_of_mem_Ioo ht) (cubic_gap ht),
    sq_nonneg (sin t - t * cos t)]

theorem curvature_estimate (hh : 0 < h) (hy : 0 < y) (hw : w ∈ Ioo 0 π) :
    4 / 5 * w < κ h y w + k (y / h) w ∧
    (0 ≤ k (y / h) w → w ≤ κ h y w + k (y / h) w) := by
  have hx := div_pos hy hh
  have hj := J_pos hx hw
  have hg := sq_lt_three_K hw
  rw [κ_add_k hh hy hw, lt_div_iff₀ hj, le_div_iff₀ hj]
  unfold K at hg
  constructor
  · have hb : 4 / 5 * w * (1 + w * -cot w) < w + 3 * (1 - w * cot w) * -cot w := by
      have hs := sin_pos_of_mem_Ioo hw
      rw [cot_eq_cos_div_sin]
      field_simp
      linarith only [endpoint_gap hw, congrArg (w * ·) (sin_sq_add_cos_sq w)]
    have hc : 4 / 5 * w ^ 2 < 3 * (1 - w * cot w) := by linarith only [hg, sq_nonneg w]
    linarith only [hb, mul_pos (sub_pos.mpr hc) (sub_pos.mpr (neg_cot_lt_k hx hw))]
  · intro hk
    linarith only [mul_le_mul_of_nonneg_right hg.le hk]

private theorem k_product_le (x : ℝ) (hw : w ∈ Ioo 0 π) :
    k x w * (k x w + cot w) ≤ 1 / 4 := by
  have hs := sin_pos_of_mem_Ioo hw
  have hd := radicand_pos x hw
  rw [k, sub_add_cancel, cot_eq_cos_div_sin]
  field_simp
  unfold radicand
  rw [sin_sq]
  linarith only [sq_nonneg (1 - x ^ 2)]

theorem κ_pos (hh : 0 < h) (hy : 0 < y) (hw : w ∈ Ioo 0 π) : 0 < κ h y w := by
  rcases lt_or_ge (k (y / h) w) 0 with hk | hk
  · linarith only [hk, hw.1, (curvature_estimate hh hy hw).1]
  apply div_pos _ (deriv_rail_pos hh hy hw)
  rw [(hasDerivAt_deriv_rail h y hw).deriv]
  apply mul_pos (mul_pos two_pos (radius_pos hh hw y))
  have hK := K_pos hw
  unfold K at hK
  linarith only [mul_nonneg hK.le hk, hw.1,
    mul_le_mul_of_nonneg_left (k_product_le (y / h) hw) hw.1.le]

theorem exists_branch {C d e : ℝ} (hh : 0 < h) (hy : 0 < y) (hw : w ∈ Ioo 0 π)
    (he : rail h y w = C + d * e) :
    ∃ f : ℝ → ℝ, f e = w ∧ ContDiffAt ℝ ω f e ∧
      ∀ᶠ t in 𝓝 e, f t ∈ Ioo 0 π ∧ rail h y (f t) = C + d * t := by
  have hf := (contDiffAt_rail h y hw).analyticAt
  have hn := (deriv_rail_pos hh hy hw).ne'
  let g := hf.hasStrictDerivAt.localInverse _ _ _ hn
  have hg : ContDiffAt ℝ ω g (rail h y w) := (hf.analyticAt_localInverse hn).contDiffAt
  have hgw : g (rail h y w) = w := (hf.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hnear : ∀ᶠ u in 𝓝 (rail h y w), rail h y (g u) = u :=
    hf.hasStrictDerivAt.eventually_right_inverse hn
  rw [he] at hg hgw hnear
  have hl : ContDiffAt ℝ ω (fun t => C + d * t) e := by fun_prop
  have hb := hg.comp e hl
  refine ⟨_, hgw, hb, ?_⟩
  apply Eventually.and _ (hl.continuousAt.eventually hnear)
  exact hb.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rwa [Function.comp_apply, hgw]))

variable {R α : ℝ} (hR : 0 < R) (hw : w ∈ Ioo 0 α) (hα : α < π)
  (ha : h = R * sin α) (hb : y = R * sin (α - w))

include hR hw hα ha hb

private theorem widths_pos : 0 < h ∧ 0 < y := by
  rw [ha, hb]
  exact ⟨mul_pos hR (sin_pos_of_pos_of_lt_pi (hw.1.trans hw.2) hα),
    mul_pos hR (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hw.2) ((sub_lt_self _ hw.1).trans hα))⟩

private theorem radicand_of_widths : radicand (y / h) w = (sin w / sin α) ^ 2 := by
  have hs := sin_pos_of_pos_of_lt_pi (hw.1.trans hw.2) hα
  rw [radicand, hb, ha, mul_div_mul_left _ _ hR.ne', WedgeCurvature.radicand_eq, sin_sub]
  field_simp
  linear_combination sin w ^ 2 * sin_sq_add_cos_sq α

theorem radius_of_widths : radius h y w = R := by
  have hs := sin_pos_of_pos_of_lt_pi (hw.1.trans hw.2) hα
  have ht := sin_pos_of_pos_of_lt_pi hw.1 (hw.2.trans hα)
  rw [radius, radicand_of_widths hR hw hα ha hb, sqrt_sq (div_pos ht hs).le, ha]
  field_simp

theorem k_of_widths : k (y / h) w = -(cos α * cos (α - w) / sin w) := by
  have hs := sin_pos_of_pos_of_lt_pi (hw.1.trans hw.2) hα
  have ht := sin_pos_of_pos_of_lt_pi hw.1 (hw.2.trans hα)
  rw [k, radicand_of_widths hR hw hα ha hb, hb, ha, mul_div_mul_left _ _ hR.ne',
    cot_eq_cos_div_sin]
  have he := cos_sub α (α - w)
  rw [sub_sub_cancel] at he
  field_simp
  linarith only [he]

theorem curvature_of_widths :
    0 < κ h y w ∧ cos α * cos (α - w) / sin w < κ h y w := by
  obtain ⟨hh, hy⟩ := widths_pos hR hw hα ha hb
  have hp : w ∈ Ioo 0 π := ⟨hw.1, hw.2.trans hα⟩
  have hk := (curvature_estimate hh hy hp).1
  rw [k_of_widths hR hw hα ha hb] at hk
  exact ⟨κ_pos hh hy hp, by linarith only [hk, hw.1]⟩

end DelaunayStretch.MarkReduction.FixedChord

namespace DelaunayStretch.MarkReduction.Rotation
open FixedChord Filter Real Set
open scoped ContDiff Topology

theorem exists_wedge {h y R α γ φ w X T e ν : ℝ} (reflected : Bool)
    (hR : 0 < R) (hw : w ∈ Ioo 0 α) (ha : h = R * sin α) (hb : y = R * sin (α - w))
    (hturn : w = (if reflected then -1 else 1 : ℝ) * e * sin α - ν * sin (α - w))
    (h₁ : |γ - φ| < π - α) (h₂ : |γ + φ| < α)
    (hX : R * (cos γ - cos (φ + α)) ≤ X)
    (hT : T = R * (sin γ + sin (φ + α))) (ht : 0 < T) :
    let s := (if reflected then -1 else 1 : ℝ) * h
    ∃ f : ℝ → ℝ, f e = w ∧ ContDiffAt ℝ ω f e ∧
      (∀ᶠ t in 𝓝 e, f t ∈ Ioo 0 π ∧ rail h y (f t) = -2 * ν * y + 2 * s * t ∧
        radius h y (f t) * f t = R * w + s * (t - e)) ∧
      deriv f e ≠ 0 ∧ deriv (deriv f) e = -κ h y w * deriv f e ^ 2 ∧
      (Rotation.mk X T reflected f).curvature e = (X + κ h y w * T) * deriv f e ^ 2 ∧
      0 < (Rotation.mk X T reflected f).curvature e := by
  intro s
  have hα : α < π := sub_pos.mp ((abs_nonneg _).trans_lt h₁)
  have hp : w ∈ Ioo 0 π := ⟨hw.1, hw.2.trans hα⟩
  obtain ⟨hh, hy⟩ := widths_pos hR hw hα ha hb
  have hs : 2 * s ≠ 0 := by
    dsimp [s]
    split <;> simp [hh.ne']
  have hm : R * w = -ν * y + s * e := by
    unfold s
    rw [ha, hb]
    linear_combination R * hturn
  have he : rail h y w = -2 * ν * y + 2 * s * e := by
    rw [rail_eq, radius_of_widths hR hw hα ha hb]
    linarith only [hm]
  obtain ⟨f, hf, hd, hnear⟩ := exists_branch hh hy hp he
  let r : Rotation := ⟨X, T, reflected, f⟩
  obtain ⟨hk, hbound⟩ := curvature_of_widths hR hw hα ha hb
  have hx := r.wedge_factor_pos hR h₁ h₂ hw hX hT ht hk (fun _ => hbound)
  have hr : r.angle e = w := hf
  have hq := r.wedge_curvature (F := rail h y) (e := e) (hd.of_le (by simp))
    (by rw [hr]; exact (contDiffAt_rail h y hp).of_le (by simp))
    (by rw [hr]; exact deriv_rail_pos hh hy hp) hs (hnear.mono fun _ h => h.2)
    (by rw [hr]; exact hx)
  refine ⟨f, hf, hd, ?_, hq.1, ?_⟩
  · filter_upwards [hnear] with t ht'
    refine ⟨ht'.1, ht'.2, ?_⟩
    linarith only [ht'.2, rail_eq h y (f t), hm]
  · simpa only [r, hf, κ] using hq.2

end DelaunayStretch.MarkReduction.Rotation
