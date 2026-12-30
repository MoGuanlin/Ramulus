module

public import DelaunayStretch.NumericInterface.Support
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration
open scoped Topology

namespace Calibration

variable {s t : ℝ}

theorem arcsin_sub_of_J_zero (hJ : J s t = 0) : arcsin s - arcsin t = s + t := by
  rw [← sub_eq_zero, ← sub_sub]
  exact hJ

theorem sin_sq_sub (a b : ℝ) :
    sin (a - b) ^ 2 = sin a ^ 2 + sin b ^ 2 - 2 * sin a * sin b * cos (a - b) := by
  rw [sin_sub, cos_sub, sub_sq, mul_pow, mul_pow, cos_sq', cos_sq']
  ring

variable (hc : 0 < t ∧ t < s ∧ s < 1) (hJ : J s t = 0)
include hc hJ

theorem sum_mem_of_J_zero : s + t ∈ Ioo 0 (π / 2) := by
  refine ⟨add_pos (hc.1.trans hc.2.1) hc.1, ?_⟩
  rw [← arcsin_sub_of_J_zero hJ]
  exact (sub_lt_self _ (arcsin_pos.mpr hc.1)).trans_le (arcsin_le_pi_div_two s)

theorem sin_sq_sum_of_J_zero :
    sin (s + t) ^ 2 = s ^ 2 + t ^ 2 - 2 * s * t * cos (s + t) := by
  have ht := neg_one_lt_zero.trans hc.1
  rw [← arcsin_sub_of_J_zero hJ, sin_sq_sub,
    sin_arcsin (ht.trans hc.2.1).le hc.2.2.le, sin_arcsin ht.le (hc.2.1.trans hc.2.2).le]

theorem opening_of_J_zero : opening (t / s) = s + t := by
  have hs := hc.1.trans hc.2.1
  have hy : t / s ∈ Icc (0 : ℝ) 1 := ⟨(div_pos hc.1 hs).le, ((div_lt_one hs).mpr hc.2.1).le⟩
  have hw := sum_mem_of_J_zero hc hJ
  have hw' := Ioo_subset_Icc_self hw
  have hpos := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one hy.1) (sinc_pos_on_opening hw')
  have he : (1 + t / s) * sinc (s + t) = sin (s + t) / s := by
    rw [sinc_of_ne_zero hw.1.ne']
    field_simp [hw.1.ne']
  rw [opening_eq_iff hy hw', eq_comm, sqrt_eq_iff_mul_self_eq_of_pos hpos, he,
    ← sq, div_pow, sin_sq_sum_of_J_zero hc hJ]
  field_simp

theorem cos_eq_of_J_zero (p : ℝ) :
    d s * cos p - s * sin p = d t * cos (q p s t) + t * sin (q p s t) := by
  have he : p + arcsin s = -q p s t + arcsin t := by
    unfold q
    linarith only [arcsin_sub_of_J_zero hJ]
  have ht := neg_one_lt_zero.trans hc.1
  have h := congrArg cos he
  rw [cos_add, cos_add, cos_neg, sin_neg, cos_arcsin, cos_arcsin,
    sin_arcsin (ht.trans hc.2.1).le hc.2.2.le, sin_arcsin ht.le (hc.2.1.trans hc.2.2).le] at h
  unfold d
  linarith only [h]

theorem opening_sub_neg_q (p : ℝ) : opening (t / s) - -q p s t = -p := by
  rw [opening_of_J_zero hc hJ, q]
  ring

end Calibration

namespace ODERootData

variable (R : ODERootData)

def H (l y z : ℝ) : ℝ :=
  1 - R.g l - R.U_star * (1 - l) * sin (opening y - z) + y * R.A z

def l_star : ℝ := R.Λ R.p
def y_star : ℝ := R.t / R.s
def z_star : ℝ := -R.q

def contactBracket (l p : ℝ) : ℝ := R.g l - R.f p + R.U_star * l * sin p

theorem H_contact_identity (l p : ℝ) {s t : ℝ} (hc : 0 < t ∧ t < s ∧ s < 1)
    (hJ : J s t = 0) (hz : -Calibration.q p s t ∈ smoothAngles) :
    s * R.H l (t / s) (-Calibration.q p s t) =
      N R.U_star R.f p s t - s * R.contactBracket l p := by
  rw [H, opening_sub_neg_q hc hJ, sin_neg, R.A_eq_smoothA hz, smoothA, neg_neg, sin_neg,
    N, arcsin_sub_of_J_zero hJ, contactBracket, mul_add, ← mul_assoc s (t / s),
    mul_div_cancel₀ _ (hc.1.trans hc.2.1).ne']
  linear_combination -R.U_star * cos_eq_of_J_zero hc hJ p

theorem H_eq_of_J_zero (l p : ℝ) {s t : ℝ} (hc : 0 < t ∧ t < s ∧ s < 1)
    (hJ : J s t = 0) (hz : -Calibration.q p s t ∈ smoothAngles) :
    R.H l (t / s) (-Calibration.q p s t) =
      N R.U_star R.f p s t / s - R.contactBracket l p := by
  have hs := (hc.1.trans hc.2.1).ne'
  apply mul_left_cancel₀ hs
  rw [R.H_contact_identity l p hc hJ hz, mul_sub, mul_div_cancel₀ _ hs]

theorem p_mem_pricePhases : R.p ∈ pricePhases :=
  R.rootPhases_subset ⟨R.neg_D_le_p, le_rfl⟩

theorem y_star_mem : R.y_star ∈ Ioo (0 : ℝ) 1 :=
  ⟨R.ratio_mem.1, R.ratio_mem.2.trans (by norm_num)⟩

theorem z_star_mem : R.z_star ∈ Ioo (-0.31 : ℝ) 0.806 := by
  unfold z_star
  obtain ⟨hq, hqp, hp⟩ := R.phase_order
  constructor <;> linarith [R.D_bounds.2]

theorem opening_y_star : opening R.y_star = R.s + R.t :=
  opening_of_J_zero R.controls R.J_zero

theorem openingY_sum : openingY (R.s + R.t) = R.y_star := by
  rw [← R.opening_y_star, openingY_opening (Ioo_subset_Icc_self R.y_star_mem)]

theorem contact_parameters_mem :
    R.p ∈ Ioo (-0.2855 : ℝ) (-0.2823) ∧ R.s + R.t ∈ Ioo (0.6816 : ℝ) 0.6842 := by
  obtain ⟨_, _, hp, hs, ht⟩ := R.box
  exact ⟨⟨by linarith [abs_le.mp hp], by linarith [abs_le.mp hp]⟩,
    ⟨by linarith [abs_le.mp hs, abs_le.mp ht], by linarith [abs_le.mp hs, abs_le.mp ht]⟩⟩

theorem H_contact (l : ℝ) : R.H l R.y_star R.z_star = -R.contactBracket l R.p := by
  have hn : N R.U_star R.f R.p R.s R.t = 0 := R.N_zero
  refine (R.H_eq_of_J_zero l R.p R.controls R.J_zero (Ioo_subset_Icc_self R.z_star_mem)).trans ?_
  rw [hn, zero_div, zero_sub]

end ODERootData

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R)
include C

theorem l_star_mem : R.l_star ∈ Ioo R.b_star (R.Λ 0.31) := by
  have hp := R.contact_parameters_mem.1
  exact ⟨C.strictMonoOn_Λ (by norm_num [pricePhases]) R.p_mem_pricePhases (by linarith [hp.1]),
    C.strictMonoOn_Λ R.p_mem_pricePhases (by norm_num [pricePhases]) (by linarith [hp.2])⟩

theorem hasDerivAt_g_l_star : HasDerivAt R.g (-R.U_star * sin R.p) R.l_star := by
  have hd := C.hasDerivAt_g_analytic (Ioo_subset_Ioc_self C.l_star_mem)
  rw [ODERootData.l_star, C.phaseOf_Λ R.p_mem_pricePhases] at hd
  exact hd

theorem contactBracket_Λ {θ : ℝ} (hθ : θ ∈ pricePhases) : R.contactBracket (R.Λ θ) θ = 0 := by
  rw [ODERootData.contactBracket, C.g_Λ hθ]
  ring

theorem contactBracket_zero : R.contactBracket R.l_star R.p = 0 :=
  C.contactBracket_Λ R.p_mem_pricePhases

theorem hasFDerivAt_contactBracket :
    HasFDerivAt (fun x : ℝ × ℝ => R.contactBracket x.1 x.2) (0 : ℝ × ℝ →L[ℝ] ℝ)
      (R.l_star, R.p) := by
  have hl := hasFDerivAt_fst (𝕜 := ℝ) (p := (R.l_star, R.p))
  have hp := hasFDerivAt_snd (𝕜 := ℝ) (p := (R.l_star, R.p))
  have hg := C.hasDerivAt_g_l_star.comp_hasFDerivAt (R.l_star, R.p) hl
  have hf := (C.hasDerivAt_f (pricePhases_subset_grid R.p_mem_pricePhases)).comp_hasFDerivAt
    (R.l_star, R.p) hp
  refine ((hg.sub hf).add ((hl.const_mul R.U_star).mul hp.sin)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [ODERootData.l_star]
  ring

theorem hasDerivAt_contactBracket {L P : ℝ → ℝ} {l' p' u : ℝ}
    (hL : HasDerivAt L l' u) (hP : HasDerivAt P p' u) (hl : L u = R.l_star) (hp : P u = R.p) :
    HasDerivAt (fun v => R.contactBracket (L v) (P v)) 0 u :=
  C.hasFDerivAt_contactBracket.comp_hasDerivAt_of_eq u (hL.prodMk hP) (Prod.ext hl.symm hp.symm)

theorem H_contact_zero : R.H R.l_star R.y_star R.z_star = 0 := by
  rw [R.H_contact, C.contactBracket_zero, neg_zero]

theorem hasDerivAt_H_of_J_zero {L P S T : ℝ → ℝ} {l' p' s' t' u : ℝ}
    (hL : HasDerivAt L l' u) (hP : HasDerivAt P p' u)
    (hS : HasDerivAt S s' u) (hT : HasDerivAt T t' u)
    (hl : L u = R.l_star) (hp : P u = R.p) (hs : S u = R.s) (ht : T u = R.t)
    (hJ : ∀ᶠ v in 𝓝 u, J (S v) (T v) = 0) :
    HasDerivAt (fun v => R.H (L v) (T v / S v) (-q (P v) (S v) (T v))) 0 u := by
  have dJ : HasDerivAt (fun v => J (S v) (T v)) 0 u :=
    (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hJ
  have dN := R.contact_stationary hP hS hT hp hs ht dJ
  have hn : N R.U_star R.f (P u) (S u) (T u) = 0 := by rw [hp, hs, ht]; exact R.N_zero
  have hc : 0 < T u ∧ T u < S u ∧ S u < 1 := by rw [ht, hs]; exact R.controls
  have hd := (dN.fun_div hS (hc.1.trans hc.2.1).ne').fun_sub
    (C.hasDerivAt_contactBracket hL hP hl hp)
  simp only [hn, zero_mul, sub_zero, zero_div] at hd
  refine hd.congr_of_eventuallyEq ?_
  have hq : ContinuousAt (fun v => -q (P v) (S v) (T v)) u :=
    ((hP.continuousAt.neg.sub hS.continuousAt).sub hT.continuousAt).neg
  have hz : -q (P u) (S u) (T u) ∈ Ioo (-0.31 : ℝ) 0.806 := by
    rw [hp, hs, ht]
    exact R.z_star_mem
  filter_upwards [hJ, hq.eventually_mem (Icc_mem_nhds hz.1 hz.2),
    hT.continuousAt.eventually_mem (Ioi_mem_nhds hc.1),
    hT.continuousAt.eventually_lt hS.continuousAt hc.2.1,
    hS.continuousAt.eventually_mem (Iio_mem_nhds hc.2.2)] with v hj hz' ht' hts hs'
  exact R.H_eq_of_J_zero (L v) (P v) ⟨ht', hts, hs'⟩ hj hz'

end UpperNumericCertificate
end DelaunayStretch
