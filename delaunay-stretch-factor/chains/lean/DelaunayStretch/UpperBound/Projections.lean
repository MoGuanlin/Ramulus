module

public import DelaunayStretch.NumericInterface.Outward
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration

def visitDist (w a b : ℝ) : ℝ := √((a - b) ^ 2 + 2 * a * b * (1 - cos w))

private theorem visit_components (w a b z : ℝ) :
    (a - b) ^ 2 + 2 * a * b * (1 - cos w) =
      (a * sin (w - z) + b * sin z) ^ 2 + (a * cos (w - z) - b * cos z) ^ 2 := by
  have hc : cos w = cos (w - z) * cos z - sin (w - z) * sin z := by
    rw [← cos_add, sub_add_cancel]
  rw [hc]
  linear_combination -a ^ 2 * sin_sq_add_cos_sq (w - z) - b ^ 2 * sin_sq_add_cos_sq z

theorem visitDist_sq (w a b : ℝ) :
    visitDist w a b ^ 2 = (a - b) ^ 2 + 2 * a * b * (1 - cos w) := by
  apply sq_sqrt
  rw [visit_components w a b 0]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem le_visitDist (w a b z : ℝ) :
    a * sin (w - z) + b * sin z ≤ visitDist w a b := by
  rw [visitDist, visit_components w a b z]
  exact le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem visitDist_eq_projection_iff (w a b z : ℝ) :
    visitDist w a b = a * sin (w - z) + b * sin z ↔
      0 ≤ a * sin (w - z) + b * sin z ∧ a * cos (w - z) = b * cos z := by
  constructor
  · intro he
    have hs := visitDist_sq w a b
    rw [he, visit_components w a b z] at hs
    refine ⟨(sqrt_nonneg _).trans_eq he, sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
    linarith only [hs]
  · rintro ⟨hp, hc⟩
    rw [visitDist, visit_components w a b z, hc, sub_self, zero_pow two_ne_zero,
      add_zero, sqrt_sq hp]

def ODERootData.centralVisit (R : ODERootData) : ℝ := R.Λ (-R.D)

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R) {l k y z : ℝ}
include C

private theorem project_second (a : ℝ) (hk : k ∈ Icc (-1 : ℝ) 1) (hy : 0 ≤ y)
    (hz : |z| ≤ π / 2) :
    R.U_star * a * sin (opening y - z) + y * (1 + R.g k - R.A z) ≤
      R.U_star * visitDist (opening y) a (y * (1 + k)) := by
  have hs := mul_le_mul_of_nonneg_left (C.support hk hz) hy
  have hp := mul_le_mul_of_nonneg_left (le_visitDist (opening y) a (y * (1 + k)) z)
    R.U_star_pos.le
  linarith only [hs, hp]

theorem projection_outward (hl : l ∈ Icc (-1 : ℝ) 1) (hk : k ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) (2 / 3)) :
    1 - R.g l + y * (1 + R.g k) ≤ R.U_star * visitDist (opening y) (1 - l) (y * (1 + k)) := by
  obtain ⟨z, hz, h⟩ := C.outward_price hl hy
  linarith only [h, C.project_second (1 - l) hk hy.1 hz]

private theorem central_bound (l : ℝ) (hk : k ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (2 / 3 : ℝ) 1) :
    ∃ r ∈ Icc (0 : ℝ) (1 / 5), openingRatio r = y ∧
      1 + R.g l + y * (1 + R.g k) - R.U_star * visitDist (opening y) (1 + l) (y * (1 + k)) ≤
        R.TZ R.g l r := by
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans hy.1, hy.2⟩
  let r := openingRatio y
  have hr : r ∈ Icc (0 : ℝ) (1 / 5) := by
    refine ⟨(openingRatio_mem hy').1, (div_le_iff₀ (by linarith [hy'.1] : 0 < 1 + y)).mpr ?_⟩
    linarith only [hy.1]
  have he : openingRatio r = y := openingRatio_openingRatio hy'
  have hw := zPlus_add_zMinus (openingRatio_mem hy')
  rw [openingRatio_openingRatio hy'] at hw
  have hp := C.project_second (1 + l) hk hy'.1 (C.central_domain hr).2
  rw [sub_eq_of_eq_add hw.symm] at hp
  refine ⟨r, hr, he, ?_⟩
  rw [ODERootData.TZ, ODERootData.centralValue, he]
  linarith only [hp]

theorem projection_central (hl : l ∈ Icc (-1 : ℝ) 1) (hk : k ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (2 / 3 : ℝ) 1) :
    1 + R.g l + y * (1 + R.g k) ≤ R.U_star * visitDist (opening y) (1 + l) (y * (1 + k)) := by
  obtain ⟨r, hr, _, h⟩ := C.central_bound l hk hy
  exact sub_nonpos.mp (h.trans (C.central_price hr hl))

theorem support_eq_iff (hl : l ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Ioo (-0.31 : ℝ) 0.806) :
    1 + R.g l - R.U_star * (1 + l) * sin z = R.A z ↔ l = R.Λ (-z) := by
  constructor
  · intro he
    have hmin : IsLocalMin (fun t => R.A t + R.U_star * (1 + l) * sin t) z := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
      have ht' := abs_le.mpr (smoothAngles_subset (Ioo_subset_Icc_self ht))
      linarith only [he, C.support hl ht']
    have hd := hmin.hasDerivAt_eq_zero
      ((C.hasDerivAt_A hz).add ((hasDerivAt_sin z).const_mul (R.U_star * (1 + l))))
    have hc : 0 < cos z := cos_pos_of_mem_Ioo
      ⟨by linarith [hz.1, one_le_pi_div_two], by linarith [hz.2, one_le_pi_div_two]⟩
    apply mul_left_cancel₀ (mul_pos R.U_star_pos hc).ne'
    linarith only [hd]
  · rintro rfl
    have hs : z ∈ smoothAngles := Ioo_subset_Icc_self hz
    rw [C.g_Λ (neg_mem_pricePhases hs), sin_neg, R.A_eq_smoothA hs, ODERootData.smoothA]
    ring

theorem centralVisit_mem : R.centralVisit ∈ Ioo R.b_star 1 := by
  have hD := R.rootPhases_subset (left_mem_Icc.mpr R.neg_D_le_p)
  exact ⟨C.strictMonoOn_Λ (by norm_num [pricePhases]) hD (by linarith [R.D_bounds.2]),
    (C.strictMonoOn_Λ hD (R.rootPhases_subset R.q_mem) R.phase_order.1).trans C.Λ_q_mem.2⟩

theorem g_centralVisit : R.g R.centralVisit = R.U_star * (1 + R.centralVisit) * sin R.D - 1 := by
  rw [ODERootData.centralVisit, C.g_Λ (R.rootPhases_subset (left_mem_Icc.mpr R.neg_D_le_p)),
    R.f_start, sin_neg]
  ring

theorem projection_central_contact :
    1 + R.g R.centralVisit + (1 + R.g R.centralVisit) =
      R.U_star * visitDist (opening 1) (1 + R.centralVisit) (1 + R.centralVisit) := by
  have hv : 0 < R.centralVisit := lt_trans (by linarith [C.b_star_mem.1]) C.centralVisit_mem.1
  have hs : 0 ≤ sin R.D :=
    sin_nonneg_of_nonneg_of_le_pi R.D_mem.1.le (by linarith [R.D_mem.2, two_le_pi])
  have hp := mul_nonneg (add_nonneg zero_le_one hv.le) hs
  have he := visitDist_eq_projection_iff (opening 1) (1 + R.centralVisit) (1 + R.centralVisit) R.D
  rw [show opening 1 - R.D = R.D by rw [R.opening_one]; ring] at he
  rw [he.mpr ⟨add_nonneg hp hp, rfl⟩, C.g_centralVisit]
  ring

private theorem central_ratio_zero {r : ℝ} (hl : l ∈ Icc (-1 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) (1 / 5)) (h : 0 ≤ R.TZ R.g l r) : r = 0 := by
  rcases Icc_subset_Icc_union_Icc (b := 1 / 7) hr with h₁ | h₂
  · by_contra hn
    have hn' := C.K_neg ⟨h₁.1.lt_of_ne (Ne.symm hn), h₁.2⟩
    have hd := div_neg_of_neg_of_pos hn' (add_pos_of_pos_of_nonneg zero_lt_one h₁.1)
    rw [R.K_div h₁.1] at hd
    unfold ODERootData.TZ ODERootData.centralValue at h
    linarith only [hd, h, C.support hl (C.central_first_domain h₁).1]
  · exact ((C.central_second h₂ hl).not_ge h).elim

theorem projection_central_eq_iff (hl : l ∈ Icc (-1 : ℝ) 1) (hk : k ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (2 / 3 : ℝ) 1) :
    1 + R.g l + y * (1 + R.g k) = R.U_star * visitDist (opening y) (1 + l) (y * (1 + k)) ↔
      l = R.centralVisit ∧ k = R.centralVisit ∧ y = 1 := by
  constructor
  · intro he
    obtain ⟨r, hr, hry, h⟩ := C.central_bound l hk hy
    rw [he, sub_self] at h
    rw [C.central_ratio_zero hl hr h, show openingRatio 0 = 1 by norm_num [openingRatio]] at hry
    subst y
    rw [one_mul, one_mul] at he
    have hp := mul_le_mul_of_nonneg_left (le_visitDist (opening 1) (1 + l) (1 + k) R.D)
      R.U_star_pos.le
    rw [show opening 1 - R.D = R.D by rw [R.opening_one]; ring] at hp
    have hz : R.D ∈ Ioo (-0.31 : ℝ) 0.806 :=
      ⟨by linarith [R.D_mem.1], by linarith [R.D_bounds.2]⟩
    have hd := abs_le.mpr (smoothAngles_subset (Ioo_subset_Icc_self hz))
    refine ⟨(C.support_eq_iff hl hz).mp ?_, (C.support_eq_iff hk hz).mp ?_, rfl⟩ <;>
      linarith only [he, hp, C.support hl hd, C.support hk hd, R.A_D]
  · rintro ⟨rfl, rfl, rfl⟩
    rw [one_mul, one_mul]
    exact C.projection_central_contact

end UpperNumericCertificate
end DelaunayStretch
