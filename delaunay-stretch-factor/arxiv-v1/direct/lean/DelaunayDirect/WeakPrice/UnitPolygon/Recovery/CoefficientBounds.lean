module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.SigmaError
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Function MeasureTheory

variable {b : ℕ} {p : Center} {x : State} {t V : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}

theorem abs_c₀_le_one (t : ℝ) : |c₀ t| ≤ 1 := by
  rw [← cos_φ]
  exact abs_cos_le_one _

theorem abs_ℓ_le_one (t : ℝ) : |ℓ t| ≤ 1 := by
  rw [← sin_φ]
  exact abs_sin_le_one _

theorem hasDerivAt_c₀ (t : ℝ) : HasDerivAt c₀ (-ℓ t * (2 / lam t)) t := by
  apply (((hasDerivAt_const_mul 2).const_sub 1).fun_div (hasDerivAt_lam t)
    (lam_pos t).ne').congr_deriv
  rw [ℓ]
  field_simp [(lam_pos t).ne']
  unfold lam w₀
  ring

theorem hasDerivAt_ℓ (t : ℝ) : HasDerivAt ℓ (c₀ t * (2 / lam t)) t := by
  apply (((hasDerivAt_w₀ t).const_mul 2).fun_div (hasDerivAt_lam t)
    (lam_pos t).ne').congr_deriv
  rw [c₀]
  field_simp [(lam_pos t).ne']
  unfold lam w₀
  ring

private theorem abs_two_div_lam_le (t : ℝ) : |2 / lam t| ≤ 4 := by
  rw [abs_of_pos (div_pos zero_lt_two (lam_pos t)), div_le_iff₀ (lam_pos t)]
  linarith only [half_le_lam t]

theorem abs_deriv_c₀_le (t : ℝ) : |deriv c₀ t| ≤ 4 := by
  rw [(hasDerivAt_c₀ t).deriv, abs_mul, abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_ℓ_le_one t)).trans (abs_two_div_lam_le t)

theorem abs_deriv_ℓ_le (t : ℝ) : |deriv ℓ t| ≤ 4 := by
  rw [(hasDerivAt_ℓ t).deriv, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_c₀_le_one t)).trans (abs_two_div_lam_le t)

theorem abs_deriv_w₀_le (ht : t ∈ Icc 0 1) : |deriv w₀ t| ≤ 1 := by
  rw [(hasDerivAt_w₀ t).deriv, abs_le]
  constructor <;> linarith only [ht.1, ht.2]

theorem centerBox_subset_Ioo (b : ℕ) :
    centerBox b ⊆ Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1 := by
  intro p hp
  have hs := s_pos b
  have hz : 0 < z₀ b := by unfold z₀; positivity
  refine ⟨⟨(div_pos hs (by positivity)).trans_le hp.1.1,
    hp.1.2.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals linarith only [hp.2.1.1, hp.2.1.2, hp.2.2.1, hp.2.2.2, η_pos b, hz]

private theorem abs_offset_le {u v : ℝ} (h : u ∈ Icc (v - η b) (v + η b)) :
    |u - v| ≤ η b := by
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2]

private theorem angular_variation (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : x ∈ support (Ψ b p)) {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd : Differentiable ℝ f) (h : ∀ u ∈ Icc 0 1, |deriv f u| ≤ L) :
    |f x.2.1 - f p.1| ≤ L * η b := by
  have ht := Ioo_subset_Icc_self (centerBox_subset_Ioo b hp).1
  have hu := (Ψ_support_subset_valueBox hb hp hx).2.1
  have hm := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => hd u) (fun u hu => (Real.norm_eq_abs _).trans_le (h u hu)) ht hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (abs_offset_le (Ψ_support hx).2.1) hL)

theorem abs_c₀_sub_le_on_support (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : x ∈ support (Ψ b p)) : |c₀ x.2.1 - c₀ p.1| ≤ 4 * η b :=
  angular_variation hb hp hx (by norm_num) (fun u => (hasDerivAt_c₀ u).differentiableAt)
    (fun u _ => abs_deriv_c₀_le u)

theorem abs_ℓ_sub_le_on_support (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : x ∈ support (Ψ b p)) : |ℓ x.2.1 - ℓ p.1| ≤ 4 * η b :=
  angular_variation hb hp hx (by norm_num) (fun u => (hasDerivAt_ℓ u).differentiableAt)
    (fun u _ => abs_deriv_ℓ_le u)

theorem abs_w₀_sub_le_on_support (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : x ∈ support (Ψ b p)) : |w₀ x.2.1 - w₀ p.1| ≤ η b := by
  simpa only [one_mul] using angular_variation hb hp hx zero_le_one
    (fun u => (hasDerivAt_w₀ u).differentiableAt) (fun _ hu => abs_deriv_w₀_le hu)

private theorem product_variation {a c u v : ℝ} (ha : |a - c| ≤ 4 * η b) (hc : |c| ≤ 1)
    (hu : |u| ≤ 1) (hv : u ∈ Icc (v - η b) (v + η b)) : |a * u - c * v| ≤ 5 * η b := by
  calc
    _ ≤ |a * u - c * u| + |c * u - c * v| := abs_sub_le _ _ _
    _ ≤ 4 * η b + η b := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hu).trans ha)
        ((mul_le_of_le_one_left (abs_nonneg _) hc).trans (abs_offset_le hv))
    _ = _ := by ring

theorem abs_k_coeff_sub_le_on_support (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : x ∈ support (Ψ b p)) :
    |(1 - c₀ x.2.1 * x.2.2.1) - (1 - c₀ p.1 * p.2.1)| ≤ 5 * η b := by
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact product_variation (abs_c₀_sub_le_on_support hb hp hx) (abs_c₀_le_one _)
    (abs_le.mpr (Ψ_support_subset_valueBox hb hp hx).2.2.1) (Ψ_support hx).2.2.1

theorem abs_z_coeff_sub_le_on_support (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : x ∈ support (Ψ b p)) (y : ℝ) :
    |(y - c₀ x.2.1 * x.2.2.2) - (y - c₀ p.1 * p.2.2)| ≤ 5 * η b := by
  have hz := (Ψ_support_subset_valueBox hb hp hx).2.2.2
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact product_variation (abs_c₀_sub_le_on_support hb hp hx) (abs_c₀_le_one _)
    ((abs_of_nonneg hz.1).trans_le hz.2) (Ψ_support hx).2.2.2

theorem abs_ℓ_mul_z_sub_le_on_support (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : x ∈ support (Ψ b p)) : |ℓ x.2.1 * x.2.2.2 - ℓ p.1 * p.2.2| ≤ 5 * η b := by
  have hz := (Ψ_support_subset_valueBox hb hp hx).2.2.2
  exact product_variation (abs_ℓ_sub_le_on_support hb hp hx) (abs_ℓ_le_one _)
    ((abs_of_nonneg hz.1).trans_le hz.2) (Ψ_support hx).2.2.2

theorem abs_integral_mul_Ψ_sub_le_of_support {F G : State → ℝ} {C : ℝ}
    (hF : Integrable (fun x => F x * Ψ b p x))
    (hG : Integrable (fun x => G x * Ψ b p x))
    (h : ∀ x ∈ support (Ψ b p), |F x - G x| ≤ C) :
    |(∫ x, F x * Ψ b p x) - (∫ x, G x * Ψ b p x)| ≤ C := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · simpa only [one_mul] using integral_mul_Ψ_le_of_support (a := 1) (C := C) hF hG
      (fun x hx => by rw [one_mul, ← sub_le_iff_le_add']; exact (abs_sub_le_iff.mp (h x hx)).1)
  · simpa only [one_mul] using integral_mul_Ψ_le_of_support (a := 1) (C := C) hG hF
      (fun x hx => by rw [one_mul, ← sub_le_iff_le_add']; exact (abs_sub_le_iff.mp (h x hx)).2)

theorem abs_integral_c₀_mul_valueAt_mul_Ψ_sub_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) :
    |(∫ x : State, c₀ x.2.1 * valueAt Q x * Ψ b p x) - c₀ p.1 * smoothedValue b Q p| ≤
      8 * η b := by
  have hi := (integrable_valueAt_mul_Ψ hq hb hp).const_mul (c₀ p.1)
  rw [smoothedValue_eq_integral hb hp, ← integral_const_mul]
  simp only [← mul_assoc] at hi ⊢
  refine abs_integral_mul_Ψ_sub_le_of_support (integrable_c₀_mul_valueAt_mul_Ψ hq hb hp) hi ?_
  intro x hx
  have hm := Ψ_support_subset_valueBox hb hp hx
  have hQ : |valueAt Q x| ≤ 2 := hq.bound hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rw [← sub_mul, abs_mul]
  calc
    _ ≤ 4 * η b * 2 := mul_le_mul (abs_c₀_sub_le_on_support hb hp hx) hQ
      (abs_nonneg _) (mul_nonneg (by norm_num) (η_pos b).le)
    _ = _ := by ring

theorem abs_travel_norm_sub_le (y u v : ℝ) :
    |√(y ^ 2 + u ^ 2) - √(y ^ 2 + v ^ 2)| ≤ |u - v| := by
  simpa [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_sq_eq_abs] using
    abs_norm_sub_norm_le (⟨y, u⟩ : ℂ) ⟨y, v⟩

theorem abs_integral_travel_norm_sub_le (hb : 32 ≤ b) (hp : p ∈ centerBox b) (y : ℝ) :
    |(∫ x : State, √(y ^ 2 + (ℓ x.2.1 * x.2.2.2) ^ 2) * Ψ b p x) -
      √(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2)| ≤ 5 * η b := by
  have hi := (integrable_of_integral_eq_one (integral_Ψ b p)).const_mul
    (√(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2))
  simpa only [integral_const_mul, integral_Ψ, mul_one] using
    abs_integral_mul_Ψ_sub_le_of_support (C := 5 * η b) (integrable_weighted_travel_norm b p y) hi
      (fun _ hx => (abs_travel_norm_sub_le y _ _).trans (abs_ℓ_mul_z_sub_le_on_support hb hp hx))

theorem abs_mul_integral_travel_norm_sub_le (hb : 32 ≤ b) (hV : |V| ≤ 2)
    (hp : p ∈ centerBox b) (y : ℝ) :
    |V * (∫ x : State, √(y ^ 2 + (ℓ x.2.1 * x.2.2.2) ^ 2) * Ψ b p x) -
      V * √(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2)| ≤ 10 * η b := by
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ 2 * (5 * η b) := mul_le_mul hV (abs_integral_travel_norm_sub_le hb hp y)
      (abs_nonneg _) zero_le_two
    _ = _ := by ring

theorem smoothedValue_add_testDerivatives_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : V ≤ 2) (hp : p ∈ centerBox b) {y : ℝ} (hy : |y| ≤ Y b) :
    c₀ p.1 * smoothedValue b Q p +
      testDerivative Q (0, 1, 0, 0) (fun x => w₀ x.2.1 * Ψ b p x) +
      testDerivative Q (0, 0, 1, 0) (fun x => (1 - c₀ x.2.1 * x.2.2.1) * Ψ b p x) +
      testDerivative Q (0, 0, 0, 1) (fun x => (y - c₀ x.2.1 * x.2.2.2) * Ψ b p x) ≤
      V * √(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2) + η b ^ 2 + 10 * p.2.2 / M b + 18 * η b := by
  have hV₀ : 0 ≤ V := (abs_nonneg _).trans (abs_fderiv_smoothedValue_z_le hq hb hp)
  have hV' := (abs_of_nonneg hV₀).trans_le hV
  linarith only [integral_add_testDerivatives_le hq hb hV hp hy,
    (abs_le.mp (abs_integral_c₀_mul_valueAt_mul_Ψ_sub_le hq hb hp)).1,
    (abs_le.mp (abs_mul_integral_travel_norm_sub_le hb hV' hp y)).2]

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
