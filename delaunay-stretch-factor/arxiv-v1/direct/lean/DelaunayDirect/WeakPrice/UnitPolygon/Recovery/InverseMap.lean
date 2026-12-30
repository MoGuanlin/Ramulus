module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.StepBounds

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Function

variable {b : ℕ} {p : Center} {σ t k z y h A : ℝ}

def Dₕ (h t : ℝ) : ℝ := √(1 - h ^ 2 * ℓ t ^ 2)
def Aminus (h t : ℝ) : ℝ := Dₕ h t - c₀ t * h
def uₕ (h t : ℝ) : ℝ := h * ℓ t / (1 + Dₕ h t)
def tMinus (h t : ℝ) : ℝ := (t - (1 - t) * uₕ h t) / (1 + (2 * t - 1) * uₕ h t)

def ℐ (y h : ℝ) (x : State) : State :=
  (x.1 + log (Aminus h x.2.1), tMinus h x.2.1, (x.2.2.1 - h) / Aminus h x.2.1,
    (x.2.2.2 - y * h) / Aminus h x.2.1)

def J (h t : ℝ) : ℝ := lam (tMinus h t) / (lam t * Aminus h t ^ 2)

def inverseStep (y : ℝ) (x : State) : State := ℐ y (stepSize x.1) x

@[simp] theorem ℐ_zero (y : ℝ) (x : State) : ℐ y 0 x = x := by
  simp [ℐ, tMinus, uₕ, Aminus, Dₕ]

@[simp] theorem J_zero (t : ℝ) : J 0 t = 1 := by
  simp [J, tMinus, uₕ, Aminus, Dₕ, (lam_pos t).ne']

theorem Dₕ_eq_cos (h t : ℝ) : Dₕ h t = cos (d h t) := by
  rw [Dₕ, d, cos_arcsin, mul_pow]

private theorem abs_mul_ℓ_le (hh : 0 ≤ h) (t : ℝ) : |h * ℓ t| ≤ h := by
  rw [abs_mul, abs_of_nonneg hh, ← sin_φ]
  exact mul_le_of_le_one_right hh (abs_sin_le_one _)

theorem sin_d (hh : h ∈ Icc 0 1) (t : ℝ) : sin (d h t) = h * ℓ t :=
  sin_arcsin' (abs_le.mp ((abs_mul_ℓ_le hh.1 t).trans hh.2))

theorem Dₕ_bounds (hh : h ∈ Icc 0 (1 / 10)) (t : ℝ) : 9 / 10 ≤ Dₕ h t ∧ Dₕ h t ≤ 1 := by
  refine ⟨?_, (Dₕ_eq_cos h t).trans_le (cos_le_one _)⟩
  have hs : (h * ℓ t) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    rw [sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    exact (abs_mul_ℓ_le hh.1 t).trans hh.2
  rw [Dₕ, ← mul_pow]
  exact le_sqrt_of_sq_le (by linarith only [hs])

theorem Aminus_bounds (hh : h ∈ Icc 0 (1 / 10)) (t : ℝ) :
    |Aminus h t - 1| ≤ 2 * h ∧ 1 / 2 ≤ Aminus h t := by
  rw [Aminus, Dₕ_eq_cos, sub_eq_add_neg _ (c₀ t * h), ← neg_mul]
  exact step_factor_bounds hh (by rw [abs_neg, ← cos_φ]; exact abs_cos_le_one _) t

theorem Aminus_pos (hh : h ∈ Icc 0 (1 / 10)) (t : ℝ) : 0 < Aminus h t :=
  lt_of_lt_of_le (by norm_num) (Aminus_bounds hh t).2

theorem J_pos (hh : h ∈ Icc 0 (1 / 10)) (t : ℝ) : 0 < J h t :=
  div_pos (lam_pos _) (mul_pos (lam_pos t) (pow_pos (Aminus_pos hh t) 2))

theorem uₕ_bounds (hh : 0 ≤ h) (ht : t ∈ Ioo 0 1) : uₕ h t ∈ Icc 0 h := by
  have hD : 0 ≤ Dₕ h t := sqrt_nonneg _
  have hl := mul_nonneg hh (ℓ_pos ht).le
  exact ⟨div_nonneg hl (by positivity), (div_le_self hl (le_add_of_nonneg_right hD)).trans
    (mul_le_of_le_one_right hh (ℓ_le_one t))⟩

theorem tMinus_den_bound (hh : h ∈ Icc 0 (1 / 10)) (ht : t ∈ Ioo 0 1) :
    1 / 2 ≤ 1 + (2 * t - 1) * uₕ h t := by
  obtain ⟨hu, hu'⟩ := uₕ_bounds hh.1 ht
  linarith only [mul_nonneg ht.1.le hu, hu', hh.2]

theorem uₕ_eq_tan (hh : h ∈ Icc 0 1) (t : ℝ) : uₕ h t = tan (d h t / 2) := by
  have hc : cos (d h t) ≠ -1 := ne_of_gt (lt_of_lt_of_le (by norm_num) (cos_arcsin_nonneg _))
  rw [uₕ, Dₕ_eq_cos, ← sin_d hh, sin_eq_two_mul_tan_half_div_one_add_tan_half_sq,
    cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq _ hc, one_add_div (by positivity),
    div_div_div_cancel_right₀ (by positivity)]
  ring_nf

theorem tMinus_eq_tInv (hh : h ∈ Icc 0 1) (ht : t ∈ Ioo 0 1) :
    tMinus h t = tInv (φ t - d h t) := by
  have hd : 0 ≤ d h t := arcsin_nonneg.mpr (mul_nonneg hh.1 (ℓ_pos ht).le)
  have hπ := (sub_le_self (φ t) hd).trans_lt (φ_lt_pi ht.2)
  have hmax : d h t ≤ π / 2 := arcsin_le_pi_div_two _
  have hc : 0 < cos (d h t / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [hd, pi_pos], by linarith only [hmax, pi_pos]⟩
  have hφ : φ t / 2 = arctan (t / (1 - t)) := by
    rw [φ, ite_eq_right ht.2.ne, mul_div_cancel_left₀ _ two_ne_zero]
  have hn := sub_pos.mpr ht.2
  have hn' := add_pos_of_pos_of_nonneg hn (mul_nonneg ht.1.le (uₕ_bounds hh.1 ht).1)
  rw [tInv, ite_eq_right hπ.ne, sub_div, hφ, tan_sub' ⟨cos_ne_zero_iff.mp
    (cos_arctan_pos _).ne', cos_ne_zero_iff.mp hc.ne'⟩, tan_arctan, ← uₕ_eq_tan hh,
    div_sub' hn.ne', div_mul_eq_mul_div, one_add_div hn.ne', div_div_div_cancel_right₀ hn.ne',
    one_add_div hn'.ne', div_div_div_cancel_right₀ hn'.ne', tMinus]
  congr 1
  ring

theorem tMinus_bounds (hh : 0 ≤ h) (ht : t ∈ Ioo 0 1) (hlt : h < t) :
    tMinus h t ∈ Ioo 0 1 ∧ φ (tMinus h t) = φ t - d h t ∧ |tMinus h t - t| ≤ h := by
  rcases hh.eq_or_lt with he | hpos
  · subst h
    simpa [tMinus, uₕ, d] using ht
  obtain ⟨hd, hd'⟩ := d_bounds ⟨hpos, hlt.le.trans ht.2.le⟩ ht
  have hl : 0 < φ t - d h t := by linarith only [two_mul_le_φ ht, hd', hlt]
  have hu := (sub_lt_self (φ t) hd).trans (φ_lt_pi ht.2)
  obtain ⟨hm, he⟩ : tMinus h t ∈ Icc 0 1 ∧ φ (tMinus h t) = φ t - d h t := by
    rw [tMinus_eq_tInv ⟨hh, hlt.le.trans ht.2.le⟩ ht]
    exact tInv_spec ⟨hl.le, hu.le⟩
  have hl' : 0 < tMinus h t :=
    (strictMonoOn_φ.lt_iff_lt (left_mem_Icc.mpr zero_le_one) hm).mp (by rwa [φ_zero, he])
  have hmt := (strictMonoOn_φ.lt_iff_lt hm (Ioo_subset_Icc_self ht)).mp
    (by rw [he]; exact sub_lt_self _ hd)
  refine ⟨⟨hl', hmt.trans ht.2⟩, he, ?_⟩
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hmt)]
  linarith only [two_mul_sub_le_φ_sub hl'.le ht.2 hmt, he, hd']

theorem inverse_margins (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) (hh : h ∈ Icc 0 (stepSize σ)) :
    h ∈ Icc 0 (1 / 10) ∧ t ∈ Ioo 0 1 ∧ h < t := by
  obtain ⟨_, hl, hu⟩ := step_angle_margins hb hp hx
  have hs := stepSize_pos σ
  exact ⟨⟨hh.1, hh.2.trans (step_margins hb hx.1).1⟩,
    ⟨hs.trans hl, by linarith only [hs, hu]⟩, hh.2.trans_lt hl⟩

theorem inverse_denominators (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) (hh : h ∈ Icc 0 (stepSize σ)) :
    0 < 1 + Dₕ h t ∧ 0 < Aminus h t ∧ 0 < 1 + (2 * t - 1) * uₕ h t ∧
      0 < lam t * Aminus h t ^ 2 := by
  obtain ⟨hs, ht, _⟩ := inverse_margins hb hp hx hh
  have hA := Aminus_pos hs t
  exact ⟨add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _), hA,
    lt_of_lt_of_le (by norm_num) (tMinus_den_bound hs ht), mul_pos (lam_pos t) (pow_pos hA 2)⟩

theorem stepSize_add_log (σ : ℝ) (hA : 0 < A) :
    stepSize (σ + log A) = stepSize σ / A := by
  rw [stepSize, neg_add, exp_add, exp_neg (log A), exp_log hA, div_eq_mul_inv, stepSize]

theorem step_invariant {v : ℝ} (σ : ℝ) (hA : 0 < A) (hl : ℓ v = ℓ t * A) :
    stepSize (σ + log A) * ℓ v = stepSize σ * ℓ t := by
  rw [stepSize_add_log σ hA, hl]
  field_simp

theorem ℓ_of_angle_add {v : ℝ} (hφ : φ v = φ t + d (stepSize σ) t)
    (hh : stepSize σ ∈ Icc 0 1) : ℓ v = ℓ t * Aplus σ t := by
  rw [← sin_φ v, hφ, sin_add, sin_φ, cos_φ, sin_d hh, Aplus]
  ring

theorem ℓ_of_angle_sub {v : ℝ} (hφ : φ v = φ t - d h t)
    (hh : h ∈ Icc 0 1) : ℓ v = ℓ t * Aminus h t := by
  rw [← sin_φ v, hφ, sin_sub, sin_φ, cos_φ, sin_d hh, Aminus, Dₕ_eq_cos]
  ring

theorem inverse_log_invariant (σ : ℝ) (hh : h ∈ Icc 0 (1 / 10)) (ht : t ∈ Ioo 0 1)
    (hlt : h < t) :
    σ + log (Aminus h t) - log (ℓ (tMinus h t)) = σ - log (ℓ t) := by
  have he := (tMinus_bounds hh.1 ht hlt).2.1
  rw [ℓ_of_angle_sub he ⟨hh.1, hlt.le.trans ht.2.le⟩,
    log_mul (ℓ_pos ht).ne' (Aminus_pos hh t).ne']
  ring

private theorem reciprocal_factor {v C : ℝ} (ht : t ∈ Ioo 0 1) (hA : 0 < A)
    (hf : ℓ v = ℓ t * A) (hr : ℓ t = ℓ v * C) : C = A⁻¹ := by
  apply (mul_eq_one_iff_eq_inv₀ hA.ne').mp
  apply mul_left_cancel₀ (ℓ_pos ht).ne'
  rw [mul_one, mul_comm C A, ← mul_assoc, ← hf, ← hr]

private theorem stepSize_after_factor (hh : stepSize σ ≤ 1 / 10) (hA : 1 / 2 ≤ A) :
    stepSize (σ + log A) ∈ Icc 0 1 := by
  have ha : 0 < A := by linarith
  refine ⟨(stepSize_pos _).le, ?_⟩
  rw [stepSize_add_log σ ha, div_le_one ha]
  linarith

theorem inverseStep_forwardStep (hb : 32 ≤ b) (hp : p ∈ centerBox b) (y : ℝ) :
    LeftInvOn (inverseStep y) (forwardStep y) (enlargedBox b p) := by
  rintro ⟨σ, t, k, z⟩ hx
  obtain ⟨hs, ht, hl⟩ := inverse_margins hb hp hx (right_mem_Icc.mpr (stepSize_pos σ).le)
  obtain ⟨hu, he, _⟩ := tPlus_bounds ht (step_angle_margins hb hp hx).2.2
  have hA := Aplus_pos hs.2 t
  have hℓ := ℓ_of_angle_add he ⟨hs.1, hl.le.trans ht.2.le⟩
  let σ' := σ + log (Aplus σ t)
  have hh' : stepSize σ' ∈ Icc 0 1 := stepSize_after_factor hs.2 (Aplus_bounds hs.2 t).2
  have hd : d (stepSize σ') (tPlus σ t) = d (stepSize σ) t :=
    congrArg arcsin (step_invariant σ hA hℓ)
  have hφ : φ t = φ (tPlus σ t) - d (stepSize σ') (tPlus σ t) := by
    rw [hd, he, add_sub_cancel_right]
  have ht' : tMinus (stepSize σ') (tPlus σ t) = t := by
    rw [tMinus_eq_tInv hh' ⟨ht.1.trans hu.1, hu.2⟩, ← hφ, tInv_φ (Ioo_subset_Icc_self ht)]
  have hB := reciprocal_factor ht hA hℓ (ℓ_of_angle_sub hφ hh')
  dsimp only [σ'] at ht' hB
  simp only [inverseStep, ℐ, forwardStep, Φ, ht', hB, log_inv, add_neg_cancel_right,
    Prod.mk.injEq, true_and]
  rw [stepSize_add_log σ hA]
  constructor <;> field_simp <;> ring

theorem forwardStep_inverseStep (hb : 32 ≤ b) (hp : p ∈ centerBox b) (y : ℝ) :
    RightInvOn (inverseStep y) (forwardStep y) (enlargedBox b p) := by
  rintro ⟨σ, t, k, z⟩ hx
  obtain ⟨hs, ht, hl⟩ := inverse_margins hb hp hx (right_mem_Icc.mpr (stepSize_pos σ).le)
  obtain ⟨_, he, _⟩ := tMinus_bounds hs.1 ht hl
  have hA := Aminus_pos hs t
  have hℓ := ℓ_of_angle_sub he ⟨hs.1, hl.le.trans ht.2.le⟩
  let σ' := σ + log (Aminus (stepSize σ) t)
  have hh' : stepSize σ' ∈ Icc 0 1 := stepSize_after_factor hs.2 (Aminus_bounds hs t).2
  have hd : d (stepSize σ') (tMinus (stepSize σ) t) = d (stepSize σ) t :=
    congrArg arcsin (step_invariant σ hA hℓ)
  have hφ : φ t = φ (tMinus (stepSize σ) t) + d (stepSize σ') (tMinus (stepSize σ) t) := by
    rw [hd, he, sub_add_cancel]
  have ht' : tPlus σ' (tMinus (stepSize σ) t) = t := by
    rw [tPlus, ← hφ, tInv_φ (Ioo_subset_Icc_self ht)]
  have hB := reciprocal_factor ht hA hℓ (ℓ_of_angle_add hφ hh')
  dsimp only [σ'] at ht' hB
  simp only [inverseStep, ℐ, forwardStep, Φ, ht', hB, log_inv, add_neg_cancel_right,
    Prod.mk.injEq, true_and]
  rw [stepSize_add_log σ hA]
  constructor <;> field_simp <;> ring

theorem testBox_subset_inverseStep_image (hb : 32 ≤ b) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) :
    testBox b p ⊆ inverseStep y '' enlargedBox b p :=
  ((inverseStep_forwardStep hb hp y).mono testBox_subset_enlargedBox).surjOn
    (forwardStep_mapsTo hb hp hy)

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
