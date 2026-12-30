module

public import DelaunayDirect.WeakPrice.Repair.NormalizedTransport

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set MeasureTheory
open scoped ENNReal

variable {f : Reading} {p τ : ℝ} {y : Triple}

theorem signedChart_jacobian (hτ : IsSign τ) (hW : 0 < y.1) :
    DifferentiableAt ℝ (signedChart τ) y ∧
      |(fderiv ℝ (signedChart τ) y).det| = t y.1 ^ 2 * d (tanh y.2.2) / 2 := by
  have hk : HasDerivAt (fun k => -τ * k) (-τ) y.2.1 := by
    simpa using (hasDerivAt_id' y.2.1).const_mul (-τ)
  have hz : HasDerivAt (fun U => z (-τ * tanh U)) (-τ * d (tanh y.2.2) / 2) y.2.2 :=
    (((hasDerivAt_tanh y.2.2).const_mul (-τ)).const_add 1).div_const 2
  have h := HasFDerivAt.prodMap y (hasDerivAt_t hW).hasFDerivAt
    (HasFDerivAt.prodMap y.2 hk.hasFDerivAt hz.hasFDerivAt)
  change HasFDerivAt (signedChart τ) _ y at h
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap,
    LinearMap.det_ring, ContinuousLinearMap.coe_coe, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul]
  have hd := d_pos (abs_tanh_lt_one y.2.2)
  rw [show -(t y.1) ^ 2 * (-τ * (-τ * d (tanh y.2.2) / 2)) =
    -(t y.1 ^ 2 * d (tanh y.2.2) / 2) by rcases hτ with rfl | rfl <;> ring,
    abs_neg, abs_of_nonneg (by positivity)]

theorem lintegral_image_signedChart (l : Level) (hτ : IsSign τ) (g : Triple → ℝ≥0∞) :
    (∫⁻ q in signedChart τ '' l.box, g q) =
      ∫⁻ y in l.box, ENNReal.ofReal (t y.1 ^ 2 * d (tanh y.2.2) / 2) * g (signedChart τ y) := by
  have := volume_triple_isAddHaarMeasure
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume l.measurableSet_box
    (f' := fderiv ℝ (signedChart τ))
    (fun _ hy => (signedChart_jacobian hτ (l.w_pos_of_mem_box hy)).1.hasFDerivAt.hasFDerivWithinAt)
    (signedChart_leftInverse hτ).injective.injOn]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem l.measurableSet_box] with y hy
  rw [(signedChart_jacobian hτ (l.w_pos_of_mem_box hy)).2]

theorem inv_d_tanh (U : ℝ) : (d (tanh U))⁻¹ = cosh U ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [d, tanh_eq_sinh_div_cosh, div_pow, sub_mul, one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 (cosh_pos U).ne'), cosh_sq_sub_sinh_sq]

theorem IsSign.inv_sign_gap_tanh (hτ : IsSign τ) (U : ℝ) :
    (1 - τ * tanh U)⁻¹ = (1 + exp (2 * (τ * U))) / 2 := by
  have he : τ * tanh U = tanh (τ * U) := by rcases hτ with rfl | rfl <;> simp
  rw [he, tanh_eq, exp_neg, two_mul, exp_add]
  apply inv_eq_of_mul_eq_one_right
  field_simp
  ring

theorem Level.half_le_t_of_mem_box (l : Level) (hy : y ∈ l.box) : 1 / 2 ≤ t y.1 := by
  have hW := l.w_pos_of_mem_box hy
  exact one_div_le_one_div_of_le (by positivity) (by linarith [hy.1.2])

theorem Level.abs_u_le_of_mem_box (l : Level) (hy : y ∈ l.box) : |y.2.2| ≤ l.T + 1 :=
  abs_le.mpr ⟨by linarith [hy.2.2.1], hy.2.2.2⟩

theorem Level.inv_d_le_of_mem_box (l : Level) (hy : y ∈ l.box) :
    (d (tanh y.2.2))⁻¹ ≤ exp (2 * (l.T + 1)) := by
  obtain ⟨hm, hp⟩ := abs_le.mp (l.abs_u_le_of_mem_box hy)
  rw [inv_d_tanh, two_mul, exp_add, ← sq]
  apply pow_le_pow_left₀ (cosh_pos _).le
  rw [cosh_eq]
  linarith [exp_le_exp.mpr hp, exp_le_exp.mpr (neg_le.mp hm)]

theorem Level.inv_sign_gap_le_of_mem_box (l : Level) (hy : y ∈ l.box) (hτ : IsSign τ) :
    (1 - τ * tanh y.2.2)⁻¹ ≤ exp (2 * (l.T + 1)) := by
  have hU := l.abs_u_le_of_mem_box hy
  have ht : τ * y.2.2 ≤ l.T + 1 := by
    rcases hτ with rfl | rfl
    · simpa using (neg_le_abs y.2.2).trans hU
    · simpa using (le_abs_self y.2.2).trans hU
  rw [hτ.inv_sign_gap_tanh]
  have h₁ : 1 ≤ exp (2 * (l.T + 1)) := one_le_exp (by linarith [abs_nonneg y.2.2])
  linarith [exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht zero_le_two)]

theorem Level.angularWeight_le (l : Level) (hy : y ∈ l.box) :
    4 / d (tanh y.2.2) ^ 2 ≤ 4 * exp (4 * (l.T + 1)) := by
  have hd := d_pos (abs_tanh_lt_one y.2.2)
  calc
    _ = 4 * ((d (tanh y.2.2))⁻¹) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    _ ≤ 4 * exp (2 * (l.T + 1)) ^ 2 := by
      gcongr
      exact l.inv_d_le_of_mem_box hy
    _ = _ := by rw [sq, ← exp_add]; ring_nf

theorem Level.signedWeight_le (l : Level) (hy : y ∈ l.box) (hτ : IsSign τ) :
    4 / (t y.1 ^ 2 * d (tanh y.2.2) * (1 - τ * tanh y.2.2)) ≤
      16 * exp (4 * (l.T + 1)) := by
  have ht := (t_mem (l.w_pos_of_mem_box hy)).1
  have hd := d_pos (abs_tanh_lt_one y.2.2)
  have hg := sign_gap hτ (abs_tanh_lt_one y.2.2)
  have hi : (t y.1)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ ht]
    linarith [l.half_le_t_of_mem_box hy]
  calc
    _ = 4 * ((t y.1)⁻¹) ^ 2 * ((d (tanh y.2.2))⁻¹ * (1 - τ * tanh y.2.2)⁻¹) := by
      rw [inv_pow, div_eq_mul_inv, mul_inv, mul_inv]
      ring
    _ ≤ 4 * 2 ^ 2 * (exp (2 * (l.T + 1)) * exp (2 * (l.T + 1))) := by
      gcongr
      · exact l.inv_d_le_of_mem_box hy
      · exact l.inv_sign_gap_le_of_mem_box hy hτ
    _ = _ := by rw [← exp_add]; ring_nf

theorem lintegral_le_of_signedChart (l : Level) (hτ : IsSign τ)
    {F g : Triple → ℝ} {a : ℝ} {I : ℝ≥0∞} (ha : 0 ≤ a)
    (hI : (∫⁻ q in signedChart τ '' l.box, ENNReal.ofReal (g q)) ≤ I)
    (h : ∀ y ∈ l.box, F y ≤ a * (t y.1 ^ 2 * d (tanh y.2.2) / 2 * g (signedChart τ y))) :
    (∫⁻ y in l.box, ENNReal.ofReal (F y)) ≤ ENNReal.ofReal a * I := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hI zero_le)
  rw [lintegral_image_signedChart l hτ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' l.measurableSet_box fun y hy =>
    (ENNReal.ofReal_le_ofReal (h y hy)).trans_eq ?_
  have hd := d_pos (abs_tanh_lt_one y.2.2)
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (by positivity)]

theorem Input.lintegral_angularError_symmReading_le (hf : Input f p) (l : Level) :
    (∫⁻ y in l.box, ENNReal.ofReal (angularError (Repair.symmReading f) y)) ≤
      ENNReal.ofReal (4 * exp (4 * (l.T + 1))) * A f p := by
  refine lintegral_le_of_signedChart l isSign_neg_one (by positivity)
    (hf.lintegral_M_symmReading_le (signedChart_mapsTo_Q l isSign_neg_one).image_subset) ?_
  intro y hy
  have hd := d_pos (abs_tanh_lt_one y.2.2)
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (l.angularWeight_le hy) ?_)
  · unfold angularError jetAt
    field_simp
    ring
  · exact mul_nonneg (by positivity) (le_max_right _ _)

theorem Input.lintegral_signedError_symmReading_le (hf : Input f p) (l : Level) (hτ : IsSign τ) :
    (∫⁻ y in l.box, ENNReal.ofReal (signedError (Repair.symmReading f) p τ y)) ≤
      ENNReal.ofReal (16 * exp (4 * (l.T + 1))) * A f p := by
  refine lintegral_le_of_signedChart l hτ (by positivity)
    (hf.lintegral_E_symmReading_le (signedChart_mapsTo_Q l hτ).image_subset) ?_
  intro y hy
  have ht := (t_mem (l.w_pos_of_mem_box hy)).1
  have hd := d_pos (abs_tanh_lt_one y.2.2)
  have hg := sign_gap hτ (abs_tanh_lt_one y.2.2)
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (l.signedWeight_le hy hτ) ?_)
  · simp only [signedError, jetAt]
    field_simp
    ring
  · exact mul_nonneg (by positivity) (le_max_right _ _)

theorem Input.lintegral_D_symmReading_le (hf : Input f p) (l : Level) :
    (∫⁻ y in l.box, ENNReal.ofReal (D (Repair.symmReading f) p y)) ≤
      ENNReal.ofReal (36 * exp (4 * (l.T + 1))) * A f p := by
  rw [hf.symmReading.lintegral_D_eq l]
  refine (add_le_add (hf.lintegral_angularError_symmReading_le l)
    (add_le_add (hf.lintegral_signedError_symmReading_le l isSign_neg_one)
      (hf.lintegral_signedError_symmReading_le l isSign_one))).trans_eq ?_
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end DelaunayDirect.WeakPrice.Repair
