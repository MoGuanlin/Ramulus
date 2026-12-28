module

public import DelaunayDirect.WeakPrice.Repair.Symmetrization
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set MeasureTheory

variable {τ p : ℝ} {f : Reading}

def Level.box (l : Level) : Set Triple :=
  Icc l.s 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-l.T - 1) (l.T + 1)

theorem Level.isCompact_box (l : Level) : IsCompact l.box :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem Level.measurableSet_box (l : Level) : MeasurableSet l.box :=
  l.isCompact_box.measurableSet

theorem Level.s_pos (l : Level) : 0 < l.s := by
  unfold Level.s Level.ε
  positivity

theorem Level.w_pos_of_mem_box (l : Level) {y : Triple} (hy : y ∈ l.box) : 0 < y.1 :=
  l.s_pos.trans_le hy.1.1

theorem isSign_neg_one : IsSign (-1) := Or.inl rfl

theorem isSign_one : IsSign 1 := Or.inr rfl

theorem IsSign.abs_neg_mul (hτ : IsSign τ) (a : ℝ) : |-τ * a| = |a| := by
  rcases hτ with rfl | rfl <;> simp

theorem IsSign.neg_mul_neg_mul (hτ : IsSign τ) (a : ℝ) : -τ * (-τ * a) = a := by
  rcases hτ with rfl | rfl <;> simp

theorem r_z (R : ℝ) : r (z R) = R := by
  unfold r z
  ring

def signedChart (τ : ℝ) (y : Triple) : Triple :=
  (t y.1, -τ * y.2.1, z (-τ * tanh y.2.2))

def signedChartInv (τ : ℝ) (q : Triple) : Triple :=
  (q.1⁻¹ - 1, -τ * q.2.1, u (-τ * r q.2.2))

theorem signedChart_mapsTo_Q (l : Level) (hτ : IsSign τ) : MapsTo (signedChart τ) l.box Q := by
  intro y hy
  refine ⟨Ioo_subset_Icc_self (t_mem (l.w_pos_of_mem_box hy)), abs_le.mp ?_, z_mem ?_⟩
  · rw [signedChart, hτ.abs_neg_mul]
    exact abs_le.mpr hy.2.1
  · rw [hτ.abs_neg_mul]
    exact (abs_tanh_lt_one _).le

theorem signedChart_leftInverse (hτ : IsSign τ) :
    Function.LeftInverse (signedChartInv τ) (signedChart τ) := by
  intro y
  simp only [signedChartInv, signedChart, t, one_div, inv_inv, add_sub_cancel_left,
    r_z, hτ.neg_mul_neg_mul, u, artanh_tanh]

theorem measurable_tanh : Measurable Real.tanh :=
  (show Differentiable ℝ Real.tanh from fun U => (hasDerivAt_tanh U).differentiableAt)
    |>.continuous.measurable

attribute [local fun_prop] measurable_tanh

theorem measurable_signedChart (τ : ℝ) : Measurable (signedChart τ) := by
  unfold signedChart t z
  fun_prop

theorem differentiableOn_signedChartInv (l : Level) (hτ : IsSign τ) :
    DifferentiableOn ℝ (signedChartInv τ) (signedChart τ '' l.box) := by
  rintro _ ⟨y, hy, rfl⟩
  have ht : (signedChart τ y).1 ≠ 0 := (t_mem (l.w_pos_of_mem_box hy)).1.ne'
  have hr : |-τ * r (signedChart τ y).2.2| < 1 := by
    rw [signedChart, r_z, hτ.neg_mul_neg_mul]
    exact abs_tanh_lt_one _
  apply DifferentiableAt.differentiableWithinAt
  unfold signedChartInv
  refine DifferentiableAt.prodMk (by fun_prop (disch := exact ht))
    (DifferentiableAt.prodMk (by fun_prop) ?_)
  exact (hasDerivAt_u hr).differentiableAt.comp (f := fun q : Triple => -τ * r q.2.2) _
    (by unfold r; fun_prop)

theorem volume_triple_isAddHaarMeasure : (volume : Measure Triple).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  infer_instance

theorem quasiMeasurePreserving_signedChart (l : Level) (hτ : IsSign τ) :
    QuasiMeasurePreserving (signedChart τ) (volume.restrict l.box) (volume.restrict Q) := by
  have := volume_triple_isAddHaarMeasure
  refine ⟨(measurable_signedChart τ).aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro S hS hnull
  rw [Measure.restrict_apply hS] at hnull
  rw [Measure.map_apply (measurable_signedChart τ) hS, Measure.restrict_apply' l.measurableSet_box,
    ← (signedChart_leftInverse hτ).image_image (signedChart τ ⁻¹' S ∩ l.box),
    image_preimage_inter]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((differentiableOn_signedChartInv l hτ).mono inter_subset_right)
    (measure_mono_null (inter_subset_inter_right S (signedChart_mapsTo_Q l hτ).image_subset) hnull)

def jetAt (f : Reading) (y : Triple) : Jet := jet f y.1 y.2.1 y.2.2

def coneExcess (τ p W k R : ℝ) (Y : Jet) : ℝ :=
  max (cone (x W * v k R Y) (C τ W k R Y) - x W * p) 0

def signedError (f : Reading) (p τ : ℝ) (y : Triple) : ℝ :=
  let q := signedChart τ y
  2 * E p q.1 q.2.1 q.2.2 (jetAt f q) / (1 - τ * tanh y.2.2)

def angularError (f : Reading) (y : Triple) : ℝ :=
  2 * t y.1 ^ 2 * M (jetAt f (signedChart (-1) y)) / d (tanh y.2.2)

theorem signedChart_neg_one (y : Triple) :
    signedChart (-1) y = (t y.1, y.2.1, z (tanh y.2.2)) := by
  simp [signedChart]

theorem Input.ae_normalizeJet (hf : Input f p) (l : Level) (hτ : IsSign τ) :
    ∀ᵐ y ∂volume.restrict l.box,
      let J := jetAt f (signedChart τ y)
      HasJet (P f) y.1 y.2.1 y.2.2 (normalizeJet τ y.1 y.2.1 (tanh y.2.2) J) ∧
      J.d₂ ∈ Icc 0 1 ∧ |J.d₃| ≤ p := by
  have hq := quasiMeasurePreserving_signedChart l hτ
  filter_upwards [ae_restrict_mem l.measurableSet_box, hq.ae ae_mem_interior_Q,
    hq.ae hf.ae_hasJet, hq.ae hf.ae_transverse_bounds] with y hy hi hj hb
  rw [interior_Q] at hi
  have hk : |y.2.1| < 1 := by
    rw [← hτ.abs_neg_mul y.2.1]
    exact abs_lt.mpr hi.2.1
  exact ⟨hj.normalize hf hτ (l.w_pos_of_mem_box hy) hk, hb⟩

theorem Input.ae_signed_residuals (hf : Input f p) (l : Level) (hτ : IsSign τ) :
    ∀ᵐ y ∂volume.restrict l.box,
      let Y := jetAt (P f) y
      let R := tanh y.2.2
      HasJet (P f) y.1 y.2.1 y.2.2 Y ∧ |v y.2.1 R Y| ≤ p ∧ 0 ≤ G τ R Y ∧
      coneExcess τ p y.1 y.2.1 R Y = signedError f p τ y ∧
      max Y.d₁ 0 = 2 * t y.1 ^ 2 * M (jetAt f (signedChart τ y)) / d R := by
  filter_upwards [ae_restrict_mem l.measurableSet_box, hf.ae_normalizeJet l hτ] with y hy h
  obtain ⟨hY, hk, hz⟩ := h
  have hr := abs_tanh_lt_one y.2.2
  let J := jetAt f (signedChart τ y)
  obtain ⟨hv, hg⟩ := normalizeJet_transverse hr hτ y.1 y.2.1 J
  have he : jetAt (P f) y = normalizeJet τ y.1 y.2.1 (tanh y.2.2) J := hY.jet_eq
  dsimp only
  rw [he]
  refine ⟨hY, ?_, ?_, residual_identities (l.w_pos_of_mem_box hy) hr hτ y.2.1 p J⟩
  · rwa [hv, hτ.abs_neg_mul]
  · rw [← mul_nonneg_iff_of_pos_left (sign_gap hτ hr), hg]
    exact mul_nonneg zero_le_two hk.1

theorem Input.ae_normalized_residuals (hf : Input f p) (l : Level) :
    ∀ᵐ y ∂volume.restrict l.box,
      let Y := jetAt (P f) y
      let R := tanh y.2.2
      HasJet (P f) y.1 y.2.1 y.2.2 Y ∧ |v y.2.1 R Y| ≤ p ∧ max Y.d₁ 0 = angularError f y ∧
      ∀ τ, IsSign τ → 0 ≤ G τ R Y ∧
        coneExcess τ p y.1 y.2.1 R Y = signedError f p τ y := by
  filter_upwards [hf.ae_signed_residuals l isSign_neg_one,
    hf.ae_signed_residuals l isSign_one] with y hm hp
  obtain ⟨hY, hv, hGm, hEm, hM⟩ := hm
  obtain ⟨_, _, hGp, hEp, _⟩ := hp
  refine ⟨hY, hv, hM, ?_⟩
  rintro τ (rfl | rfl)
  · exact ⟨hGm, hEm⟩
  · exact ⟨hGp, hEp⟩

def D (f : Reading) (p : ℝ) (y : Triple) : ℝ :=
  let Y := jetAt (P f) y
  let R := tanh y.2.2
  max Y.d₁ 0 + (coneExcess (-1) p y.1 y.2.1 R Y + coneExcess 1 p y.1 y.2.1 R Y)

theorem D_nonneg (f : Reading) (p : ℝ) (y : Triple) : 0 ≤ D f p y :=
  add_nonneg (le_max_right _ _) (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem angularError_nonneg (f : Reading) (y : Triple) : 0 ≤ angularError f y :=
  div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (le_max_right _ _))
    (d_pos (abs_tanh_lt_one _)).le

theorem signedError_nonneg (f : Reading) (p : ℝ) (hτ : IsSign τ) (y : Triple) :
    0 ≤ signedError f p τ y :=
  div_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (sign_gap hτ (abs_tanh_lt_one _)).le

theorem Input.ae_D_eq (hf : Input f p) (l : Level) :
    D f p =ᵐ[volume.restrict l.box] fun y =>
      angularError f y + (signedError f p (-1) y + signedError f p 1 y) := by
  filter_upwards [hf.ae_normalized_residuals l] with y hy
  obtain ⟨_, _, hM, hE⟩ := hy
  exact congrArg₂ (· + ·) hM
    (congrArg₂ (· + ·) (hE (-1) isSign_neg_one).2 (hE 1 isSign_one).2)

theorem Input.aemeasurable_angularError (hf : Input f p) (l : Level) :
    AEMeasurable (angularError f) (volume.restrict l.box) := by
  have hM := hf.aemeasurable_M.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_signedChart l isSign_neg_one)
  have ht : Measurable (fun y : Triple => 2 * t y.1 ^ 2) := by unfold t; fun_prop
  have hd : Measurable (fun y : Triple => d (tanh y.2.2)) := by unfold d; fun_prop
  exact (ht.aemeasurable.mul hM).div hd.aemeasurable

theorem Input.aemeasurable_signedError (hf : Input f p) (l : Level) (hτ : IsSign τ) :
    AEMeasurable (signedError f p τ) (volume.restrict l.box) := by
  have hE := hf.aemeasurable_E.comp_quasiMeasurePreserving (quasiMeasurePreserving_signedChart l hτ)
  have hg : Measurable (fun y : Triple => 1 - τ * tanh y.2.2) := by fun_prop
  exact (hE.const_mul 2).div hg.aemeasurable

theorem Input.aemeasurable_D (hf : Input f p) (l : Level) :
    AEMeasurable (D f p) (volume.restrict l.box) :=
  ((hf.aemeasurable_angularError l).add
    ((hf.aemeasurable_signedError l isSign_neg_one).add
      (hf.aemeasurable_signedError l isSign_one))).congr (hf.ae_D_eq l).symm

theorem Input.lintegral_D_eq (hf : Input f p) (l : Level) :
    (∫⁻ y in l.box, ENNReal.ofReal (D f p y)) =
      (∫⁻ y in l.box, ENNReal.ofReal (angularError f y)) +
      ((∫⁻ y in l.box, ENNReal.ofReal (signedError f p (-1) y)) +
       (∫⁻ y in l.box, ENNReal.ofReal (signedError f p 1 y))) := by
  rw [← lintegral_add_left' (hf.aemeasurable_signedError l isSign_neg_one).ennreal_ofReal,
    ← lintegral_add_left' (hf.aemeasurable_angularError l).ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [hf.ae_D_eq l] with y hy
  have hn := signedError_nonneg f p isSign_neg_one y
  have h₁ := signedError_nonneg f p isSign_one y
  rw [hy, ENNReal.ofReal_add (angularError_nonneg f y) (add_nonneg hn h₁),
    ENNReal.ofReal_add hn h₁]

end DelaunayDirect.WeakPrice.Repair
