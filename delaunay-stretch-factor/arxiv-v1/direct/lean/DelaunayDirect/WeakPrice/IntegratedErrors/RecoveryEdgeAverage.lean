module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryTransverseSlopes
public import DelaunayDirect.WeakPrice.IntegratedErrors.CoefficientComparison

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory

variable {n : ℕ} {f : Params → ℝ} {V : ℝ}

namespace Grid

abbrev edgeProduct (C : Cell n) : Measure (ℝ × ℝ × ℝ) :=
  (edgeLaw C.1).prod ((edgeLaw C.2.1).prod (edgeLaw C.2.2))

def edgeAverage (g : Params → ℝ) (C : Cell n) : ℝ :=
  ∫ u, g (physicalParams u) ∂edgeProduct C

theorem quasiMeasurePreserving_physicalLabel (j : Fin n) :
    QuasiMeasurePreserving (fun y => 2 * y - 1) (edgeLaw j) (volume.restrict (Icc (-1) 1)) := by
  have hd : QuasiMeasurePreserving (fun y : ℝ => 2 * y) volume volume := by
    refine ⟨(measurable_const_mul (2 : ℝ)).aemeasurable, ?_⟩
    rw [Real.map_volume_mul_left two_ne_zero]
    exact Measure.smul_absolutelyContinuous
  have ha := (measurePreserving_sub_right volume (1 : ℝ)).quasiMeasurePreserving.comp hd
  exact (ha.restrict (s := Icc 0 1) (t := Icc (-1) 1) fun _ hy => physicalLabel_mem hy).mono_left
    (edgeLaw_absolutelyContinuous_restrict j)

theorem quasiMeasurePreserving_physicalParams_edgeProduct (C : Cell n) :
    QuasiMeasurePreserving physicalParams (edgeProduct C) (volume.restrict Q) := by
  have h (i : Fin n) : QuasiMeasurePreserving id (edgeLaw i) (volume.restrict (Icc 0 1)) :=
    (QuasiMeasurePreserving.id _).mono_left (edgeLaw_absolutelyContinuous_restrict i)
  rw [Q, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  exact (h C.1).prodMap ((quasiMeasurePreserving_physicalLabel C.2.1).prodMap (h C.2.2))

theorem ae_physicalParams_mem_Q_edgeProduct (C : Cell n) :
    ∀ᵐ u ∂edgeProduct C, physicalParams u ∈ Q :=
  (quasiMeasurePreserving_physicalParams_edgeProduct C).ae (ae_restrict_mem measurableSet_Q)

theorem edgeAverage_congr {g : Params → ℝ} (C : Cell n) (h : f =ᵐ[volume.restrict Q] g) :
    edgeAverage f C = edgeAverage g C :=
  integral_congr_ae ((quasiMeasurePreserving_physicalParams_edgeProduct C).ae h)

end Grid

open Grid

def readingH (v : ℝ × ℝ) (f : Params → ℝ) (V : ℝ) (P : Params) : ℝ :=
  H v P (f P) (dt f P) (dk f P) (dz f P) V

section

variable {μ : Measure (ℝ × ℝ × ℝ)} [IsFiniteMeasure μ]

private theorem integrable_coefficient_mul (hμ : ∀ᵐ u ∂μ, physicalParams u ∈ Q)
    {a : Params → ℝ} (ha : ContinuousOn a Q) {g : ℝ × ℝ × ℝ → ℝ} (hg : Integrable g μ) :
    Integrable (fun u => a (physicalParams u) * g u) μ := by
  have hc : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn ha
  exact hg.bdd_mul (integrable_physicalParams hμ ha).aestronglyMeasurable
    (hμ.mono fun _ hu => hM _ hu)

namespace IsWeakReading

theorem integrable_weighted_dt_physicalParams (hf : IsWeakReading f V)
    (hμ : ∀ᵐ u ∂μ, physicalParams u ∈ Q) :
    Integrable (fun u => w (physicalParams u).1 * dt (recoveryReading f) (physicalParams u)) μ := by
  have hm : Measurable (fun P : Params => w P.1 * dt (recoveryReading f) P) :=
    (show Measurable (fun P : Params => w P.1) by unfold w; fun_prop).mul
      (measurable_dt hf.continuous_recoveryReading)
  have hm' := hm.comp continuous_physicalParams.measurable
  refine Integrable.of_bound hm'.aestronglyMeasurable 8 ?_
  filter_upwards [hμ] with u hu
  have ht := (hf.isWeakReading_recoveryReading.line_partial_bounds hu).1
  rw [Real.norm_of_nonneg ht.1]
  exact ht.2

theorem integrable_readingH_physicalParams (hf : IsWeakReading f V)
    (hμ : ∀ᵐ u ∂μ, physicalParams u ∈ Q) (v : ℝ × ℝ) :
    Integrable (fun u => readingH v (recoveryReading f) V (physicalParams u)) μ := by
  have hl : Continuous l := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_l t).continuousAt
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_c t).continuousAt
  have hlz : ContinuousOn (fun P : Params => l P.1 * P.2.2) Q := by fun_prop
  have hF := integrable_physicalParams hμ hf.continuous_recoveryReading.continuousOn
  have hK := hf.integrable_dk_physicalParams hμ
  have hZ := hf.integrable_dz_physicalParams hμ
  have hk := integrable_coefficient_mul hμ (a := fun P => P.2.1) (by fun_prop) hK
  have hz := integrable_coefficient_mul hμ (a := fun P => P.2.2) (by fun_prop) hZ
  have hr := integrable_coefficient_mul hμ (a := fun P => c P.1) (by fun_prop) ((hF.sub hk).sub hz)
  have hb := ((hf.integrable_weighted_dt_physicalParams hμ).add hr).add hK
  exact (((integrable_coefficient_mul hμ hlz hZ).mul_const v.1).add (hb.mul_const v.2)).sub
    ((integrable_physicalParams hμ hlz).mul_const V)

end IsWeakReading

end

theorem ae_readingH_recoveryReading (v : ℝ × ℝ) (f : Params → ℝ) (V : ℝ) :
    readingH v (recoveryReading f) V =ᵐ[volume.restrict Q] readingH v f V := by
  filter_upwards [ae_restrict_mem measurableSet_Q, ae_mem_angularStrip] with P hP hs
  have he := recoveryReading_eqOn f
  rw [readingH, readingH, he hP, dt_eqOn he hP, dk_eqOn he hP, dz_eqOn he hP,
    angularExtension_eqOn f hs, dt_angularExtension]
  simp only [dk, dz, angularExtension_of_mem f hs.1]

theorem edgeAverage_readingH_recoveryReading (C : Cell n) (v : ℝ × ℝ) (f : Params → ℝ) (V : ℝ) :
    edgeAverage (readingH v (recoveryReading f) V) C = edgeAverage (readingH v f V) C :=
  edgeAverage_congr C (ae_readingH_recoveryReading v f V)

namespace IsWeakReading

theorem integrable_readingH_edgeProduct (hf : IsWeakReading f V) (C : Cell n) (v : ℝ × ℝ) :
    Integrable (fun u => readingH v f V (physicalParams u)) (edgeProduct C) :=
  (hf.integrable_readingH_physicalParams (ae_physicalParams_mem_Q_edgeProduct C) v).congr
    ((quasiMeasurePreserving_physicalParams_edgeProduct C).ae (ae_readingH_recoveryReading v f V))

theorem ae_H_nonpos_edgeProduct (hf : IsWeakReading f V) (C : Cell n) :
    ∀ᵐ u ∂edgeProduct C, ∀ v ∈ upperSemicircle, readingH v f V (physicalParams u) ≤ 0 :=
  (quasiMeasurePreserving_physicalParams_edgeProduct C).ae hf.ae_H_nonpos

theorem edgeAverage_H_nonpos (hf : IsWeakReading f V) (C : Cell n)
    {v : ℝ × ℝ} (hv : v ∈ upperSemicircle) : edgeAverage (readingH v f V) C ≤ 0 :=
  integral_nonpos_of_ae ((hf.ae_H_nonpos_edgeProduct C).mono fun _ h => h v hv)

end IsWeakReading

theorem integral_weightedH {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (v : ℝ × ℝ) (R : Params) (V : ℝ) {F W K Z : α → ℝ}
    (hF : Integrable F μ) (hW : Integrable W μ) (hK : Integrable K μ) (hZ : Integrable Z μ) :
    Integrable (fun u => weightedH v R (F u) (W u) (K u) (Z u) V) μ ∧
    (∫ u, weightedH v R (F u) (W u) (K u) (Z u) V ∂μ) =
      weightedH v R (∫ u, F u ∂μ) (∫ u, W u ∂μ) (∫ u, K u ∂μ) (∫ u, Z u ∂μ) V := by
  unfold weightedH
  constructor
  · fun_prop
  · simp (disch := fun_prop) only [integral_sub, integral_add, integral_mul_const,
      integral_const_mul, integral_const, probReal_univ, one_smul]

namespace IsWeakReading

theorem integrable_recoveryReading_edgeProduct (hf : IsWeakReading f V) (C : Cell n) :
    Integrable (fun u => recoveryReading f (physicalParams u)) (edgeProduct C) :=
  integrable_physicalParams (ae_physicalParams_mem_Q_edgeProduct C)
    hf.continuous_recoveryReading.continuousOn

theorem integrable_weighted_dt_edgeProduct (hf : IsWeakReading f V) (C : Cell n) :
    Integrable (fun u => w (physicalParams u).1 * dt (recoveryReading f) (physicalParams u))
      (edgeProduct C) :=
  hf.integrable_weighted_dt_physicalParams (ae_physicalParams_mem_Q_edgeProduct C)

theorem integrable_dk_edgeProduct (hf : IsWeakReading f V) (C : Cell n) :
    Integrable (fun u => dk (recoveryReading f) (physicalParams u)) (edgeProduct C) :=
  hf.integrable_dk_physicalParams (ae_physicalParams_mem_Q_edgeProduct C)

theorem integrable_dz_edgeProduct (hf : IsWeakReading f V) (C : Cell n) :
    Integrable (fun u => dz (recoveryReading f) (physicalParams u)) (edgeProduct C) :=
  hf.integrable_dz_physicalParams (ae_physicalParams_mem_Q_edgeProduct C)

theorem edgeAverage_weightedH (hf : IsWeakReading f V) (C : Cell n) (v : ℝ × ℝ) (R : Params) :
    let g := recoveryReading f
    let W := fun P : Params => w P.1 * dt g P
    let G := fun P : Params => weightedH v R (g P) (W P) (dk g P) (dz g P) V
    Integrable (fun u => G (physicalParams u)) (edgeProduct C) ∧
    edgeAverage G C = weightedH v R (edgeAverage g C) (edgeAverage W C)
      (edgeAverage (dk g) C) (edgeAverage (dz g) C) V :=
  integral_weightedH v R V (hf.integrable_recoveryReading_edgeProduct C)
    (hf.integrable_weighted_dt_edgeProduct C) (hf.integrable_dk_edgeProduct C)
    (hf.integrable_dz_edgeProduct C)

end IsWeakReading

end DelaunayDirect.WeakPrice.IntegratedErrors
