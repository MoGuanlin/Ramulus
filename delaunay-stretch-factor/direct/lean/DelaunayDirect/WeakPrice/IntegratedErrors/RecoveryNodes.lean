module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryMoments
public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryReflection
public import DelaunayDirect.WeakPrice.IntegratedErrors.WeakLineRegularity

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory

variable {n : ℕ} {f g : Params → ℝ} {V : ℝ}

namespace Grid

def physicalParams (u : ℝ × ℝ × ℝ) : Params := (u.1, 2 * u.2.1 - 1, u.2.2)

@[fun_prop] theorem continuous_physicalParams : Continuous physicalParams := by
  unfold physicalParams
  fun_prop

theorem physicalLabel_mem {y : ℝ} (hy : y ∈ Icc 0 1) : 2 * y - 1 ∈ Icc (-1) 1 := by
  constructor <;> linarith [hy.1, hy.2]

theorem physicalParams_mem_Q {t y z : ℝ} (ht : t ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hz : z ∈ Icc 0 1) : physicalParams (t, y, z) ∈ Q :=
  ⟨ht, physicalLabel_mem hy, hz⟩

theorem ae_physicalParams_mem_Q {μ ν ρ : Measure ℝ}
    (ht : ∀ᵐ t ∂μ, t ∈ Icc 0 1) (hy : ∀ᵐ y ∂ν, y ∈ Icc 0 1) (hz : ∀ᵐ z ∂ρ, z ∈ Icc 0 1) :
    ∀ᵐ u ∂μ.prod (ν.prod ρ), physicalParams u ∈ Q := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hy),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hz)]
    with u hut huy huz
  exact physicalParams_mem_Q hut huy huz

theorem integrable_physicalParams {μ : Measure (ℝ × ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, physicalParams u ∈ Q) (hc : ContinuousOn f Q) :
    Integrable (fun u => f (physicalParams u)) μ := by
  have hQ : ∀ᵐ P ∂μ.map physicalParams, P ∈ Q :=
    (ae_map_iff continuous_physicalParams.measurable.aemeasurable measurableSet_Q).mpr hμ
  have hi : IntegrableOn f Q (μ.map physicalParams) :=
    hc.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hQ] at hi
  exact hi.comp_measurable continuous_physicalParams.measurable

abbrev nodeProduct (a : Node n) : Measure (ℝ × ℝ × ℝ) :=
  (nodeLaw a.1).prod ((nodeLaw a.2.1).prod (nodeLaw a.2.2))

def nodalAverage (f : Params → ℝ) (a : Node n) : ℝ :=
  ∫ u, f (physicalParams u) ∂nodeProduct a

theorem ae_physicalParams_mem_Q_nodeProduct (hn : 0 < n) (a : Node n) :
    ∀ᵐ u ∂nodeProduct a, physicalParams u ∈ Q :=
  ae_physicalParams_mem_Q (ae_mem_Icc_nodeLaw hn _) (ae_mem_Icc_nodeLaw hn _)
    (ae_mem_Icc_nodeLaw hn _)

theorem integrable_nodeProduct (hn : 0 < n) (hc : ContinuousOn f Q) (a : Node n) :
    Integrable (fun u => f (physicalParams u)) (nodeProduct a) :=
  integrable_physicalParams (ae_physicalParams_mem_Q_nodeProduct hn a) hc

theorem integral_label_nodeProduct (hn : 0 < n) (i j h : Fin (n + 1)) :
    ∫ u, (physicalParams u).2.1 ∂nodeProduct (i, j, h) = labelNode j := by
  simp only [nodeProduct, physicalParams]
  rw [integral_fun_snd (fun q : ℝ × ℝ => 2 * q.1 - 1), integral_fun_fst (fun y => 2 * y - 1),
    probReal_univ, probReal_univ, one_smul, one_smul, integral_label_nodeLaw hn]

theorem ae_z_eq_of_nodeLaw_eq_dirac (i j : Fin (n + 1)) {h : Fin (n + 1)} {z : ℝ}
    (hz : nodeLaw h = Measure.dirac z) : ∀ᵐ u ∂nodeProduct (i, j, h), u.2.2 = z := by
  have ha : ∀ᵐ x ∂nodeLaw h, x = z := by simp [hz]
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae ha)

end Grid

open Grid

namespace ReadingLaws

theorem nodalAverage_left (hf : ReadingLaws f V) (hn : 0 < n) (i j : Fin (n + 1)) :
    nodalAverage f (i, j, 0) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_physicalParams_mem_Q_nodeProduct hn (i, j, 0),
    ae_z_eq_of_nodeLaw_eq_dirac i j nodeLaw_zero] with u hu hz
  change f (u.1, 2 * u.2.1 - 1, u.2.2) = 0
  rw [hz]
  exact hf.left hu.1 hu.2.1

theorem nodalAverage_right (hf : ReadingLaws f V) (hn : 0 < n) (i j : Fin (n + 1)) :
    nodalAverage f (i, j, Fin.last n) = labelNode j := by
  rw [← integral_label_nodeProduct hn i j (Fin.last n)]
  apply integral_congr_ae
  filter_upwards [ae_physicalParams_mem_Q_nodeProduct hn (i, j, Fin.last n),
    ae_z_eq_of_nodeLaw_eq_dirac i j (nodeLaw_last hn)] with u hu hz
  change f (u.1, 2 * u.2.1 - 1, u.2.2) = 2 * u.2.1 - 1
  rw [hz]
  exact hf.right hu.1 hu.2.1

theorem nodalAverage_reverse (hf : ReadingLaws f V) (hc : ContinuousOn f Q)
    (hn : 0 < n) (i j h : Fin (n + 1)) :
    nodalAverage f (i, j, h) = labelNode j + nodalAverage f (i, j.rev, h.rev) := by
  have hk := integrable_nodeProduct hn (f := fun P => P.2.1) (by fun_prop) (i, j, h)
  rw [← sub_eq_iff_eq_add', ← integral_label_nodeProduct hn i j h, nodalAverage,
    ← integral_sub (integrable_nodeProduct hn hc _) hk]
  refine (integral_congr_ae ?_).trans (integral_reverse_transverse hn (nodeLaw i) j h f)
  filter_upwards [ae_physicalParams_mem_Q_nodeProduct hn (i, j, h)] with u hu
  exact sub_eq_iff_eq_add'.mpr (hf.reverse hu)

end ReadingLaws

def Grid.recoveryNodes (f : Params → ℝ) : Node n → ℝ := nodalAverage (recoveryReading f)

namespace IsWeakReading

theorem integrable_recoveryReading_nodeProduct (hf : IsWeakReading f V) (hn : 0 < n)
    (a : Node n) : Integrable (fun u => recoveryReading f (physicalParams u)) (nodeProduct a) :=
  integrable_nodeProduct hn hf.continuous_recoveryReading.continuousOn a

theorem recoveryNodes_left (hf : IsWeakReading f V) (hn : 0 < n) (i j : Fin (n + 1)) :
    recoveryNodes f (i, j, 0) = 0 :=
  hf.isWeakReading_recoveryReading.toReadingLaws.nodalAverage_left hn i j

theorem recoveryNodes_right (hf : IsWeakReading f V) (hn : 0 < n) (i j : Fin (n + 1)) :
    recoveryNodes f (i, j, Fin.last n) = labelNode j :=
  hf.isWeakReading_recoveryReading.toReadingLaws.nodalAverage_right hn i j

theorem recoveryNodes_reverse (hf : IsWeakReading f V) (hn : 0 < n) (i j h : Fin (n + 1)) :
    recoveryNodes f (i, j, h) = labelNode j + recoveryNodes f (i, j.rev, h.rev) :=
  hf.isWeakReading_recoveryReading.toReadingLaws.nodalAverage_reverse
    hf.continuous_recoveryReading.continuousOn hn i j h

end IsWeakReading

end DelaunayDirect.WeakPrice.IntegratedErrors
