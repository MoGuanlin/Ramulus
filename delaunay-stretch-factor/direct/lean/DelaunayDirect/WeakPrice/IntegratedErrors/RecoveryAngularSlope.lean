module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryEdgeIdentity
public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryNodes

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory

variable {n : ℕ} {f : Params → ℝ} {V : ℝ}

namespace Grid

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : Fin (n + 1) → α → ℝ}

theorem integrable_forwardSlope (x : Fin (n + 1) → ℝ) (i : Fin n)
    (hg : ∀ a, Integrable (g a) μ) :
    Integrable (fun q => forwardSlope x (fun a => g a q) i) μ :=
  ((hg i.succ).sub (hg i.castSucc)).div_const _

theorem integral_forwardSlope (x : Fin (n + 1) → ℝ) (i : Fin n)
    (hg : ∀ a, Integrable (g a) μ) :
    ∫ q, forwardSlope x (fun a => g a q) i ∂μ =
      forwardSlope x (fun a => ∫ q, g a q ∂μ) i := by
  simp only [forwardSlope, integral_div, integral_sub (hg i.succ) (hg i.castSucc)]

end

theorem ae_mem_transverseBox_of_unit {μ ν : Measure ℝ}
    (hy : ∀ᵐ y ∂μ, y ∈ Icc 0 1) (hz : ∀ᵐ z ∂ν, z ∈ Icc 0 1) :
    ∀ᵐ q ∂μ.prod ν, (2 * q.1 - 1, q.2) ∈ transverseBox := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hy,
    Measure.quasiMeasurePreserving_snd.ae hz] with q hq₁ hq₂
  exact ⟨physicalLabel_mem hq₁, hq₂⟩

abbrev tEdgeProduct (i : Fin n) (j h : Fin (n + 1)) : Measure (ℝ × ℝ × ℝ) :=
  (edgeLaw i).prod ((nodeLaw j).prod (nodeLaw h))

theorem ae_physicalParams_mem_Q_tEdgeProduct (i : Fin n) (j h : Fin (n + 1)) :
    ∀ᵐ u ∂tEdgeProduct i j h, physicalParams u ∈ Q :=
  ae_physicalParams_mem_Q (ae_mem_Icc_edgeLaw i) (ae_mem_Icc_nodeLaw i.pos j)
    (ae_mem_Icc_nodeLaw i.pos h)

end Grid

open Grid

namespace IsWeakReading

theorem dt_recoveryReading_edgeLaw (hf : IsWeakReading f V) (i : Fin n)
    {q : ℝ × ℝ} (hq : q ∈ transverseBox) :
    Integrable (fun t => dt (recoveryReading f) (t, q)) (edgeLaw i) ∧
    (∫ t, dt (recoveryReading f) (t, q) ∂edgeLaw i) =
      forwardSlope unitNode (fun a => ∫ t, recoveryReading f (t, q) ∂nodeLaw a) i := by
  have ha := hf.isWeakReading_recoveryReading.absolutelyContinuousOnInterval_t_of_continuousOn
    hf.continuous_recoveryReading.continuousOn hq
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  exact ⟨integrable_lineDeriv_edgeLaw i ha, (forwardSlope_integral_nodeLaw i ha).symm⟩

theorem integrable_dt_edgeLaw_prod (hf : IsWeakReading f V) (i : Fin n)
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hy : ∀ᵐ y ∂μ, y ∈ Icc 0 1) (hz : ∀ᵐ z ∂ν, z ∈ Icc 0 1) :
    Integrable (fun u => dt (recoveryReading f) (physicalParams u))
      ((edgeLaw i).prod (μ.prod ν)) := by
  have hm := (measurable_dt hf.continuous_recoveryReading).comp continuous_physicalParams.measurable
  have hq := ae_mem_transverseBox_of_unit hy hz
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact hq.mono fun _ h => (hf.dt_recoveryReading_edgeLaw i h).1
  · have hi (a : Fin (n + 1)) := integrable_physicalParams
      (ae_physicalParams_mem_Q (ae_mem_Icc_nodeLaw i.pos a) hy hz)
      hf.continuous_recoveryReading.continuousOn
    apply (integrable_forwardSlope unitNode i (fun a => (hi a).integral_prod_right)).congr
    filter_upwards [hq] with q h
    refine (hf.dt_recoveryReading_edgeLaw i h).2.symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun t =>
      (Real.norm_of_nonneg (hf.isWeakReading_recoveryReading.dt_nonneg h t)).symm)

theorem integrable_dt_tEdgeProduct (hf : IsWeakReading f V) (i : Fin n) (j h : Fin (n + 1)) :
    Integrable (fun u => dt (recoveryReading f) (physicalParams u)) (tEdgeProduct i j h) :=
  hf.integrable_dt_edgeLaw_prod i (ae_mem_Icc_nodeLaw i.pos j) (ae_mem_Icc_nodeLaw i.pos h)

theorem tSlope_recoveryNodes (hf : IsWeakReading f V) (i : Fin n) (j h : Fin (n + 1)) :
    tSlope (recoveryNodes f) i j h =
      ∫ u, dt (recoveryReading f) (physicalParams u) ∂tEdgeProduct i j h := by
  have hi (a : Fin (n + 1)) := hf.integrable_recoveryReading_nodeProduct i.pos (a, j, h)
  rw [integral_prod_symm _ (hf.integrable_dt_tEdgeProduct i j h)]
  calc
    _ = forwardSlope unitNode (fun a =>
        ∫ q, ∫ t, recoveryReading f (physicalParams (t, q)) ∂nodeLaw a
          ∂(nodeLaw j).prod (nodeLaw h)) i :=
      congrArg (fun g => forwardSlope unitNode g i) (funext fun a => integral_prod_symm _ (hi a))
    _ = _ := by
      rw [← integral_forwardSlope unitNode i (fun a => (hi a).integral_prod_right)]
      apply integral_congr_ae
      filter_upwards [ae_mem_transverseBox_of_unit (ae_mem_Icc_nodeLaw i.pos j)
        (ae_mem_Icc_nodeLaw i.pos h)] with q hq
      exact (hf.dt_recoveryReading_edgeLaw i hq).2.symm

theorem cellT_recoveryNodes (hf : IsWeakReading f V) (C : Cell n) (b : EdgeChoice) :
    cellT (recoveryNodes f) C b =
      ∫ u, dt (recoveryReading f) (physicalParams u)
        ∂tEdgeProduct C.1 (endpoint C.2.1 b.1) (endpoint C.2.2 b.2) :=
  hf.tSlope_recoveryNodes C.1 (endpoint C.2.1 b.1) (endpoint C.2.2 b.2)

theorem tSlope_recoveryNodes_nonneg (hf : IsWeakReading f V) (i : Fin n)
    (j h : Fin (n + 1)) : 0 ≤ tSlope (recoveryNodes f) i j h := by
  rw [hf.tSlope_recoveryNodes]
  apply integral_nonneg_of_ae
  filter_upwards [ae_physicalParams_mem_Q_tEdgeProduct i j h] with u hu
  exact hf.isWeakReading_recoveryReading.dt_nonneg hu.2 u.1

theorem neg_cellT_recoveryNodes_le_zero (hf : IsWeakReading f V) (C : Cell n) (b : EdgeChoice) :
    -cellT (recoveryNodes f) C b ≤ 0 :=
  neg_nonpos.mpr (hf.tSlope_recoveryNodes_nonneg C.1 (endpoint C.2.1 b.1) (endpoint C.2.2 b.2))

end IsWeakReading

end DelaunayDirect.WeakPrice.IntegratedErrors
