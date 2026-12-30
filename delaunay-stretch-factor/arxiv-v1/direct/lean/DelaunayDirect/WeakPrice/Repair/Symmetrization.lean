module

public import DelaunayDirect.WeakPrice.Repair.InputJets

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set MeasureTheory
open scoped ENNReal

variable {f : Reading} {p : ℝ}

theorem measurableSet_Q : MeasurableSet Q :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem reflectPoint_preimage_Q : reflectPoint ⁻¹' Q = Q := by
  refine Subset.antisymm ?_ reflectPoint_mapsTo_Q.subset_preimage
  intro y hy
  exact (reflectPoint_involutive y) ▸ reflectPoint_mapsTo_Q (show reflectPoint y ∈ Q from hy)

theorem measurePreserving_reflectPoint : MeasurePreserving reflectPoint volume volume := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (volume.measurePreserving_sub_left (1 : ℝ)).prod
    ((volume.measurePreserving_neg (G := ℝ)).prod (MeasurePreserving.id (volume : Measure ℝ)))

theorem measurePreserving_reflectPoint_Q :
    MeasurePreserving reflectPoint (volume.restrict Q) (volume.restrict Q) := by
  simpa only [reflectPoint_preimage_Q] using
    measurePreserving_reflectPoint.restrict_preimage measurableSet_Q

theorem Input.ae_hasJet_reflectPoint (hf : Input f p) :
    ∀ᵐ y ∂volume.restrict Q,
      HasJet f (1 - y.1) (-y.2.1) y.2.2 (jet f (1 - y.1) (-y.2.1) y.2.2) :=
  measurePreserving_reflectPoint_Q.quasiMeasurePreserving.ae hf.ae_hasJet

theorem Input.ae_symmReading_residual_le (hf : Input f p) :
    ∀ᵐ y ∂volume.restrict Q, residual (Repair.symmReading f) p y ≤
      (residual f p y + residual f p (reflectPoint y)) / 2 := by
  filter_upwards [hf.ae_hasJet, hf.ae_hasJet_reflectPoint] with y hy hy'
  exact hy.symmReading_residual_le hy' p

theorem A_eq_lintegral_residual (f : Reading) (p : ℝ) :
    A f p = ∫⁻ y in Q, ENNReal.ofReal (residual f p y) := rfl

theorem lintegral_avg_reflectPoint {F : Triple → ℝ≥0∞}
    (hF : AEMeasurable F (volume.restrict Q)) :
    (∫⁻ y in Q, (F y + F (reflectPoint y)) / 2) = ∫⁻ y in Q, F y := by
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr two_ne_zero),
    lintegral_add_left' hF, measurePreserving_reflectPoint_Q.lintegral_comp' hF,
    ← div_eq_mul_inv, ENNReal.add_div, ENNReal.add_halves]

theorem Input.A_symmReading_le (hf : Input f p) : A (Repair.symmReading f) p ≤ A f p := by
  rw [A_eq_lintegral_residual, A_eq_lintegral_residual]
  refine (lintegral_mono_ae ?_).trans_eq
    (lintegral_avg_reflectPoint hf.aemeasurable_residual.ennreal_ofReal)
  filter_upwards [hf.ae_symmReading_residual_le] with y hy
  refine (ENNReal.ofReal_le_ofReal hy).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (residual_nonneg _ _ _) (residual_nonneg _ _ _)]

theorem Input.A_eq_lintegral_E_add_lintegral_M (hf : Input f p) :
    A f p = (∫⁻ y in Q, ENNReal.ofReal (E p y.1 y.2.1 y.2.2 (jet f y.1 y.2.1 y.2.2))) +
      ∫⁻ y in Q, ENNReal.ofReal (M (jet f y.1 y.2.1 y.2.2)) := by
  rw [A, ← lintegral_add_left' hf.aemeasurable_E.ennreal_ofReal]
  exact lintegral_congr fun _ => ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)

theorem Input.lintegral_E_symmReading_le (hf : Input f p) {S : Set Triple} (hS : S ⊆ Q) :
    (∫⁻ y in S, ENNReal.ofReal
      (E p y.1 y.2.1 y.2.2 (jet (Repair.symmReading f) y.1 y.2.1 y.2.2))) ≤ A f p := by
  refine (lintegral_mono_set hS).trans (le_trans ?_ hf.A_symmReading_le)
  rw [hf.symmReading.A_eq_lintegral_E_add_lintegral_M]
  exact le_self_add

theorem Input.lintegral_M_symmReading_le (hf : Input f p) {S : Set Triple} (hS : S ⊆ Q) :
    (∫⁻ y in S, ENNReal.ofReal (M (jet (Repair.symmReading f) y.1 y.2.1 y.2.2))) ≤ A f p := by
  refine (lintegral_mono_set hS).trans (le_trans ?_ hf.A_symmReading_le)
  rw [hf.symmReading.A_eq_lintegral_E_add_lintegral_M]
  exact le_add_self

end DelaunayDirect.WeakPrice.Repair
