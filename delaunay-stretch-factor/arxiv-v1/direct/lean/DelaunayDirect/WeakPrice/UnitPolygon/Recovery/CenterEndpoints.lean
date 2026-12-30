module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.CenterSecants
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set Function MeasureTheory Metric

variable {b : ℕ} {V t k z : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p : Center}

def reflectOffset (x : State) : State := (x.1, x.2.1, -x.2.2.1, -x.2.2.2)

theorem Ψ_reflectOffset (b : ℕ) (x : State) : Ψ b 0 (reflectOffset x) = Ψ b 0 x := by
  simp only [Ψ, reflectOffset, Prod.fst_zero, Prod.snd_zero, sub_zero]
  rw [β_η_even b, β_η_even b]

theorem integral_reflectOffset_mul_Ψ (b : ℕ) (F : State → ℝ) :
    (∫ x, F (reflectOffset x) * Ψ b 0 x) = ∫ x, F x * Ψ b 0 x := by
  have hi := MeasurePreserving.id (volume : Measure ℝ)
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hm : MeasurePreserving reflectOffset volume volume := by
    simp only [State, Measure.volume_eq_prod]
    exact hi.prod (hi.prod (hn.prod hn))
  have he : MeasurableEmbedding reflectOffset :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.id.prodMap
      (measurableEmbedding_neg.prodMap measurableEmbedding_neg))
  simpa only [Ψ_reflectOffset] using hm.integral_comp he (fun x => F x * Ψ b 0 x)

theorem integral_mul_Ψ_eq_integral_shift (b : ℕ) (p : Center) (F : State → ℝ) :
    (∫ x, F x * Ψ b p x) = ∫ x, F (x + (0, p)) * Ψ b 0 x := by
  have : Measure.IsAddHaarMeasure (volume : Measure State) := by
    simp only [State, Measure.volume_eq_prod]
    apply Measure.prod.instIsAddHaarMeasure
  rw [← integral_add_right_eq_self (fun x => F x * Ψ b p x) (0, p)]
  simp only [Ψ_add_center]

theorem integrable_k_mul_Ψ (b : ℕ) (p : Center) :
    Integrable (fun x : State => x.2.2.1 * Ψ b p x) :=
  integrable_mul_Ψ (ContinuousOn.integrableOn_compact (isCompact_enlargedBox b p) (by fun_prop))

theorem integrable_z_mul_Ψ (b : ℕ) (p : Center) :
    Integrable (fun x : State => x.2.2.2 * Ψ b p x) :=
  integrable_mul_Ψ (ContinuousOn.integrableOn_compact (isCompact_enlargedBox b p) (by fun_prop))

theorem integral_k_mul_Ψ_zero (b : ℕ) : (∫ x : State, x.2.2.1 * Ψ b 0 x) = 0 := by
  simpa only [reflectOffset, neg_mul, integral_neg, neg_eq_self] using
    integral_reflectOffset_mul_Ψ b (fun x => x.2.2.1)

theorem integral_z_mul_Ψ_zero (b : ℕ) : (∫ x : State, x.2.2.2 * Ψ b 0 x) = 0 := by
  simpa only [reflectOffset, neg_mul, integral_neg, neg_eq_self] using
    integral_reflectOffset_mul_Ψ b (fun x => x.2.2.2)

private theorem integral_add_const_mul_Ψ_zero {F : State → ℝ}
    (hi : Integrable (fun x => F x * Ψ b 0 x)) (hz : (∫ x, F x * Ψ b 0 x) = 0) (c : ℝ) :
    (∫ x, (F x + c) * Ψ b 0 x) = c := by
  simp only [add_mul]
  rw [integral_add hi ((integrable_of_integral_eq_one (integral_Ψ b 0)).const_mul c),
    hz, integral_const_mul, integral_Ψ, zero_add, mul_one]

theorem integral_k_mul_Ψ (b : ℕ) (p : Center) : (∫ x : State, x.2.2.1 * Ψ b p x) = p.2.1 := by
  rw [integral_mul_Ψ_eq_integral_shift]
  exact integral_add_const_mul_Ψ_zero (integrable_k_mul_Ψ b 0) (integral_k_mul_Ψ_zero b) _

theorem integral_z_mul_Ψ (b : ℕ) (p : Center) : (∫ x : State, x.2.2.2 * Ψ b p x) = p.2.2 := by
  rw [integral_mul_Ψ_eq_integral_shift]
  exact integral_add_const_mul_Ψ_zero (integrable_z_mul_Ψ b 0) (integral_z_mul_Ψ_zero b) _

def spatialKernel (b : ℕ) (p q : Center) : ℝ :=
  β_η b (q.1 - p.1) * (β_η b (q.2.1 - p.2.1) * β_η b (q.2.2 - p.2.2))

theorem Ψ_eq_χ_M_mul_spatialKernel (b : ℕ) (p : Center) (x : State) :
    Ψ b p x = χ_M b x.1 * spatialKernel b p x.2 := rfl

theorem integral_z_mul_spatialKernel (b : ℕ) (p : Center) :
    (∫ q : Center, q.2.2 * spatialKernel b p q) = p.2.2 := by
  have h := integral_z_mul_Ψ b p
  simp_rw [Ψ_eq_χ_M_mul_spatialKernel, mul_left_comm _ (χ_M b _)] at h
  rw [Measure.volume_eq_prod ℝ Center,
    integral_prod_mul (χ_M b) (fun q => q.2.2 * spatialKernel b p q),
    integral_χ_M, one_mul] at h
  exact h

theorem integral_z_mul_weighted_spatialKernel (b : ℕ) (p : Center) (g : ℝ → ℝ) :
    (∫ x : State, x.2.2.2 * (g x.1 * spatialKernel b p x.2)) = (∫ σ, g σ) * p.2.2 := by
  simp_rw [mul_left_comm _ (g _)]
  rw [Measure.volume_eq_prod ℝ Center,
    integral_prod_mul g (fun q => q.2.2 * spatialKernel b p q), integral_z_mul_spatialKernel]

theorem reverse_mem_centerBox (hp : (t, k, z) ∈ centerBox b) :
    (t, -k, 1 - z) ∈ centerBox b := by
  rcases hp with ⟨ht, ⟨hk, hk'⟩, hz, hz'⟩
  refine ⟨ht, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem smoothedValue_sub_k_eq_integral (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) :
    smoothedValue b Q p - p.2.1 = ∫ x : State, (valueAt Q x - x.2.2.1) * Ψ b p x := by
  simp only [sub_mul]
  rw [integral_sub (integrable_valueAt_mul_Ψ hq hb hp) (integrable_k_mul_Ψ b p),
    integral_k_mul_Ψ, smoothedValue_eq_integral hb hp]

theorem smoothedValue_reverse (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : (t, k, z) ∈ centerBox b) :
    smoothedValue b Q (t, k, z) = k + smoothedValue b Q (t, -k, 1 - z) := by
  have hr := self_subset_thickening (η_pos b) _ (reverse_mem_centerBox hp)
  rw [← sub_eq_iff_eq_add', smoothedValue_sub_k_eq_integral hq hb hp,
    integral_mul_Ψ_eq_integral_shift, smoothedValue_eq_integral_shift hb hr,
    ← integral_reflectOffset_mul_Ψ b (fun x => valueAt Q (x + (0, t, -k, 1 - z)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : Ψ b 0 x = 0
  · simp only [hx, mul_zero]
  have hm := add_center_mem_valueBox hb (self_subset_thickening (η_pos b) _ hp) hx
  rw [valueAt, hq.reverse hm.1 hm.2.1 hm.2.2.1 hm.2.2.2, add_sub_cancel_left]
  simp only [valueAt, reflectOffset, Prod.fst_add, Prod.snd_add, neg_add]
  rw [show 1 - (x.2.2.2 + z) = -x.2.2.2 + (1 - z) by ring]

theorem abs_smoothedValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) : |smoothedValue b Q p| ≤ V * p.2.2 := by
  rw [smoothedValue_eq_integral hb hp]
  calc
    _ ≤ ∫ x, |valueAt Q x * Ψ b p x| := abs_integral_le_integral_abs
    _ ≤ ∫ x : State, V * (x.2.2.2 * Ψ b p x) := by
      apply integral_mono (integrable_valueAt_mul_Ψ hq hb hp).abs
        ((integrable_z_mul_Ψ b p).const_mul V)
      intro x
      dsimp only
      rw [abs_mul, abs_of_nonneg (Ψ_nonneg b p x), ← mul_assoc]
      by_cases hx : Ψ b p x = 0
      · simp only [hx, mul_zero, le_refl]
      have hm := Ψ_support_subset_valueBox hb hp hx
      exact mul_le_mul_of_nonneg_right (hq.endpoints hm.1 hm.2.1 hm.2.2.1 hm.2.2.2).1
        (Ψ_nonneg b p x)
    _ = _ := by rw [integral_const_mul, integral_z_mul_Ψ]

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
