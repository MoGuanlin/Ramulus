module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryBinomial
public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryDataComparison
public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryVariationMean
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory

variable {n : ℕ}

namespace Grid

theorem binomial_weight_error_le (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∑ i : Fin n, edgeDensity i t / n * |w (unitCenter i) - w t| ≤ 2 / Real.sqrt n := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (binomial_displacement_le hn ht)
  exact mul_le_mul_of_nonneg_left (abs_w_sub_le (cellCenter_mem_Q (i, i, i)).1 ht)
    (div_nonneg (edgeDensity_nonneg i ht) (Nat.cast_nonneg n))

theorem mean_edgeLaw_weight_error_le (hn : 0 < n) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) (hg₀ : ∀ t ∈ Icc 0 1, 0 ≤ g t) :
    1 / (n : ℝ) * ∑ i : Fin n, ∫ t, |w (unitCenter i) - w t| * g t ∂edgeLaw i ≤
      2 / Real.sqrt n * ∫ t in (0 : ℝ)..1, g t := by
  let K (i : Fin n) (t : ℝ) := edgeDensity i t * (|w (unitCenter i) - w t| * g t)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : IntervalIntegrable (K i) volume 0 1 := by
    have hc : Continuous (fun t => |w (unitCenter i) - w t|) := by unfold w; fun_prop
    exact (hg.continuousOn_mul hc.continuousOn).continuousOn_mul
      (continuous_edgeDensity i).continuousOn
  have hs : IntervalIntegrable (fun t => ∑ i, K i t) volume 0 1 := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ hi
  simp_rw [integral_edgeLaw]
  rw [← intervalIntegral.integral_finsetSum hi, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (hs.const_mul _) (hg.const_mul _) ?_
  intro t ht
  calc
    _ = (∑ i : Fin n, edgeDensity i t / n * |w (unitCenter i) - w t|) * g t := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold K
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (binomial_weight_error_le hn ht) (hg₀ t ht)

theorem cellMean_le_of_lines (hn : 0 < n) {a : Cell n → ℝ} {B : ℝ}
    (ha : ∀ j h : Fin n, 1 / (n : ℝ) * ∑ i, a (i, j, h) ≤ B) :
    cellMean a ≤ B := by
  rw [cellMean, Fintype.sum_prod_type_right, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _q : Fin n × Fin n, B * n := by
      refine Finset.sum_le_sum fun ⟨j, h⟩ _ => ?_
      simpa only [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < (n : ℝ))] using ha j h
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring

end Grid

open Grid

namespace IsWeakReading

variable {f : Params → ℝ} {V : ℝ}

theorem mean_angularErrorIntegrand_le (hf : IsWeakReading f V) (hn : 0 < n)
    {q : ℝ × ℝ} (hq : q ∈ transverseBox) :
    1 / (n : ℝ) * ∑ i : Fin n, ∫ t, angularErrorIntegrand f i (t, q) ∂edgeLaw i ≤
      8 / Real.sqrt n := by
  have hg := hf.isWeakReading_recoveryReading
  have hi := hg.intervalIntegrable_dt_Icc hq (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  refine (mean_edgeLaw_weight_error_le hn hi (fun t _ => hg.dt_nonneg hq t)).trans ?_
  calc
    _ ≤ 2 / Real.sqrt n * 4 :=
      mul_le_mul_of_nonneg_left (hg.integral_dt_le_four hq) (by positivity)
    _ = _ := by ring

theorem mean_edgeAngularError_le (hf : IsWeakReading f V) (j h : Fin n) (b : EdgeChoice) :
    1 / (n : ℝ) * ∑ i : Fin n, edgeAngularError f (i, j, h) b ≤ 8 / Real.sqrt n := by
  let μ := (nodeLaw (endpoint j b.1)).prod (nodeLaw (endpoint h b.2))
  let G (i : Fin n) (q : ℝ × ℝ) :=
    ∫ t, angularErrorIntegrand f i (t, 2 * q.1 - 1, q.2) ∂edgeLaw i
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (G i) μ :=
    (hf.integrable_angularErrorIntegrand i (endpoint j b.1) (endpoint h b.2)).integral_prod_right
  simp_rw [hf.edgeAngularError_eq_integral]
  change 1 / (n : ℝ) * (∑ i, ∫ q, G i q ∂μ) ≤ _
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  calc
    _ ≤ ∫ _q, 8 / Real.sqrt n ∂μ := by
      refine integral_mono_ae ((integrable_finsetSum _ hi).const_mul _) (integrable_const _) ?_
      filter_upwards [ae_mem_transverseBox_of_unit (ae_mem_Icc_nodeLaw j.pos (endpoint j b.1))
        (ae_mem_Icc_nodeLaw h.pos (endpoint h b.2))] with q hq
      exact hf.mean_angularErrorIntegrand_le j.pos hq
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

theorem mean_cellAngularError_le (hf : IsWeakReading f V) (j h : Fin n) :
    1 / (n : ℝ) * ∑ i : Fin n, cellAngularError f (i, j, h) ≤ 32 / Real.sqrt n := by
  calc
    _ ≤ 1 / (n : ℝ) * ∑ i : Fin n, ∑ b, edgeAngularError f (i, j, h) b :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        hf.cellAngularError_le_sum (i, j, h)) (by positivity)
    _ = ∑ b, 1 / (n : ℝ) * ∑ i : Fin n, edgeAngularError f (i, j, h) b := by
      rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _b : EdgeChoice, 8 / Real.sqrt n :=
      Finset.sum_le_sum fun b _ => hf.mean_edgeAngularError_le j h b
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, EdgeChoice, Fintype.card_prod,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

theorem cellMean_cellAngularError_le (hf : IsWeakReading f V) (hn : 0 < n) :
    cellMean (cellAngularError (n := n) f) ≤ 32 / Real.sqrt n :=
  cellMean_le_of_lines hn hf.mean_cellAngularError_le

end IsWeakReading

end DelaunayDirect.WeakPrice.IntegratedErrors
