module

public import DelaunayDirect.WeakPrice.IntegratedErrors.FinitePrograms
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors.Grid

open Set MeasureTheory

variable {n : ℕ}

private theorem integral_pow_mul_one_sub_pow_step (a b : ℕ) :
    ((a : ℝ) + 1) * (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1)) =
      ((b : ℝ) + 1) * (∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b) := by
  have hd (x : ℝ) : HasDerivAt (fun t => t ^ (a + 1) * (1 - t) ^ (b + 1))
      (((a : ℝ) + 1) * (x ^ a * (1 - x) ^ (b + 1)) -
        ((b : ℝ) + 1) * (x ^ (a + 1) * (1 - x) ^ b)) x := by
    convert (hasDerivAt_pow (a + 1) x).fun_mul
      (((hasDerivAt_id' x).const_sub 1).fun_pow (b + 1)) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  rw [← sub_eq_zero, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
  · simp
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial : ℝ) * b.factorial / (a + b + 1).factorial := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, Nat.factorial_zero, Nat.cast_one, Nat.add_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add]
    have ha : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    field_simp
  | succ b ih =>
    apply mul_left_cancel₀ (show (a : ℝ) + 1 ≠ 0 by positivity)
    rw [integral_pow_mul_one_sub_pow_step, ih, show a + 1 + b = a + b.succ by omega,
      Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    ring

def edgeDensity (i : Fin n) (x : ℝ) : ℝ :=
  (n : ℝ) * (n - 1).choose i.val * (x ^ i.val * (1 - x) ^ (n - 1 - i.val))

@[fun_prop] theorem continuous_edgeDensity (i : Fin n) : Continuous (edgeDensity i) := by
  unfold edgeDensity
  fun_prop

theorem edgeDensity_nonneg (i : Fin n) {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ edgeDensity i x := by
  have hx₀ := hx.1
  have hx₁ := sub_nonneg.mpr hx.2
  unfold edgeDensity
  positivity

theorem edgeDensity_coeff_mul_factorial (i : Fin n) :
    (n : ℝ) * (n - 1).choose i.val * (i.val.factorial * ((n - 1 - i.val).factorial : ℝ)) =
      n.factorial := by
  norm_cast
  rw [mul_assoc, ← mul_assoc ((n - 1).choose i.val),
    Nat.choose_mul_factorial_mul_factorial (by omega), Nat.mul_factorial_pred i.pos.ne']

theorem integral_edgeDensity (i : Fin n) :
    ∫ x in (0 : ℝ)..1, edgeDensity i x = 1 := by
  unfold edgeDensity
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow,
    show i.val + (n - 1 - i.val) + 1 = n by omega, ← mul_div_assoc,
    edgeDensity_coeff_mul_factorial, div_self]
  exact_mod_cast Nat.factorial_ne_zero n

def edgeLaw (i : Fin n) : Measure ℝ :=
  (volume.restrict (Icc 0 1)).withDensity fun x => ENNReal.ofReal (edgeDensity i x)

theorem edgeLaw_absolutelyContinuous_restrict (i : Fin n) :
    edgeLaw i ≪ volume.restrict (Icc 0 1) :=
  withDensity_absolutelyContinuous _ _

theorem edgeLaw_absolutelyContinuous (i : Fin n) : edgeLaw i ≪ volume :=
  (edgeLaw_absolutelyContinuous_restrict i).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem ae_mem_Ioo_edgeLaw (i : Fin n) : ∀ᵐ x ∂edgeLaw i, x ∈ Ioo 0 1 := by
  have h := edgeLaw_absolutelyContinuous_restrict i
  rw [← restrict_Ioo_eq_restrict_Icc] at h
  exact h.ae_le (ae_restrict_mem measurableSet_Ioo)

theorem ae_mem_Icc_edgeLaw (i : Fin n) : ∀ᵐ x ∂edgeLaw i, x ∈ Icc 0 1 :=
  (ae_mem_Ioo_edgeLaw i).mono fun _ hx => Ioo_subset_Icc_self hx

private theorem edgeDensity_smul_ae (i : Fin n) (g : ℝ → ℝ) :
    (fun x => (ENNReal.ofReal (edgeDensity i x)).toReal • g x)
      =ᵐ[volume.restrict (Icc 0 1)] fun x => edgeDensity i x * g x := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [ENNReal.toReal_ofReal (edgeDensity_nonneg i hx), smul_eq_mul]

theorem integrable_edgeLaw_iff (i : Fin n) {g : ℝ → ℝ} :
    Integrable g (edgeLaw i) ↔
      IntervalIntegrable (fun x => edgeDensity i x * g x) volume 0 1 := by
  rw [edgeLaw, integrable_withDensity_iff_integrable_smul'
    (continuous_edgeDensity i).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact integrable_congr (edgeDensity_smul_ae i g)

theorem integrable_edgeLaw (i : Fin n) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    Integrable g (edgeLaw i) :=
  (integrable_edgeLaw_iff i).mpr (hg.continuousOn_mul (continuous_edgeDensity i).continuousOn)

theorem integral_edgeLaw (i : Fin n) (g : ℝ → ℝ) :
    ∫ x, g x ∂edgeLaw i = ∫ x in (0 : ℝ)..1, edgeDensity i x * g x := by
  rw [edgeLaw, integral_withDensity_eq_integral_toReal_smul
    (continuous_edgeDensity i).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
  exact integral_congr_ae (edgeDensity_smul_ae i g)

instance (i : Fin n) : IsProbabilityMeasure (edgeLaw i) := by
  rw [isProbabilityMeasure_iff_real]
  simpa only [integral_const, smul_eq_mul, mul_one, integral_edgeDensity] using
    integral_edgeLaw i (fun _ => 1)

def nodeLaw (i : Fin (n + 1)) : Measure ℝ :=
  if hi : 0 < i.val ∧ i.val < n then
    edgeLaw (n := n - 1) ⟨i.val - 1, by omega⟩
  else Measure.dirac (unitNode i)

@[simp] theorem nodeLaw_zero : nodeLaw (0 : Fin (n + 1)) = Measure.dirac 0 := by
  simp [nodeLaw]

theorem nodeLaw_last (hn : 0 < n) : nodeLaw (Fin.last n) = Measure.dirac 1 := by
  simp [nodeLaw, unitNode_last hn]

theorem nodeLaw_of_interior {i : Fin (n + 1)} (h₀ : 0 < i.val) (h₁ : i.val < n) :
    nodeLaw i = edgeLaw (n := n - 1) ⟨i.val - 1, by omega⟩ :=
  dite_eq_left ⟨h₀, h₁⟩

instance (i : Fin (n + 1)) : IsProbabilityMeasure (nodeLaw i) := by
  unfold nodeLaw
  split <;> infer_instance

theorem ae_mem_Icc_nodeLaw (hn : 0 < n) (i : Fin (n + 1)) :
    ∀ᵐ x ∂nodeLaw i, x ∈ Icc 0 1 := by
  unfold nodeLaw
  split
  · exact ae_mem_Icc_edgeLaw _
  · exact (ae_dirac_iff measurableSet_Icc).mpr (unitNode_mem hn i)

theorem integral_nodeLaw_zero (g : ℝ → ℝ) :
    ∫ x, g x ∂nodeLaw (0 : Fin (n + 1)) = g 0 := by
  rw [nodeLaw_zero, integral_dirac]

theorem integral_nodeLaw_last (hn : 0 < n) (g : ℝ → ℝ) :
    ∫ x, g x ∂nodeLaw (Fin.last n) = g 1 := by
  rw [nodeLaw_last hn, integral_dirac]

end DelaunayDirect.WeakPrice.IntegratedErrors.Grid
