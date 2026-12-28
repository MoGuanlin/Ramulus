module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryMeasures
public import Mathlib.Probability.Moments.Variance

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors.Grid

open MeasureTheory ProbabilityTheory

variable {n : ℕ}

theorem memLp_id_edgeLaw (i : Fin n) (p : ENNReal) :
    MemLp (fun x => x) p (edgeLaw i) :=
  memLp_of_bounded (ae_mem_Icc_edgeLaw i) continuous_id.aestronglyMeasurable p

theorem memLp_id_nodeLaw (hn : 0 < n) (i : Fin (n + 1)) (p : ENNReal) :
    MemLp (fun x => x) p (nodeLaw i) :=
  memLp_of_bounded (ae_mem_Icc_nodeLaw hn i) continuous_id.aestronglyMeasurable p

theorem integral_pow_edgeLaw (i : Fin n) (k : ℕ) :
    ∫ x, x ^ k ∂edgeLaw i =
      ((i.val + 1).ascFactorial k : ℝ) / (n + 1).ascFactorial k := by
  have hmul (x : ℝ) : edgeDensity i x * x ^ k =
      (n : ℝ) * (n - 1).choose i.val * (x ^ (i.val + k) * (1 - x) ^ (n - 1 - i.val)) := by
    rw [edgeDensity, pow_add]
    ac_rfl
  rw [integral_edgeLaw]
  simp_rw [hmul]
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow,
    show i.val + k + (n - 1 - i.val) + 1 = n + k by omega,
    ← Nat.factorial_mul_ascFactorial i.val k, ← Nat.factorial_mul_ascFactorial n k,
    Nat.cast_mul, Nat.cast_mul, ← mul_div_assoc, mul_right_comm (i.val.factorial : ℝ),
    ← mul_assoc, edgeDensity_coeff_mul_factorial, mul_div_mul_left]
  exact_mod_cast Nat.factorial_ne_zero n

theorem integral_pow_nodeLaw (hn : 0 < n) (i : Fin (n + 1)) (k : ℕ) :
    ∫ x, x ^ k ∂nodeLaw i = (i.val.ascFactorial k : ℝ) / n.ascFactorial k := by
  rcases Nat.eq_zero_or_pos i.val with h | h₀
  · have hi : i = 0 := Fin.ext h
    subst i
    rw [integral_nodeLaw_zero]
    cases k <;> simp [Nat.zero_ascFactorial]
  rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with h | h₁
  · have hi : i = Fin.last n := Fin.ext h
    subst i
    have hk : 0 < n.ascFactorial k :=
      (Nat.pow_pos hn).trans_le (Nat.pow_succ_le_ascFactorial n k)
    rw [integral_nodeLaw_last hn, one_pow, Fin.val_last, div_self (by positivity)]
  rw [nodeLaw_of_interior h₀ h₁, integral_pow_edgeLaw]
  simp only [Nat.sub_add_cancel h₀, Nat.sub_add_cancel hn]

theorem integral_id_edgeLaw (i : Fin n) :
    ∫ x, x ∂edgeLaw i = ((i.val : ℝ) + 1) / (n + 1 : ℝ) := by
  simpa [Nat.ascFactorial] using integral_pow_edgeLaw i 1

theorem integral_sq_edgeLaw (i : Fin n) :
    ∫ x, x ^ 2 ∂edgeLaw i =
      ((i.val : ℝ) + 1) * (i.val + 2 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
  rw [integral_pow_edgeLaw]
  simp only [Nat.ascFactorial, Nat.add_zero, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem integral_id_nodeLaw (hn : 0 < n) (i : Fin (n + 1)) :
    ∫ x, x ∂nodeLaw i = unitNode i := by
  simpa [Nat.ascFactorial, unitNode] using integral_pow_nodeLaw hn i 1

theorem integral_sq_nodeLaw (hn : 0 < n) (i : Fin (n + 1)) :
    ∫ x, x ^ 2 ∂nodeLaw i =
      (i.val : ℝ) * (i.val + 1 : ℝ) / ((n : ℝ) * (n + 1 : ℝ)) := by
  rw [integral_pow_nodeLaw hn]
  simp only [Nat.ascFactorial, Nat.add_zero, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem integral_label_nodeLaw (hn : 0 < n) (i : Fin (n + 1)) :
    ∫ x, 2 * x - 1 ∂nodeLaw i = labelNode i := by
  have hi := (memLp_id_nodeLaw hn i 2).integrable one_le_two
  rw [integral_sub (hi.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_id_nodeLaw hn, integral_const, probReal_univ, one_smul, labelNode]

theorem variance_edgeLaw (i : Fin n) :
    variance (fun x => x) (edgeLaw i) =
      ((i.val : ℝ) + 1) * (n - (i.val : ℝ)) / ((n + 1 : ℝ) ^ 2 * (n + 2 : ℝ)) := by
  rw [variance_eq_sub (memLp_id_edgeLaw i 2)]
  simp only [Pi.pow_apply, integral_sq_edgeLaw, integral_id_edgeLaw]
  field_simp
  ring

theorem variance_nodeLaw (hn : 0 < n) (i : Fin (n + 1)) :
    variance (fun x => x) (nodeLaw i) =
      (i.val : ℝ) * (n - (i.val : ℝ)) / ((n : ℝ) ^ 2 * (n + 1 : ℝ)) := by
  rw [variance_eq_sub (memLp_id_nodeLaw hn i 2)]
  simp only [Pi.pow_apply, integral_sq_nodeLaw hn, integral_id_nodeLaw hn, unitNode]
  field_simp
  ring

theorem integral_sub_sq_nodeLaw (hn : 0 < n) (i : Fin (n + 1)) :
    ∫ x, (x - unitNode i) ^ 2 ∂nodeLaw i =
      (i.val : ℝ) * (n - (i.val : ℝ)) / ((n : ℝ) ^ 2 * (n + 1 : ℝ)) := by
  simpa only [variance_eq_integral (memLp_id_nodeLaw hn i 2).aemeasurable,
    integral_id_nodeLaw hn] using variance_nodeLaw hn i

theorem integral_ratio_sub_one_sq_nodeLaw {i : Fin n} (hi : 0 < i.val) :
    ∫ x, ((n : ℝ) * x / i.val - 1) ^ 2 ∂nodeLaw i.castSucc =
      (n - (i.val : ℝ)) / ((i.val : ℝ) * (n + 1 : ℝ)) := by
  have hn := i.pos
  have h (x : ℝ) : ((n : ℝ) * x / i.val - 1) ^ 2 =
      ((n : ℝ) / i.val) ^ 2 * (x - unitNode i.castSucc) ^ 2 := by
    rw [← mul_pow, unitNode, Fin.val_castSucc]
    field_simp
  simp_rw [h]
  rw [integral_const_mul, integral_sub_sq_nodeLaw hn, Fin.val_castSucc]
  field_simp

theorem abs_integral_id_edgeLaw_sub_unitCenter_le (i : Fin n) :
    |(∫ x, x ∂edgeLaw i) - unitCenter i| ≤ 1 / (2 * (n : ℝ)) := by
  have hn := i.pos
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  rw [integral_id_edgeLaw, unitCenter, abs_le]
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem variance_edgeLaw_le (i : Fin n) :
    variance (fun x => x) (edgeLaw i) ≤ 1 / (4 * (n + 2 : ℝ)) := by
  rw [variance_edgeLaw]
  field_simp
  nlinarith only [sq_nonneg ((i.val : ℝ) + 1 - (n - (i.val : ℝ)))]

end DelaunayDirect.WeakPrice.IntegratedErrors.Grid
