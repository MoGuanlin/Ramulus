module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Matrix

section Rows
variable {R : Type*} [CommRing R]

def affineRows (u v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  .of fun i => ![1, u i, v i]

def circleRows (u v : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  .of fun i => ![1, u i, v i, u i ^ 2 + v i ^ 2]

theorem affineRows_mulVec (u v w : Fin 3 → R) (i : Fin 3) :
    (affineRows u v *ᵥ w) i = w 0 + w 1 * u i + w 2 * v i := by
  simp [affineRows, mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

theorem circleRows_mulVec (u v w : Fin 4 → R) (i : Fin 4) :
    (circleRows u v *ᵥ w) i = w 0 + w 1 * u i + w 2 * v i + w 3 * (u i ^ 2 + v i ^ 2) := by
  simp [circleRows, mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

theorem cast_det_affineRows (u v : Fin 3 → ℤ) :
    ((affineRows u v).det : R) = (affineRows (fun i => (u i : R)) (fun i => (v i : R))).det := by
  rw [Int.cast_det]
  congr 1
  ext i j
  fin_cases j <;> simp [affineRows]

theorem cast_det_circleRows (u v : Fin 4 → ℤ) :
    ((circleRows u v).det : R) = (circleRows (fun i => (u i : R)) (fun i => (v i : R))).det := by
  rw [Int.cast_det]
  congr 1
  ext i j
  fin_cases j <;> simp [circleRows]

end Rows

section Roots
open Polynomial
variable {K : Type*} [Field K]

private def quadratic (a b c : K) : K[X] := C a + C b * X + C c * X ^ 2

private theorem quadratic_degree (a b c : K) : (quadratic a b c).natDegree ≤ 2 :=
  natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
    ((natDegree_C_mul_le ..).trans (natDegree_X_pow_le _))

private theorem quadratic_zeros {n : ℕ} (hn : 2 < n) {z : Fin n → K}
    (hz : Function.Injective z) {a b c : K} (h : ∀ i, a + b * z i + c * z i ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hp : quadratic a b c = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hz
    · intro i
      simpa [quadratic] using h i
    · rw [Fintype.card_fin]
      exact (quadratic_degree ..).trans_lt hn
  have hc (j : ℕ) := congrArg (fun p : K[X] => p.coeff j) hp
  simpa [quadratic, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] using
    And.intro (hc 0) (And.intro (hc 1) (hc 2))

private theorem sum_roots_quartic {z : Fin 4 → K} (hz : Function.Injective z)
    {q : K[X]} (hq : q.natDegree ≤ 2) (h : ∀ i, z i ^ 4 + q.eval (z i) = 0) :
    ∑ i, z i = 0 := by
  let p := X ^ 4 + q
  let g := ∏ i, (X - C (z i))
  have hm : IsMonicOfDegree p 4 :=
    (isMonicOfDegree_X_pow K 4).add_right (hq.trans_lt (by decide))
  have hg : IsMonicOfDegree g 4 := ⟨by simp [g], monic_prod_X_sub_C ..⟩
  have he : p = g := by
    apply sub_eq_zero.mp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hz
    · intro i
      have hgi : g.eval (z i) = 0 := by
        unfold g
        rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      simp [hgi, p, h i]
    · rw [Fintype.card_fin]
      exact hm.natDegree_sub_lt (by decide) hg
  have hc : g.coeff 3 = -∑ i, z i := by
    simpa [g] using prod_X_sub_C_coeff_card_pred Finset.univ z (by simp)
  rw [← he] at hc
  have hq₃ : q.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by decide))
  simpa [p, coeff_X_pow, hq₃] using hc.symm

theorem det_affineRows_parabola {z : Fin 3 → K} (hz : Function.Injective z) :
    (affineRows z (fun i => z i ^ 2)).det ≠ 0 := by
  intro he
  obtain ⟨w, hw, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hz' (i : Fin 3) : w 0 + w 1 * z i + w 2 * z i ^ 2 = 0 := by
    simpa only [affineRows_mulVec, Pi.zero_apply] using congrFun h i
  obtain ⟨h₀, h₁, h₂⟩ := quadratic_zeros (by decide) hz hz'
  apply hw
  funext i
  fin_cases i <;> assumption

theorem det_circleRows_parabola {z : Fin 4 → K} (hz : Function.Injective z)
    (hs : ∑ i, z i ≠ 0) : (circleRows z (fun i => z i ^ 2)).det ≠ 0 := by
  intro he
  obtain ⟨w, hw, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hz' (i : Fin 4) :
      w 0 + w 1 * z i + w 2 * z i ^ 2 + w 3 * (z i ^ 2 + z i ^ 4) = 0 := by
    simpa only [circleRows_mulVec, ← pow_mul, Pi.zero_apply] using congrFun h i
  by_cases hd : w 3 = 0
  · simp only [hd, zero_mul, add_zero] at hz'
    obtain ⟨h₀, h₁, h₂⟩ := quadratic_zeros (by decide) hz hz'
    apply hw
    funext i
    fin_cases i <;> assumption
  apply hs
  apply sum_roots_quartic hz (quadratic_degree (w 0 / w 3) (w 1 / w 3) ((w 2 + w 3) / w 3))
  intro i
  apply mul_left_cancel₀ hd
  simp only [quadratic, eval_add, eval_mul, eval_pow, eval_X, eval_C, mul_zero]
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hd,
    mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd]
  convert hz' i using 1
  ring

end Roots
end DelaunayChains.IntegerCoordinates
