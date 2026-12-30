module

public import DelaunayDirect.DelaunayCompletion.RationalElimination
public import DelaunayDirect.DelaunayCompletion.RootBisection
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Polynomial ReducedPowers

variable {p q : ℚ[X]} {x y : ℝ}

structure Annihilates (p : ℚ[X]) (x : ℝ) : Prop where
  ne_zero : p ≠ 0
  root : aeval x p = 0

theorem Annihilates.natDegree_pos (h : Annihilates p x) : 0 < p.natDegree :=
  natDegree_pos_of_aeval_root h.ne_zero h.root
    ((injective_iff_map_eq_zero _).mp (algebraMap ℚ ℝ).injective)

namespace Annihilator

def fromCoeffs (cs : List ℚ) : ℚ[X] := ofFn _ cs.get

theorem fromCoeffs_eq (cs : List ℚ) : fromCoeffs cs = ofCoeffList cs := by
  ext i
  rw [fromCoeffs, coeff_ofCoeffList, List.getD_eq_getElem?_getD]
  rcases lt_or_ge i cs.length with h | h
  · rw [ofFn_coeff_eq_val_of_lt _ h, List.getElem?_eq_getElem h]
    rfl
  · rw [ofFn_coeff_eq_zero_of_ge _ h, List.getElem?_eq_none h]
    rfl

def binary (p q : ℚ[X]) (op : Op) : ℚ[X] := ofFn _ (coefficients p q op)

theorem coeff_binary (p q : ℚ[X]) (op : Op) (k : Fin (p.natDegree * q.natDegree + 1)) :
    (binary p q op).coeff k.val = coefficients p q op k :=
  ofFn_coeff_eq_val_of_lt _ k.isLt

theorem natDegree_binary_le (p q : ℚ[X]) (op : Op) :
    (binary p q op).natDegree ≤ p.natDegree * q.natDegree :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos _) (coefficients p q op))

theorem monic_binary (p q : ℚ[X]) (op : Op) : (binary p q op).Monic := by
  obtain ⟨i, hi, ht⟩ := coefficients_leading p q op
  refine monic_of_natDegree_le_of_coeff_eq_one i.val ?_ ((coeff_binary p q op i).trans hi)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rcases lt_or_ge j (p.natDegree * q.natDegree + 1) with h | h
  · exact (coeff_binary p q op ⟨j, h⟩).trans (ht _ hj)
  · exact ofFn_coeff_eq_zero_of_ge _ h

theorem binary_ne_zero (p q : ℚ[X]) (op : Op) : binary p q op ≠ 0 :=
  (monic_binary p q op).ne_zero

theorem aeval_combination (hp : Annihilates p x) (hq : Annihilates q y)
    (op : Op) {n : ℕ} (c : Fin n → ℚ) :
    aeval (op.apply x y) (ofFn n c) =
      evaluate p q x y (∑ k, c k • representative p q op k.val) := by
  rw [ofFn_eq_sum_monomial, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aeval_monomial, map_smul, Rat.smul_def,
    evaluate_representative hp.ne_zero hp.root hq.ne_zero hq.root]
  rfl

theorem aeval_binary (hp : Annihilates p x) (hq : Annihilates q y) (op : Op) :
    aeval (op.apply x y) (binary p q op) = 0 := by
  rw [binary, aeval_combination hp hq, sum_representatives, map_zero]

def reciprocal (p : ℚ[X]) : ℚ[X] := fromCoeffs p.coeffList

theorem reciprocal_eq_reverse (p : ℚ[X]) : reciprocal p = p.reverse := by
  rw [reciprocal, fromCoeffs_eq, ofCoeffList_coeffList]

theorem coeff_reciprocal (p : ℚ[X]) {i : ℕ} (hi : i ≤ p.natDegree) :
    (reciprocal p).coeff i = p.coeff (p.natDegree - i) := by
  rw [reciprocal_eq_reverse, coeff_reverse, revAt_le hi]

theorem natDegree_reciprocal (p : ℚ[X]) :
    (reciprocal p).natDegree = p.natDegree - p.natTrailingDegree := by
  rw [reciprocal_eq_reverse, reverse_natDegree]

theorem reciprocal_ne_zero (hp : p ≠ 0) : reciprocal p ≠ 0 := by
  rwa [reciprocal_eq_reverse, Ne, reverse_eq_zero]

theorem aeval_reciprocal (p : ℚ[X]) (hx : x ≠ 0) :
    aeval x (reciprocal p) = x ^ p.natDegree * aeval x⁻¹ p := by
  let := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reverse_mul_pow (algebraMap ℚ ℝ) x⁻¹ p
  rw [invOf_eq_inv, inv_inv, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hx)] at h
  rw [reciprocal_eq_reverse, aeval_def, aeval_def, h, mul_comm]

theorem aeval_reciprocal_eq_zero_iff (hp : p ≠ 0) (x : ℝ) :
    aeval x (reciprocal p) = 0 ↔ x ≠ 0 ∧ aeval x⁻¹ p = 0 := by
  by_cases hx : x = 0
  · subst x
    rw [← coeff_zero_eq_aeval_zero', reciprocal_eq_reverse, coeff_zero_reverse]
    simp [leadingCoeff_ne_zero.mpr hp]
  · rw [aeval_reciprocal p hx, mul_eq_zero]
    simp [hx, pow_ne_zero _ hx]

def squareRoot (p : ℚ[X]) : ℚ[X] :=
  ofFn (p.natDegree * 2 + 1) fun i => if 2 ∣ i.val then p.coeff (i.val / 2) else 0

theorem squareRoot_eq_expand (p : ℚ[X]) : squareRoot p = expand ℚ 2 p := by
  ext i
  rw [squareRoot]
  rcases lt_or_ge i (p.natDegree * 2 + 1) with h | h
  · rw [ofFn_coeff_eq_val_of_lt _ h, coeff_expand (by decide : 0 < 2)]
  · rw [ofFn_coeff_eq_zero_of_ge _ h, coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_expand]
      exact h)]

theorem coeff_squareRoot (p : ℚ[X]) (i : ℕ) :
    (squareRoot p).coeff i = if 2 ∣ i then p.coeff (i / 2) else 0 := by
  rw [squareRoot_eq_expand, coeff_expand (by decide : 0 < 2)]

theorem natDegree_squareRoot (p : ℚ[X]) :
    (squareRoot p).natDegree = p.natDegree * 2 := by
  rw [squareRoot_eq_expand, natDegree_expand]

theorem squareRoot_ne_zero (hp : p ≠ 0) : squareRoot p ≠ 0 := by
  rw [squareRoot_eq_expand]
  exact (expand_ne_zero (by decide : 0 < 2)).mpr hp

theorem aeval_squareRoot (p : ℚ[X]) (t : ℝ) :
    aeval t (squareRoot p) = aeval (t ^ 2) p := by
  rw [squareRoot_eq_expand, expand_aeval]

theorem aeval_squareRoot_sqrt (p : ℚ[X]) (hx : 0 ≤ x) :
    aeval (Real.sqrt x) (squareRoot p) = aeval x p := by
  rw [aeval_squareRoot, Real.sq_sqrt hx]

end Annihilator

def AlgebraicInput.polynomial : AlgebraicInput → ℚ[X]
  | .rational q => Annihilator.fromCoeffs [-q, 1]
  | .root cs _ => Annihilator.fromCoeffs cs

theorem AlgebraicInput.Represents.annihilates {a : AlgebraicInput} (h : a.Represents x) :
    Annihilates a.polynomial x := by
  cases a with
  | rational r =>
    have he : (rational r).polynomial = X - C r := by
      simp [polynomial, Annihilator.fromCoeffs_eq, ofCoeffList_cons, sub_eq_add_neg, add_comm]
    rw [he, show x = ↑r from h]
    exact ⟨X_sub_C_ne_zero r, by rw [map_sub, aeval_X, aeval_C]; exact sub_self _⟩
  | root cs I =>
    change I.Isolates (ofCoeffList cs) x at h
    rw [polynomial, Annihilator.fromCoeffs_eq]
    exact ⟨h.ne_zero, h.root⟩

theorem Annihilates.binary (hp : Annihilates p x) (hq : Annihilates q y) (op : Op) :
    Annihilates (Annihilator.binary p q op) (op.apply x y) :=
  ⟨Annihilator.binary_ne_zero p q op, Annihilator.aeval_binary hp hq op⟩

theorem Annihilates.reciprocal (hp : Annihilates p x) (hx : x ≠ 0) :
    Annihilates (Annihilator.reciprocal p) x⁻¹ := by
  refine ⟨Annihilator.reciprocal_ne_zero hp.ne_zero, ?_⟩
  rw [Annihilator.aeval_reciprocal_eq_zero_iff hp.ne_zero, inv_inv]
  exact ⟨inv_ne_zero hx, hp.root⟩

theorem Annihilates.sqrt (hp : Annihilates p x) (hx : 0 ≤ x) :
    Annihilates (Annihilator.squareRoot p) (Real.sqrt x) :=
  ⟨Annihilator.squareRoot_ne_zero hp.ne_zero, (Annihilator.aeval_squareRoot_sqrt p hx).trans hp.root⟩

end DelaunayDirect.DelaunayCompletion
