module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.ReducedPowers

open Polynomial

variable {p q : ℚ[X]} {x y : ℝ}

theorem coeff_normalize (hp : p ≠ 0) (i : ℕ) :
    (normalize p).coeff i = p.coeff i / p.leadingCoeff := by
  rw [normalize_apply, coe_normUnit_of_ne_zero hp, coeff_mul_C, div_eq_mul_inv]

theorem aeval_normalize (hx : aeval x p = 0) : aeval x (normalize p) = 0 := by
  rw [normalize_apply, map_mul, hx, zero_mul]

def step (p : ℚ[X]) (v : Fin p.natDegree → ℚ) : Fin p.natDegree → ℚ :=
  let r := ofFn _ v
  let top := r.coeff (p.natDegree - 1)
  fun i => (if i.val = 0 then 0 else r.coeff (i.val - 1)) -
    (p.coeff i / p.leadingCoeff) * top

private theorem shifted_coeff (r : ℚ[X]) (i : ℕ) :
    (X * r).coeff i = if i = 0 then 0 else r.coeff (i - 1) := by
  cases i <;> simp [coeff_X_mul]

theorem ofFn_step (hd : 0 < p.natDegree) (v : Fin p.natDegree → ℚ) :
    ofFn _ (step p v) = (X * ofFn _ v) %ₘ normalize p := by
  have hp := ne_zero_of_natDegree_gt hd
  have hm := monic_normalize hp
  have htop : (normalize p).coeff p.natDegree = 1 := by
    simpa only [leadingCoeff, natDegree_normalize] using hm.leadingCoeff
  symm
  refine (div_modByMonic_unique (C ((ofFn _ v).coeff (p.natDegree - 1))) _ hm ⟨?_, ?_⟩).2
  · rw [← eq_sub_iff_add_eq]
    ext i
    rw [coeff_sub, coeff_mul_C, shifted_coeff]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · rw [ofFn_coeff_eq_val_of_lt _ hi, coeff_normalize hp]
      rfl
    · rw [ofFn_coeff_eq_zero_of_ge _ le_rfl, htop, ite_eq_right hd.ne', one_mul, sub_self]
    · rw [ofFn_coeff_eq_zero_of_ge _ hi.le, ite_eq_right (by omega),
        ofFn_coeff_eq_zero_of_ge _ (by omega),
        coeff_eq_zero_of_natDegree_lt (p := normalize p) (by rwa [natDegree_normalize]),
        zero_mul, sub_zero]
  · rw [degree_normalize, degree_eq_natDegree hp]
    exact ofFn_degree_lt _

def power (p : ℚ[X]) : ℕ → Fin p.natDegree → ℚ
  | 0 => fun i => if i.val = 0 then 1 else 0
  | n + 1 => step p (power p n)

theorem ofFn_power (hd : 0 < p.natDegree) (n : ℕ) :
    ofFn _ (power p n) = X ^ n %ₘ normalize p := by
  have hm := monic_normalize (ne_zero_of_natDegree_gt hd)
  induction n with
  | zero =>
    rw [pow_zero, (modByMonic_eq_self_iff hm).mpr (by
      rw [degree_one, degree_normalize]
      exact natDegree_pos_iff_degree_pos.mp hd)]
    ext i
    rw [coeff_one]
    by_cases hi : i < p.natDegree
    · rw [ofFn_coeff_eq_val_of_lt _ hi]
      rfl
    · rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi), ite_eq_right (by omega)]
  | succ n ih =>
    rw [power, ofFn_step hd, ih, pow_succ']
    apply modByMonic_eq_of_dvd_sub hm
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_modByMonic_sub _ _) _

theorem power_eq_coeff (p : ℚ[X]) (n : ℕ) (i : Fin p.natDegree) :
    power p n i = (X ^ n %ₘ normalize p).coeff i := by
  rw [← ofFn_power (Nat.zero_lt_of_lt i.isLt), ofFn_coeff_eq_val_of_lt _ i.isLt]

theorem eval_power (hp : p ≠ 0) (hx : aeval x p = 0) (n : ℕ) :
    ∑ i : Fin p.natDegree, (power p n i : ℝ) * x ^ i.val = x ^ n := by
  have hd := natDegree_pos_of_aeval_root hp hx
    ((injective_iff_map_eq_zero _).mp (algebraMap ℚ ℝ).injective)
  have h : aeval x (ofFn _ (power p n)) = x ^ n := by
    rw [ofFn_power hd, aeval_modByMonic_eq_self_of_root (aeval_normalize hx), map_pow, aeval_X]
  rw [ofFn_eq_sum_monomial, map_sum] at h
  simp only [aeval_monomial] at h
  exact h

abbrev Index (p q : ℚ[X]) := Fin p.natDegree × Fin q.natDegree

theorem card_index (p q : ℚ[X]) :
    Fintype.card (Index p q) = p.natDegree * q.natDegree := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

noncomputable def evaluate (p q : ℚ[X]) (x y : ℝ) : (Index p q → ℚ) →ₗ[ℚ] ℝ where
  toFun v := ∑ ij : Index p q, (v ij : ℝ) * (x ^ ij.1.val * y ^ ij.2.val)
  map_add' := by
    intro v w
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    simp [Rat.smul_def, Finset.mul_sum, mul_assoc]

theorem evaluate_apply (p q : ℚ[X]) (x y : ℝ) (v : Index p q → ℚ) :
    evaluate p q x y v = ∑ ij : Index p q, (v ij : ℝ) * (x ^ ij.1.val * y ^ ij.2.val) :=
  rfl

def mixedPower (p q : ℚ[X]) (m n : ℕ) : Index p q → ℚ :=
  let u := power p m
  let v := power q n
  fun ij => u ij.1 * v ij.2

theorem evaluate_mixedPower (hp : p ≠ 0) (hx : aeval x p = 0)
    (hq : q ≠ 0) (hy : aeval y q = 0) (m n : ℕ) :
    evaluate p q x y (mixedPower p q m n) = x ^ m * y ^ n := by
  rw [evaluate_apply, Fintype.sum_prod_type, ← eval_power hp hx m, ← eval_power hq hy n,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mixedPower, Rat.cast_mul]
  ring

def binomial (p q : ℚ[X]) (a : ℚ) (n : ℕ) : Index p q → ℚ :=
  ∑ k ∈ Finset.range (n + 1), (a ^ (n - k) * n.choose k) • mixedPower p q k (n - k)

theorem evaluate_binomial (hp : p ≠ 0) (hx : aeval x p = 0)
    (hq : q ≠ 0) (hy : aeval y q = 0) (a : ℚ) (n : ℕ) :
    evaluate p q x y (binomial p q a n) = (x + (a : ℝ) * y) ^ n := by
  rw [binomial, map_sum, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, evaluate_mixedPower hp hx hq hy, Rat.smul_def, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_natCast, mul_pow]
  ring

inductive Op where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

def Op.apply {R : Type*} [Ring R] (op : Op) (x y : R) : R :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y

def representative (p q : ℚ[X]) (op : Op) (n : ℕ) : Index p q → ℚ :=
  match op with
  | .add => binomial p q 1 n
  | .sub => binomial p q (-1) n
  | .mul => mixedPower p q n n

theorem representative_zero (p q : ℚ[X]) (op : Op) (ij : Index p q) :
    representative p q op 0 ij = if ij.1.val = 0 ∧ ij.2.val = 0 then 1 else 0 := by
  have h : representative p q op 0 = mixedPower p q 0 0 := by
    cases op <;> simp [representative, binomial]
  by_cases hi : ij.1.val = 0 <;> simp [h, mixedPower, power, hi]

theorem evaluate_representative (hp : p ≠ 0) (hx : aeval x p = 0)
    (hq : q ≠ 0) (hy : aeval y q = 0) (op : Op) (n : ℕ) :
    evaluate p q x y (representative p q op n) = (op.apply x y) ^ n := by
  cases op with
  | add => simpa [Op.apply, representative] using evaluate_binomial hp hx hq hy 1 n
  | sub => simpa [Op.apply, representative, sub_eq_add_neg] using
      evaluate_binomial hp hx hq hy (-1) n
  | mul => simpa [Op.apply, representative, mul_pow] using evaluate_mixedPower hp hx hq hy n n

def columns (p q : ℚ[X]) (op : Op) (k : Fin (p.natDegree * q.natDegree + 1)) :
    Fin (p.natDegree * q.natDegree) → ℚ :=
  representative p q op k.val ∘ finProdFinEquiv.symm

theorem columns_unflatten (p q : ℚ[X]) (op : Op) (k : Fin (p.natDegree * q.natDegree + 1)) :
    columns p q op k ∘ finProdFinEquiv = representative p q op k.val := by
  funext ij
  simp [columns]

theorem evaluate_column (hp : p ≠ 0) (hx : aeval x p = 0)
    (hq : q ≠ 0) (hy : aeval y q = 0) (op : Op) (k : Fin (p.natDegree * q.natDegree + 1)) :
    evaluate p q x y (columns p q op k ∘ finProdFinEquiv) = (op.apply x y) ^ k.val := by
  rw [columns_unflatten, evaluate_representative hp hx hq hy]

end DelaunayDirect.DelaunayCompletion.ReducedPowers
