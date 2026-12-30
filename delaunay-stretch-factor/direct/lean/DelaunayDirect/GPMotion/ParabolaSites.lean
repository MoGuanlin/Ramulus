module

public import DelaunayDirect.GPMotion.ComplexAngleRate
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Matrix Polynomial

def orientMatrix {R : Type*} [One R] (u v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  .of fun i => ![1, u i, v i]

def liftMatrix {R : Type*} [CommRing R] (u v : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  .of fun i => ![1, u i, v i, u i ^ 2 + v i ^ 2]

theorem det_orientMatrix (p : Fin 3 → Pt) :
    (orientMatrix (x ∘ p) (y ∘ p)).det = orientDet (p 0) (p 1) (p 2) := by
  rw [det_fin_three]
  simp [orientMatrix, orientDet, planeCross, x, y]
  ring

theorem det_orientMatrix_eq_zero_iff (p : Fin 3 → Pt) :
    (orientMatrix (x ∘ p) (y ∘ p)).det = 0 ↔
      Collinear ℝ ({p 0, p 1, p 2} : Set Pt) := by
  rw [det_orientMatrix, orientDet_eq_zero_iff_collinear]

theorem liftMatrix_height (p : Fin 4 → Pt) (i : Fin 4) :
    liftMatrix (x ∘ p) (y ∘ p) i 3 = height (p i) := by
  change x (p i) ^ 2 + y (p i) ^ 2 = ‖p i‖ ^ 2
  simpa [x, y] using (dist_sq_coordinates (p i) 0).symm

theorem det_orientMatrix_parabola_ne_zero {r : Fin 3 → ℝ} (hr : Function.Injective r) :
    (orientMatrix r (fun i => r i ^ 2)).det ≠ 0 := by
  have h : orientMatrix r (fun i => r i ^ 2) = vandermonde r := by
    ext i j
    fin_cases j <;> simp [orientMatrix, vandermonde_apply]
  rw [h, det_vandermonde_ne_zero_iff]
  exact hr

def parabolaPolynomial (c : Fin 4 → ℝ) : ℝ[X] :=
  C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 3) * (X ^ 2 + X ^ 4)

theorem eval_parabolaPolynomial (r c : Fin 4 → ℝ) (i : Fin 4) :
    (parabolaPolynomial c).eval (r i) =
      (liftMatrix r (fun j => r j ^ 2) *ᵥ c) i := by
  simp [parabolaPolynomial, mulVec, dotProduct, Fin.sum_univ_four, liftMatrix]
  ring

theorem parabolaPolynomial_ne_zero {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    parabolaPolynomial c ≠ 0 := by
  intro h
  have hcoeff (n : ℕ) : (parabolaPolynomial c).coeff n = 0 := by rw [h, coeff_zero]
  have h₀ := hcoeff 0
  have h₁ := hcoeff 1
  have h₂ := hcoeff 2
  have h₄ := hcoeff 4
  simp [parabolaPolynomial, coeff_C, coeff_X, coeff_X_pow] at h₀ h₁ h₂ h₄
  apply hc
  funext i
  fin_cases i <;> simp_all

theorem cubic_coeff_ne_zero_of_four_pos_roots {f : ℝ[X]} (hd : f.natDegree = 4)
    {r : Fin 4 → ℝ} (hr : Function.Injective r) (hp : ∀ i, 0 < r i)
    (he : ∀ i, f.eval (r i) = 0) : f.coeff 3 ≠ 0 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  let s := Finset.univ.map (⟨r, hr⟩ : Fin 4 ↪ ℝ)
  have hs : s.card = 4 := by simp [s]
  have hroots : f.roots = s.val := by
    refine roots_eq_of_natDegree_le_card_of_ne_zero ?_ (hd.trans hs.symm).le hf
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    exact he i
  have hsplit : f.Splits := splits_iff_card_roots.mpr (by rw [hroots, hd]; exact hs)
  have hsum : 0 < f.roots.sum := by
    rw [hroots]
    exact Finset.sum_pos (f := r) (fun i _ => hp i) Finset.univ_nonempty
  have hnext : f.nextCoeff ≠ 0 := by
    rw [hsplit.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff]
    exact mul_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)) hsum.ne'
  simpa [nextCoeff, hd] using hnext

theorem parabolaPolynomial_no_four_pos_roots {c : Fin 4 → ℝ} (hc : c ≠ 0)
    {r : Fin 4 → ℝ} (hr : Function.Injective r) (hp : ∀ i, 0 < r i) :
    ¬∀ i, (parabolaPolynomial c).eval (r i) = 0 := by
  intro he
  by_cases h : c 3 = 0
  · have hd : (parabolaPolynomial c).natDegree ≤ 2 := by
      simp only [parabolaPolynomial, h, map_zero, zero_mul, add_zero]
      compute_degree
    exact parabolaPolynomial_ne_zero hc
      (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hr he
        (hd.trans_lt (by simp)))
  · have hd : (parabolaPolynomial c).natDegree = 4 := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · unfold parabolaPolynomial
        compute_degree
      · simpa [parabolaPolynomial, coeff_C, coeff_X, coeff_X_pow] using h
    apply cubic_coeff_ne_zero_of_four_pos_roots hd hr hp he
    simp [parabolaPolynomial, coeff_X_pow]

theorem det_liftMatrix_parabola_ne_zero {r : Fin 4 → ℝ} (hr : Function.Injective r)
    (hp : ∀ i, 0 < r i) : (liftMatrix r (fun i => r i ^ 2)).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hmul⟩ := exists_mulVec_eq_zero_iff.mpr h
  apply parabolaPolynomial_no_four_pos_roots hc hr hp
  intro i
  rw [eval_parabolaPolynomial, hmul, Pi.zero_apply]

variable {ι : Type*} {m : ℕ} (e : ι ≃ Fin m)

def siteLabel (i : ι) : ℕ := (e i).val + 1

theorem siteLabel_pos (i : ι) : 0 < siteLabel e i := Nat.succ_pos _

theorem siteLabel_le (i : ι) : siteLabel e i ≤ m := (e i).isLt

theorem siteLabel_injective : Function.Injective (siteLabel e) :=
  fun _ _ h => e.injective (Fin.ext (Nat.succ.inj h))

def parabolaSites (i : ι) : Pt := !₂[(siteLabel e i : ℝ), (siteLabel e i : ℝ) ^ 2]

@[simp] theorem x_parabolaSites (i : ι) : x (parabolaSites e i) = siteLabel e i := rfl

@[simp] theorem y_parabolaSites (i : ι) :
    y (parabolaSites e i) = (siteLabel e i : ℝ) ^ 2 := rfl

theorem x_parabolaSites_injective : Function.Injective (x ∘ parabolaSites e) :=
  Nat.cast_injective.comp (siteLabel_injective e)

theorem det_orientMatrix_parabolaSites_ne_zero (a : Fin 3 ↪ ι) :
    (orientMatrix (x ∘ parabolaSites e ∘ a) (y ∘ parabolaSites e ∘ a)).det ≠ 0 :=
  det_orientMatrix_parabola_ne_zero ((x_parabolaSites_injective e).comp a.injective)

theorem det_liftMatrix_parabolaSites_ne_zero (a : Fin 4 ↪ ι) :
    (liftMatrix (x ∘ parabolaSites e ∘ a) (y ∘ parabolaSites e ∘ a)).det ≠ 0 :=
  det_liftMatrix_parabola_ne_zero ((x_parabolaSites_injective e).comp a.injective)
    (fun i => Nat.cast_pos.mpr (siteLabel_pos e (a i)))

def parabolaMotion (p w : ι → Pt) (τ : ℝ) : ι → Pt :=
  p + τ • w + τ ^ 2 • parabolaSites e

theorem parabolaMotion_apply (p w : ι → Pt) (τ : ℝ) (i : ι) :
    parabolaMotion e p w τ i = p i + τ • w i + τ ^ 2 • parabolaSites e i := rfl

@[simp] theorem parabolaMotion_zero (p w : ι → Pt) : parabolaMotion e p w 0 = p := by
  simp [parabolaMotion]

theorem hasDerivAt_parabolaMotion [Fintype ι] (p w : ι → Pt) :
    HasDerivAt (parabolaMotion e p w) w 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  unfold parabolaMotion
  simpa using ((ht.smul_const w).const_add p).fun_add ((ht.pow 2).smul_const (parabolaSites e))

end DelaunayDirect.GPMotion
