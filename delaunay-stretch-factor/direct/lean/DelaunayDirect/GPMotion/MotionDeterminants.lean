module

public import DelaunayDirect.GPMotion.ParabolaSites
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Filter Matrix Polynomial
open scoped Topology

section

variable {κ R : Type*} [CommRing R]

private theorem coeff_prod_sum (s : Finset κ) (f : κ → R[X]) (d : κ → ℕ)
    (h : ∀ j, (f j).natDegree ≤ d j) :
    (∏ j ∈ s, f j).coeff (∑ j ∈ s, d j) = ∏ j ∈ s, (f j).coeff (d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := (natDegree_prod_le s f).trans (Finset.sum_le_sum fun j _ => h j)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      coeff_mul_add_eq_of_natDegree_le (h i) hs, ih]

theorem det_column_bounds [Fintype κ] [DecidableEq κ] {M : Matrix κ κ R[X]}
    {B : Matrix κ κ R} (d : κ → ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ d j ∧ (M i j).coeff (d j) = B i j) :
    M.det.natDegree ≤ ∑ j, d j ∧ M.det.coeff (∑ j, d j) = B.det := by
  rw [det_apply, det_apply, finsetSum_coeff]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ =>
      (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    exact Finset.sum_le_sum fun j _ => (h (σ j) j).1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply,
      coeff_prod_sum _ _ d (fun j => (h (σ j) j).1)]
    exact congrArg (Equiv.Perm.sign σ • ·) (Finset.prod_congr rfl fun j _ => (h (σ j) j).2)

end

variable {ι : Type*} {m : ℕ} (e : ι ≃ Fin m) (p w : ι → Pt)

def motionCoord (k : Fin 2) (i : ι) : ℝ[X] :=
  C (p i k) + X * C (w i k) + X ^ 2 * C (parabolaSites e i k)

theorem eval_motionCoord (k : Fin 2) (i : ι) (τ : ℝ) :
    (motionCoord e p w k i).eval τ = parabolaMotion e p w τ i k := by
  simp only [motionCoord, eval_add, eval_C, eval_mul, eval_X, eval_pow]
  rfl

theorem motionCoord_bounds (k : Fin 2) (i : ι) :
    (motionCoord e p w k i).natDegree ≤ 2 ∧
      (motionCoord e p w k i).coeff 2 = parabolaSites e i k := by
  constructor
  · unfold motionCoord
    compute_degree
  · simp [motionCoord, coeff_X_pow]

theorem motionCoord_sq_bounds (k : Fin 2) (i : ι) :
    (motionCoord e p w k i ^ 2).natDegree ≤ 4 ∧
      (motionCoord e p w k i ^ 2).coeff 4 = parabolaSites e i k ^ 2 := by
  obtain ⟨hd, hc⟩ := motionCoord_bounds e p w k i
  exact ⟨natDegree_pow_le_of_le 2 hd,
    (coeff_pow_of_natDegree_le (m := 2) hd).trans (congrArg (· ^ 2) hc)⟩

def motionOrient (a : Fin 3 → ι) : ℝ[X] :=
  (orientMatrix (motionCoord e p w 0 ∘ a) (motionCoord e p w 1 ∘ a)).det

def motionLift (a : Fin 4 → ι) : ℝ[X] :=
  (liftMatrix (motionCoord e p w 0 ∘ a) (motionCoord e p w 1 ∘ a)).det

theorem eval_motionOrient (a : Fin 3 → ι) (τ : ℝ) :
    (motionOrient e p w a).eval τ =
      (orientMatrix (x ∘ parabolaMotion e p w τ ∘ a) (y ∘ parabolaMotion e p w τ ∘ a)).det := by
  rw [motionOrient, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  apply congrArg Matrix.det
  ext i j
  fin_cases j <;> simp [orientMatrix, eval_motionCoord, x, y]

theorem eval_motionLift (a : Fin 4 → ι) (τ : ℝ) :
    (motionLift e p w a).eval τ =
      (liftMatrix (x ∘ parabolaMotion e p w τ ∘ a) (y ∘ parabolaMotion e p w τ ∘ a)).det := by
  rw [motionLift, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  apply congrArg Matrix.det
  ext i j
  fin_cases j <;> simp [liftMatrix, eval_motionCoord, x, y]

theorem motionOrient_bounds (a : Fin 3 → ι) :
    (motionOrient e p w a).natDegree ≤ 4 ∧ (motionOrient e p w a).coeff 4 =
      (orientMatrix (x ∘ parabolaSites e ∘ a) (y ∘ parabolaSites e ∘ a)).det := by
  have hsum : (∑ j : Fin 3, ![0, 2, 2] j) = 4 := by simp [Fin.sum_univ_three]
  rw [← hsum, motionOrient]
  apply det_column_bounds
  intro i j
  fin_cases j
  · simp [orientMatrix]
  · exact motionCoord_bounds e p w 0 (a i)
  · exact motionCoord_bounds e p w 1 (a i)

theorem motionLift_bounds (a : Fin 4 → ι) :
    (motionLift e p w a).natDegree ≤ 8 ∧ (motionLift e p w a).coeff 8 =
      (liftMatrix (x ∘ parabolaSites e ∘ a) (y ∘ parabolaSites e ∘ a)).det := by
  have hsum : (∑ j : Fin 4, ![0, 2, 2, 4] j) = 8 := by simp [Fin.sum_univ_four]
  rw [← hsum, motionLift]
  apply det_column_bounds
  intro i j
  fin_cases j
  · simp [liftMatrix]
  · exact motionCoord_bounds e p w 0 (a i)
  · exact motionCoord_bounds e p w 1 (a i)
  · obtain ⟨hx, hcx⟩ := motionCoord_sq_bounds e p w 0 (a i)
    obtain ⟨hy, hcy⟩ := motionCoord_sq_bounds e p w 1 (a i)
    exact ⟨natDegree_add_le_of_degree_le hx hy,
      (coeff_add _ _ _).trans (congrArg₂ (· + ·) hcx hcy)⟩

theorem natDegree_motionOrient (a : Fin 3 ↪ ι) :
    (motionOrient e p w a).natDegree = 4 := by
  obtain ⟨hd, hc⟩ := motionOrient_bounds e p w a
  exact natDegree_eq_of_le_of_coeff_ne_zero hd
    (hc ▸ det_orientMatrix_parabolaSites_ne_zero e a)

theorem natDegree_motionLift (a : Fin 4 ↪ ι) :
    (motionLift e p w a).natDegree = 8 := by
  obtain ⟨hd, hc⟩ := motionLift_bounds e p w a
  exact natDegree_eq_of_le_of_coeff_ne_zero hd
    (hc ▸ det_liftMatrix_parabolaSites_ne_zero e a)

theorem motionOrient_ne_zero (a : Fin 3 ↪ ι) : motionOrient e p w a ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_motionOrient]; decide)

theorem motionLift_ne_zero (a : Fin 4 ↪ ι) : motionLift e p w a ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_motionLift]; decide)

def NonzeroDeterminants (q : ι → Pt) : Prop :=
  (∀ a : Fin 3 ↪ ι, (orientMatrix (x ∘ q ∘ a) (y ∘ q ∘ a)).det ≠ 0) ∧
  (∀ a : Fin 4 ↪ ι, (liftMatrix (x ∘ q ∘ a) (y ∘ q ∘ a)).det ≠ 0)

theorem finite_exceptional_parameters :
    {τ | ¬NonzeroDeterminants (parabolaMotion e p w τ)}.Finite := by
  let _ := Fintype.ofEquiv (Fin m) e.symm
  rw [← eventually_cofinite]
  simp only [NonzeroDeterminants, eventually_and, eventually_all,
    ← eval_motionOrient, ← eval_motionLift]
  exact ⟨fun a => eventually_eval_ne_zero_cofinite (motionOrient_ne_zero e p w a),
    fun a => eventually_eval_ne_zero_cofinite (motionLift_ne_zero e p w a)⟩

theorem eventually_nonzeroDeterminants_parabolaMotion :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), NonzeroDeterminants (parabolaMotion e p w τ) :=
  (eventually_cofinite.mpr (finite_exceptional_parameters e p w)).filter_mono
    ((nhdsGT_le_nhdsNE 0).trans (nhdsNE_le_cofinite 0))

end DelaunayDirect.GPMotion
