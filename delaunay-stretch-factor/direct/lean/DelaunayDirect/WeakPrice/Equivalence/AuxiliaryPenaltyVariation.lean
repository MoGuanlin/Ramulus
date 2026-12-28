module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryEdgeVariation
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPinDisplacement
import Mathlib.Basic.Complex.BigOperators

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open scoped ComplexConjugate

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n)

def pathObjective (δ : ℝ) (p : B.Vertex → ℂ) {x y : B.Vertex} (P : B.H.Path x y) : ℝ :=
  B.walkLength p P.val + δ * (∑ v, B.edgeLength p (B.boundarySide v)) +
    δ ^ 2 * ∑ r, (‖p (B.joinUpper r)‖ ^ 2 + ‖p (B.joinLower r)‖ ^ 2)

theorem pathObjective_eq_objective_iff (δ : ℝ) (p : B.Vertex → ℂ)
    (P : B.H.Path B.source B.target) :
    B.pathObjective δ p P = B.objective δ p ↔ B.walkLength p P.val = B.terminalDistance p := by
  rw [pathObjective, objective, add_left_inj, add_left_inj]

end BoundaryLists

namespace AuxiliaryDevelopment

variable [NeZero n] (D : AuxiliaryDevelopment n)

def separatorVariation (u : Fin (n + 1) → ℂ) : ℂ :=
  ∑ r, (conj (D.separator r).U * D.vertexDisplacement u (D.boundary.joinUpper r) +
    conj (D.separator r).L * D.vertexDisplacement u (D.boundary.joinLower r))

@[simp] theorem separatorVariation_zero : D.separatorVariation 0 = 0 := by
  simp [separatorVariation]

theorem analyticAt_separatorVariation : AnalyticAt ℂ D.separatorVariation 0 :=
  Finset.univ.analyticAt_fun_sum fun r _ =>
    (analyticAt_const.fun_mul (D.analyticAt_vertexDisplacement (D.boundary.joinUpper r))).fun_add
      (analyticAt_const.fun_mul (D.analyticAt_vertexDisplacement (D.boundary.joinLower r)))

private theorem norm_sq_increment (w z : ℂ) :
    ‖w‖ ^ 2 - ‖z‖ ^ 2 = 2 * (conj z * (w - z)).re + ‖w - z‖ ^ 2 := by
  rw [sub_eq_iff_eq_add, add_comm (2 * _), add_right_comm]
  simpa only [sub_add_cancel, Complex.normSq_eq_norm_sq, mul_comm (w - z) (conj z)] using
    Complex.normSq_add (w - z) z

theorem normalized_separatorSumSq_sub (u : Fin (n + 1) → ℂ) :
    (∑ r, (‖D.normalizedUpper u r‖ ^ 2 + ‖D.normalizedLower u r‖ ^ 2)) - D.separatorSumSq =
      2 * (D.separatorVariation u).re + D.separatorDisplacementSq u := by
  rw [separatorSumSq, separatorVariation, separatorDisplacementSq, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [add_sub_add_comm, norm_sq_increment, norm_sq_increment, add_add_add_comm,
    Complex.add_re, mul_add]
  simp only [vertexDisplacement, D.develop_joinUpper, D.develop_joinLower,
    normalizedUpper, normalizedLower]

def pathVariation (δ : ℝ) (u : Fin (n + 1) → ℂ) : (D.boundary.H.edgeSet → ℝ) →ᵃ[ℝ] ℂ :=
  (D.weightedVariation u).toAffineMap + AffineMap.const ℝ _ (δ • D.perimeterVariation u) +
    AffineMap.const ℝ _ ((2 * δ ^ 2) • D.separatorVariation u)

theorem pathVariation_apply (δ : ℝ) (u : Fin (n + 1) → ℂ) (f : D.boundary.H.edgeSet → ℝ) :
    D.pathVariation δ u f = D.weightedVariation u f + δ • D.perimeterVariation u +
      (2 * δ ^ 2) • D.separatorVariation u := rfl

@[simp] theorem pathVariation_zero (δ : ℝ) (f : D.boundary.H.edgeSet → ℝ) :
    D.pathVariation δ 0 f = 0 := by
  simp [pathVariation_apply]

theorem analyticAt_pathVariation (δ : ℝ) (f : D.boundary.H.edgeSet → ℝ) :
    AnalyticAt ℂ (fun u => D.pathVariation δ u f) 0 := by
  simp only [pathVariation_apply, Complex.real_smul]
  exact ((D.analyticAt_weightedVariation f).fun_add
    (analyticAt_const.fun_mul D.analyticAt_perimeterVariation)).fun_add
      (analyticAt_const.fun_mul D.analyticAt_separatorVariation)

variable {x y : D.boundary.Vertex}

omit [NeZero n] in
theorem pathObjective_develop (δ : ℝ) (P : D.boundary.H.Path x y) :
    D.boundary.pathObjective δ D.develop P =
      D.boundary.walkLength D.develop P.val + δ * D.perimeter + δ ^ 2 * D.separatorSumSq := by
  simp only [BoundaryLists.pathObjective, perimeter, separatorSumSq, D.develop_joinUpper,
    D.develop_joinLower]

theorem re_pathVariation_add_le {δ : ℝ} (hδ : 0 ≤ δ) (u : Fin (n + 1) → ℂ)
    (P : D.boundary.H.Path x y) :
    (D.pathVariation δ u (D.boundary.pathVector P)).re + δ ^ 2 * D.separatorDisplacementSq u ≤
      D.boundary.pathObjective δ (D.normalizedVertex u) P -
        D.boundary.pathObjective δ D.develop P := by
  have hQ := D.normalized_separatorSumSq_sub u
  unfold normalizedUpper normalizedLower at hQ
  rw [D.pathObjective_develop, BoundaryLists.pathObjective, add_sub_add_comm,
    ← mul_sub, hQ, add_sub_add_comm, ← mul_sub, D.pathVariation_apply,
    Complex.add_re, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul, add_assoc]
  refine add_le_add (add_le_add (D.re_weightedVariation_pathVector_le u P)
    (mul_le_mul_of_nonneg_left (D.re_perimeterVariation_le u) hδ)) ?_
  rw [mul_add, ← mul_assoc, mul_comm (δ ^ 2) 2]

theorem objective_lt_pathObjective_of_shortest {δ : ℝ} (hδ : 0 < δ)
    {u : Fin (n + 1) → ℂ} (hu : 0 < D.separatorDisplacementSq u)
    {P : D.boundary.H.Path D.boundary.source D.boundary.target}
    (hP : D.boundary.walkLength D.develop P.val = D.boundary.terminalDistance D.develop)
    (hG : 0 ≤ (D.pathVariation δ u (D.boundary.pathVector P)).re) :
    D.boundary.objective δ D.develop < D.boundary.pathObjective δ (D.normalizedVertex u) P := by
  rw [← (D.boundary.pathObjective_eq_objective_iff δ D.develop P).mpr hP, ← sub_pos]
  exact (add_pos_of_nonneg_of_pos hG (mul_pos (sq_pos_of_pos hδ) hu)).trans_le
    (D.re_pathVariation_add_le hδ.le u P)

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
