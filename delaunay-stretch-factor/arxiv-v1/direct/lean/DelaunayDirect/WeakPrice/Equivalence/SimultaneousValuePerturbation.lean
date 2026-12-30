module

public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueCube
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Metric Set
open scoped ContDiff

section Shifts

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem finite_singular_shifts (A : Module.End ℂ E) :
    {η : ℝ | ¬ IsUnit (A + (η : ℂ) • LinearMap.id)}.Finite := by
  have he : {η : ℝ | ¬ IsUnit (A + (η : ℂ) • LinearMap.id)} =
      Complex.ofReal ⁻¹' spectrum ℂ (-A) := by
    ext η
    rw [mem_ofPred_eq, mem_preimage, spectrum.mem_iff, sub_neg_eq_add,
      Module.algebraMap_end_eq_smul_id, add_comm]
  rw [he]
  exact (Module.End.finite_spectrum (-A)).preimage Complex.ofReal_injective.injOn

theorem exists_small_shift (A : Module.End ℂ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Ioo 0 ε, IsUnit (A + (η : ℂ) • LinearMap.id) := by
  obtain ⟨η, hη, hn⟩ := ((Ioo_infinite hε).sdiff (finite_singular_shifts A)).nonempty
  exact ⟨η, hη, not_not.mp hn⟩

end Shifts

variable {k : ℕ} {G : (Fin k → ℂ) → Fin k → ℂ} {u y : Fin k → ℂ} {r η t : ℝ}

def perturbation (G : (Fin k → ℂ) → Fin k → ℂ) (y : Fin k → ℂ)
    (η t : ℝ) (u : Fin k → ℂ) : Fin k → ℂ :=
  G u - (1 - t) • y + (t * η) • u

@[simp] theorem perturbation_zero (G : (Fin k → ℂ) → Fin k → ℂ) (y : Fin k → ℂ)
    (η : ℝ) (u : Fin k → ℂ) : perturbation G y η 0 u = G u - y := by
  simp [perturbation]

@[simp] theorem perturbation_one (G : (Fin k → ℂ) → Fin k → ℂ) (y : Fin k → ℂ)
    (η : ℝ) (u : Fin k → ℂ) : perturbation G y η 1 u = G u + η • u := by
  simp [perturbation]

theorem hasFDerivAt_perturbation (hG : DifferentiableAt ℂ G u)
    (y : Fin k → ℂ) (η t : ℝ) :
    HasFDerivAt (perturbation G y η t)
      (fderiv ℂ G u + (t * η) • ContinuousLinearMap.id ℂ (Fin k → ℂ)) u :=
  (hG.hasFDerivAt.sub_const ((1 - t) • y)).add ((hasFDerivAt_id u).const_smul (t * η))

namespace IsolatingCube

variable (C : IsolatingCube G r)

include C

theorem exists_shift :
    ∃ η : ℝ, 0 < η ∧ η * (2 * r) < boundaryMin G r / 4 ∧
      IsUnit ((fderiv ℂ G 0).toLinearMap + (η : ℂ) • LinearMap.id) := by
  have hr := mul_pos two_pos C.pos
  obtain ⟨η, hη, hi⟩ := exists_small_shift (fderiv ℂ G 0).toLinearMap
    (div_pos (div_pos C.boundaryMin_pos (by norm_num : (0 : ℝ) < 4)) hr)
  exact ⟨η, hη.1, (lt_div_iff₀ hr).mp hη.2, hi⟩

theorem analyticOnNhd_perturbation (y : Fin k → ℂ) (η t : ℝ) :
    AnalyticOnNhd ℂ (perturbation G y η t) (cube k r) :=
  (C.analytic.sub (analyticOnNhd_const (v := (1 - t) • y))).add
    (analyticOnNhd_id.const_smul (c := t * η))

theorem contDiffAt_perturbation (hu : u ∈ cube k r) (y : Fin k → ℂ) (η t : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (perturbation G y η)) (t, u) := by
  have hg : ContDiffAt ℝ ∞ G u := (C.analytic u hu).contDiffAt.restrict_scalars ℝ
  exact (hg.snd'.sub ((contDiffAt_const.sub contDiffAt_fst).smul_const y)).add
    ((contDiffAt_fst.mul contDiffAt_const).smul contDiffAt_snd)

theorem perturbation_one_zero (y : Fin k → ℂ) (η : ℝ) :
    perturbation G y η 1 0 = 0 := by
  rw [perturbation_one, C.map_zero, smul_zero, add_zero]

theorem fderiv_perturbation_one_zero (y : Fin k → ℂ) (η : ℝ) :
    (fderiv ℂ (perturbation G y η 1) 0).toLinearMap =
      (fderiv ℂ G 0).toLinearMap + (η : ℂ) • LinearMap.id := by
  rw [(hasFDerivAt_perturbation (C.analytic 0 C.zero_mem).differentiableAt y η 1).fderiv,
    one_mul]
  rw [show (η : ℂ) = algebraMap ℝ ℂ η from rfl, IsScalarTower.algebraMap_smul]
  rfl

theorem det_fderiv_perturbation_ne_zero
    (hi : IsUnit ((fderiv ℂ G 0).toLinearMap + (η : ℂ) • LinearMap.id)) (y : Fin k → ℂ) :
    (fderiv ℂ (perturbation G y η 1) 0).det ≠ 0 := by
  rw [ContinuousLinearMap.det, C.fderiv_perturbation_one_zero y η]
  exact (LinearMap.isUnit_det _ hi).ne_zero

theorem isInvertible_fderiv_perturbation
    (hi : IsUnit ((fderiv ℂ G 0).toLinearMap + (η : ℂ) • LinearMap.id)) (y : Fin k → ℂ) :
    (fderiv ℂ (perturbation G y η 1) 0).IsInvertible := by
  have hd := C.det_fderiv_perturbation_ne_zero hi y
  exact ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hd⟩

theorem norm_sub_perturbation_lt (hη : 0 < η) (hs : η * (2 * r) < boundaryMin G r / 4)
    (hy : ‖y‖ < boundaryMin G r / 4) (ht : t ∈ Icc 0 1) (hu : u ∈ cube k r) :
    ‖G u - perturbation G y η t u‖ < boundaryMin G r / 4 := by
  have hv : -(η • u) ∈ ball 0 (boundaryMin G r / 4) := by
    rw [mem_ball_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
    exact (mul_le_mul_of_nonneg_left (norm_le_of_mem_cube C.pos.le hu) hη.le).trans_lt hs
  rw [perturbation, sub_add_eq_sub_sub, sub_sub_cancel, mul_smul, sub_eq_add_neg, ← smul_neg]
  exact mem_ball_zero_iff.mp ((convex_ball _ _) (mem_ball_zero_iff.mpr hy) hv
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))

theorem boundary_lt_norm_perturbation (hη : 0 < η)
    (hs : η * (2 * r) < boundaryMin G r / 4) (hy : ‖y‖ < boundaryMin G r / 4)
    (ht : t ∈ Icc 0 1) (hu : u ∈ frontier (cube k r)) :
    boundaryMin G r / 2 < ‖perturbation G y η t u‖ := by
  have hd := (norm_sub_norm_le _ _).trans_lt
    (C.norm_sub_perturbation_lt hη hs hy ht ((isCompact_cube k r).isClosed.frontier_subset hu))
  linarith only [hd, C.boundaryMin_le hu, C.boundaryMin_pos]

theorem exists_perturbation :
    ∃ η : ℝ, 0 < η ∧ η * (2 * r) < boundaryMin G r / 4 ∧
      ∀ y : Fin k → ℂ, ‖y‖ < boundaryMin G r / 4 →
        (fderiv ℂ (perturbation G y η 1) 0).IsInvertible ∧
        (fderiv ℂ (perturbation G y η 1) 0).det ≠ 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ frontier (cube k r),
          boundaryMin G r / 2 < ‖perturbation G y η t u‖ := by
  obtain ⟨η, hη, hs, hi⟩ := C.exists_shift
  exact ⟨η, hη, hs, fun y hy => ⟨C.isInvertible_fderiv_perturbation hi y,
    C.det_fderiv_perturbation_ne_zero hi y,
    fun _ ht _ hu => C.boundary_lt_norm_perturbation hη hs hy ht hu⟩⟩

end IsolatingCube

end DelaunayDirect.SaturatedPrice.SimultaneousValue
