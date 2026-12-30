module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.MinimalFailure.JumpPropagation

abbrev Trial (p : List Bool) := {i : Fin p.length // p[i] = false}
abbrev Xi (p : List Bool) := ℝ × (Trial p → ℝ)
abbrev Triple := ℝ × ℝ × ℝ

variable {p : List Bool}

def initial (p : List Bool) : Xi p →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _

def coordinate (j : Trial p) : Xi p →ₗ[ℝ] ℝ :=
  (LinearMap.proj (φ := fun _ => ℝ) j).comp (LinearMap.snd ℝ _ _)

theorem finrank_Xi (p : List Bool) :
    Module.finrank ℝ (Xi p) = Fintype.card (Trial p) + 1 := by
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, add_comm]

theorem ker_bound (L : Xi p →ₗ[ℝ] Triple) :
    Fintype.card (Trial p) - 2 ≤ Module.finrank ℝ (LinearMap.ker L) := by
  have h := L.finrank_range_add_finrank_ker
  rw [finrank_Xi] at h
  have hr := L.range.finrank_le
  simp only [Module.finrank_prod, Module.finrank_self] at hr
  omega

def sumSquares (ξ : Xi p) : ℝ := ξ.1 ^ 2 + ∑ j, ξ.2 j ^ 2

theorem sumSquares_pos {v : Xi p} (hv : v ≠ 0) : 0 < sumSquares v := by
  have hw := sq_nonneg v.1
  have hj : 0 ≤ ∑ j, v.2 j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (add_nonneg hw hj).lt_of_ne fun e => hv ?_
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg hw hj).mp e.symm
  refine Prod.ext (sq_eq_zero_iff.mp ha) (funext fun j => sq_eq_zero_iff.mp ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hb j (Finset.mem_univ j)

theorem sumSquares_average (ξ v : Xi p) (τ : ℝ) :
    (sumSquares (ξ + τ • v) + sumSquares (ξ - τ • v)) / 2 =
      sumSquares ξ + τ ^ 2 * sumSquares v := by
  have h : (∑ j, (ξ.2 j + τ * v.2 j) ^ 2) + (∑ j, (ξ.2 j - τ * v.2 j) ^ 2) =
      2 * (∑ j, ξ.2 j ^ 2) + 2 * τ ^ 2 * (∑ j, v.2 j ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [sumSquares, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [add_add_add_comm, h]
  ring

end DelaunayDirect.MinimalFailure.JumpPropagation
