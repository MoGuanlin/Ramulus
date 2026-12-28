module

public import DelaunayStretch.Criticality.CenterRailIncrements
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Side
open scoped Topology

theorem deriv2_nonpos_of_isLocalMax {f : ℝ → ℝ} {a : ℝ} (hm : IsLocalMax f a)
    (hc : ContinuousAt f a) : deriv (deriv f) a ≤ 0 := by
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [hm, hmin] with t hu hl
    exact le_antisymm hu hl
  rw [he.deriv.deriv_eq, deriv_const', deriv_const] at hp
  exact lt_irrefl _ hp

theorem derivatives_of_isLocalMax_sub_mul {f g : ℝ → ℝ} {a ρ : ℝ}
    (hm : IsLocalMax (fun t => f t - ρ * g t) a)
    (hf : ContDiffAt ℝ 2 f a) (hg : ContDiffAt ℝ 2 g a) :
    deriv f a = ρ * deriv g a ∧ deriv (deriv f) a ≤ ρ * deriv (deriv g) a := by
  have hd : ∀ᶠ t in 𝓝 a, HasDerivAt (fun u => f u - ρ * g u)
      (deriv f t - ρ * deriv g t) t := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with t ht hu
    exact (ht.differentiableAt (by simp)).hasDerivAt.fun_sub
      ((hu.differentiableAt (by simp)).hasDerivAt.const_mul ρ)
  have h₁ := hd.self_of_nhds
  refine ⟨sub_eq_zero.mp (hm.hasDerivAt_eq_zero h₁), sub_nonpos.mp ?_⟩
  have he : deriv (fun t => f t - ρ * g t) =ᶠ[𝓝 a] fun t => deriv f t - ρ * deriv g t :=
    hd.mono fun _ h => h.deriv
  have hf' := (hf.derivWithin (m := 1) le_rfl).differentiableAt_one.hasDerivAt
  have hg' := (hg.derivWithin (m := 1) le_rfl).differentiableAt_one.hasDerivAt
  rw [← (hf'.fun_sub (hg'.const_mul ρ)).deriv, ← he.deriv_eq]
  exact deriv2_nonpos_of_isLocalMax hm h₁.continuousAt

namespace DiskChain

variable {n : ℕ} (C : DiskChain n)

theorem derivatives_of_isLocalMax_rotationSpan {Q : Pt} {ρ : ℝ} {f : ℝ → ℝ}
    (hm : IsLocalMax (fun t => f t - ρ * C.rotationSpan Q t) 0)
    (hf : ContDiffAt ℝ 2 f 0) :
    deriv f 0 = ρ * y Q ∧
      deriv (deriv f) 0 ≤ ρ * deriv (deriv (C.rotationSpan Q)) 0 := by
  have h := derivatives_of_isLocalMax_sub_mul hm hf
    ((C.contDiffAt_rotationSpan Q).of_le (by simp))
  rwa [(C.hasDerivAt_rotationSpan Q).deriv] at h

variable (i : Fin (n + 1))

theorem not_isLocalMax_linear_centerRotation {ρ : ℝ} (hρ : 0 < ρ) (k : ℝ) :
    ¬ IsLocalMax (fun t => k * t - ρ * C.rotationSpan (C.disk i).center t) 0 := by
  intro hm
  have hf : ContDiffAt ℝ 2 (fun t : ℝ => k * t) 0 := contDiffAt_const.mul contDiffAt_id
  have h := (C.derivatives_of_isLocalMax_rotationSpan hm hf).2
  rw [deriv_const_mul_id', deriv_const] at h
  exact (mul_neg_of_pos_of_neg hρ (C.deriv2_rotationSpan_center_neg i)).not_ge h

end DiskChain

theorem Ladder.isLeast_pathIncrement_of_critical_rails {n : ℕ} {i : Fin (n + 1)}
    {w v : Edge n → ℝ} {Δ : Side → ℝ} (hc : ∀ s, Critical w (.rail i s))
    (hd : ∀ q, Active w q → ∀ s, Edge.rail i s ∈ usedEdges q.val → pathIncrement w v q = Δ s) :
    IsLeast (pathIncrement w v '' {q | Active w q}) (min (Δ upper) (Δ lower)) := by
  have hmem (s : Side) : Δ s ∈ pathIncrement w v '' {q | Active w q} := by
    obtain ⟨q, hq, he⟩ := critical_iff_exists_active.mp (hc s)
    exact ⟨q, hq, hd q hq s he⟩
  constructor
  · rcases min_choice (Δ upper) (Δ lower) with h | h
    · rw [h]
      exact hmem upper
    · rw [h]
      exact hmem lower
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨s, he, _⟩ := existsUnique_rail q i
    rw [hd q hq s he]
    cases s
    · exact min_le_left _ _
    · exact min_le_right _ _
end DelaunayStretch
