module

public import DelaunayStretch.Shape.SimultaneousTranslations
public import DelaunayStretch.UpperBound.SignedCircleCosts.Tilt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter SignedCircleCosts
open scoped ContDiff Topology

variable {n m : ℕ} {marks : Finset (Fin (n + 1))} {i : Fin (n + 1)}

variable (C : DiskChain n)

theorem markVelocity_single (hi : i ∈ marks) (a : ℝ) :
    C.markVelocity marks (fun k => if k = i then a else 0) = a • C.normal i.castSucc := by
  rw [markVelocity, Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro k _ hk
    simp [hk]

theorem markVelocity_add (marks : Finset (Fin (n + 1))) (v w : Fin (n + 1) → ℝ) :
    C.markVelocity marks (fun i => v i + w i) =
      C.markVelocity marks v + C.markVelocity marks w := by
  simp only [markVelocity, add_smul, Finset.sum_add_distrib]

theorem exists_horizontal_markVelocity (hcard : 1 < marks.card) :
    ∃ v, y (C.markVelocity marks v) = 0 ∧ ∃ i ∈ marks, v i ≠ 0 := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  by_cases hy : y (C.normal i.castSucc) = 0
  · refine ⟨fun k => if k = i then 1 else 0, ?_, i, hi, by simp⟩
    rw [C.markVelocity_single hi, one_smul, hy]
  refine ⟨fun k => (if k = i then y (C.normal j.castSucc) else 0) +
    (if k = j then -y (C.normal i.castSucc) else 0), ?_, j, hj, ?_⟩
  · rw [C.markVelocity_add, C.markVelocity_single hi, C.markVelocity_single hj]
    change y (C.normal j.castSucc) * y (C.normal i.castSucc) +
      -y (C.normal i.castSucc) * y (C.normal j.castSucc) = 0
    ring
  · simp [hij.symm, hy]

theorem eventuallyEq_norm_add_of_horizontal {V : Pt} (hy : y V = 0) :
    (fun t : ℝ => ‖C.pos .sink - C.pos .source + t • V‖) =ᶠ[𝓝 0]
      fun t => C.L + t * x V := by
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < C.L + t * x V :=
    continuousAt_const.eventually_lt
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      (by simpa using C.L_pos)
  filter_upwards [hp] with t ht
  have he : C.pos .sink - C.pos .source + t • V = !₂[C.L + t * x V, 0] := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · change x (C.pos .sink) - x (C.pos .source) + t * x V = C.L + t * x V
      rw [C.L_eq]
    · change y (C.pos .sink) - y (C.pos .source) + t * y V = 0
      rw [C.sink_axis, C.source_axis, hy, sub_zero, mul_zero, add_zero]
  rw [he, norm_horizontal ht.le]

theorem contDiff_markIncrement (marks : Finset (Fin (n + 1))) (v : Fin (n + 1) → ℝ) :
    ContDiff ℝ ω (C.markIncrement marks v) := by
  unfold markIncrement
  refine ContDiff.sum fun i _ => ?_
  exact ((contDiff_parallelRail _).comp
    (contDiff_const.add (contDiff_id.mul contDiff_const))).sub contDiff_const

variable {C}
namespace Admissible

variable (hb : C.Admissible m marks) (v : Fin (n + 1) → ℝ)
include hb

theorem hasDerivAt_markIncrement (t : ℝ) :
    HasDerivAt (C.markIncrement marks v)
      (∑ i ∈ marks, deriv (parallelRail (C.h i.castSucc))
        (midpointDistance C i + t * v i) * v i) t := by
  unfold markIncrement
  refine HasDerivAt.fun_sum fun i hi => ?_
  have hd := (hasDerivAt_mul_const (x := t) (v i)).const_add (midpointDistance C i)
  have hf := (hasDerivAt_parallelRail (hb.eligible i hi).h_pos
    (midpointDistance C i + t * v i)).differentiableAt.hasDerivAt
  exact (hf.comp t hd).sub_const _

theorem hasDerivAt_deriv_markIncrement (t : ℝ) :
    HasDerivAt (deriv (C.markIncrement marks v))
      (∑ i ∈ marks, v i ^ 2 * deriv (deriv (parallelRail (C.h i.castSucc)))
        (midpointDistance C i + t * v i)) t := by
  rw [funext fun u => (hb.hasDerivAt_markIncrement v u).deriv]
  refine HasDerivAt.fun_sum fun i hi => ?_
  have hd := (hasDerivAt_mul_const (x := t) (v i)).const_add (midpointDistance C i)
  have hf := (hasDerivAt_deriv_parallelRail (hb.eligible i hi).h_pos
    (midpointDistance C i + t * v i)).differentiableAt.hasDerivAt
  refine ((hf.comp t hd).mul_const (v i)).congr_deriv ?_
  rw [mul_assoc, ← sq, mul_comm]

theorem deriv2_markIncrement :
    deriv (deriv (C.markIncrement marks v)) 0 =
      ∑ i ∈ marks, v i ^ 2 * deriv (deriv (parallelRail (C.h i.castSucc)))
        (midpointDistance C i) := by
  simpa only [zero_mul, add_zero] using (hb.hasDerivAt_deriv_markIncrement v 0).deriv

theorem deriv2_markIncrement_pos (hv : ∃ i ∈ marks, v i ≠ 0) :
    0 < deriv (deriv (C.markIncrement marks v)) 0 := by
  rw [hb.deriv2_markIncrement v]
  have hp (i) (hi : i ∈ marks) := deriv2_parallelRail_pos
    (hb.eligible i hi).h_pos (hb.eligible i hi).midpointDistance_pos
  obtain ⟨i, hi, hv⟩ := hv
  exact Finset.sum_pos' (fun j hj => mul_nonneg (sq_nonneg _) (hp j hj).le)
    ⟨i, hi, mul_pos (sq_pos_of_ne_zero hv) (hp i hi)⟩

end Admissible

namespace IsBudgetMaximizer

variable (h : C.IsBudgetMaximizer m marks)
include h

theorem deriv2_markIncrement_nonpos_of_horizontal {v : Fin (n + 1) → ℝ}
    (hy : y (C.markVelocity marks v) = 0) :
    deriv (deriv (C.markIncrement marks v)) 0 ≤ 0 := by
  let a := x (C.markVelocity marks v)
  have hm : IsLocalMax (fun t => C.markIncrement marks v t - B_m m * (C.L + t * a)) 0 := by
    apply (h.isLocalMax_markIncrement v).congr
    filter_upwards [C.eventuallyEq_norm_add_of_horizontal hy] with t ht
    rw [ht]
  have hf : ContDiffAt ℝ 2 (C.markIncrement marks v) 0 :=
    (C.contDiff_markIncrement marks v).contDiffAt.of_le (by simp)
  have hg : ContDiffAt ℝ 2 (fun t : ℝ => C.L + t * a) 0 :=
    contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
  have h₂ := (derivatives_of_isLocalMax_sub_mul hm hf hg).2
  rwa [funext fun t : ℝ => ((hasDerivAt_mul_const (x := t) a).const_add C.L).deriv,
    deriv_const, mul_zero] at h₂

theorem y_markVelocity_ne_zero {v : Fin (n + 1) → ℝ} (hv : ∃ i ∈ marks, v i ≠ 0) :
    y (C.markVelocity marks v) ≠ 0 := fun hy =>
  (h.admissible.deriv2_markIncrement_pos v hv).not_ge
    (h.deriv2_markIncrement_nonpos_of_horizontal hy)

theorem card_marks_le_one : marks.card ≤ 1 := by
  by_contra! hc
  obtain ⟨v, hy, hv⟩ := C.exists_horizontal_markVelocity hc
  exact h.y_markVelocity_ne_zero hv hy

theorem ordinary_of_ne_mark {j : Fin (n + 1)} (hi : i ∈ marks) (hne : j ≠ i) :
    j ∉ marks := fun hj => hne (Finset.card_le_one_iff.mp h.card_marks_le_one hj hi)

end IsBudgetMaximizer
end DelaunayStretch.DiskChain
