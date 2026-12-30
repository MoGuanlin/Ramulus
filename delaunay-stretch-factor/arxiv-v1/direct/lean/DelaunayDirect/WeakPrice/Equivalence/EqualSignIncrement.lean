module

public import DelaunayDirect.WeakPrice.Equivalence.DirectionalCoefficients
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set MeasureTheory Filter
open scoped Topology
open TerminalRefinement (isProbabilityMeasure_shiftBallMeasure
  shiftBallMeasure_absolutelyContinuous)

variable {e b a V ε : ℝ} {u w : ℝ → ℝ → ℝ}

namespace EqualSignSegment

variable (p : EqualSignSegment e b)

def lengthAt (a : ℝ) : ℝ := p.v a * markDistance (Δ 1 1 e b) e b p.r p.s

@[simp] theorem lengthAt_start : p.lengthAt e = 0 := by
  rw [lengthAt, v_start, zero_mul]

@[simp] theorem lengthAt_end :
    p.lengthAt b = markDistance (Δ 1 1 e b) e b p.r p.s := by
  rw [lengthAt, v_end, one_mul]

theorem hasDerivAt_lengthAt (ha : a ∈ Icc e b) :
    HasDerivAt p.lengthAt (markSpeed a (p.position a) (deriv p.z a)) a := by
  rw [p.markSpeed_eq ha]
  exact (p.hasDerivAt_v ha).differentiableAt.hasDerivAt.mul_const _

def JWithLength (V : ℝ) (u : ℝ → ℝ → ℝ) (a : ℝ) : ℝ :=
  J u 1 a (p.position a) + V * p.lengthAt a

theorem hasDerivAt_JWithLength (V : ℝ) (ha : a ∈ Icc e b)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (a, p.position a)) :
    HasDerivAt (p.JWithLength V u)
      (JRate u a (p.position a) (deriv p.z a) +
        V * markSpeed a (p.position a) (deriv p.z a)) a :=
  (hasDerivAt_J (Icc_subset_Ioo p.pos p.lt_pi ha) (p.hasDerivAt_z ha) (p.z_eq ha) hu).fun_add
    ((p.hasDerivAt_lengthAt ha).const_mul V)

theorem J_sub_le_of_direction
    (hu : ∀ y ∈ p.graph, DifferentiableAt ℝ (Function.uncurry u) y)
    (ht : ∀ a ∈ Icc e b, -ε ≤ JRate u a (p.position a) (deriv p.z a) +
      V * markSpeed a (p.position a) (deriv p.z a)) :
    J u 1 e p.r - J u 1 b p.s ≤ V * markDistance (Δ 1 1 e b) e b p.r p.s + ε * (b - e) := by
  have hd (a : ℝ) (ha : a ∈ Icc e b) :=
    p.hasDerivAt_JWithLength V ha (hu _ (p.mem_graph ha))
  have hle (a : ℝ) (ha : a ∈ Icc e b) : -ε ≤ deriv (p.JWithLength V u) a := by
    rw [(hd a ha).deriv]
    exact ht a ha
  have h := (convex_Icc e b).mul_sub_le_image_sub_of_le_deriv
    (HasDerivAt.continuousOn hd)
    (fun a ha => (hd a (interior_subset ha)).differentiableAt.differentiableWithinAt)
    (fun a ha => hle a (interior_subset ha))
    e (left_mem_Icc.mpr p.lt.le) b (right_mem_Icc.mpr p.lt.le) p.lt.le
  simp only [JWithLength, position_start, position_end, lengthAt_start, lengthAt_end,
    mul_zero, add_zero] at h
  linarith only [h]

theorem abs_J_sub_le (hc : ∀ y ∈ p.graph, |Function.uncurry u y - Function.uncurry w y| ≤ ε)
    (ha : a ∈ Icc e b) :
    |J u 1 a (p.position a) - J w 1 a (p.position a)| ≤ ε := by
  rw [J, J, one_mul, sub_sub_sub_cancel_right, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one a)).trans (hc _ (p.mem_graph ha))

theorem abs_J_increment_sub_le
    (hc : ∀ y ∈ p.graph, |Function.uncurry u y - Function.uncurry w y| ≤ ε) :
    |(J u 1 e p.r - J u 1 b p.s) - (J w 1 e p.r - J w 1 b p.s)| ≤ 2 * ε := by
  have he := p.abs_J_sub_le hc (left_mem_Icc.mpr p.lt.le)
  have hb := p.abs_J_sub_le hc (right_mem_Icc.mpr p.lt.le)
  rw [position_start] at he
  rw [position_end] at hb
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add he hb)

theorem J_sub_le_of_approximation {η : ℝ}
    (hu : ∀ y ∈ p.graph, DifferentiableAt ℝ (Function.uncurry u) y)
    (hc : ∀ y ∈ p.graph, |Function.uncurry u y - Function.uncurry w y| ≤ η)
    (ht : ∀ a ∈ Icc e b, -ε ≤ JRate u a (p.position a) (deriv p.z a) +
      V * markSpeed a (p.position a) (deriv p.z a)) :
    J w 1 e p.r - J w 1 b p.s ≤
      V * markDistance (Δ 1 1 e b) e b p.r p.s + ε * (b - e) + 2 * η := by
  have h := (abs_sub_le_iff.mp (p.abs_J_increment_sub_le hc)).2
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add (p.J_sub_le_of_direction hu ht) le_rfl)

theorem J_sub_le (hw : Candidate V w) (hD : Differential V w) :
    J w 1 e p.r - J w 1 b p.s ≤ V * markDistance (Δ 1 1 e b) e b p.r p.s := by
  obtain ⟨δ, hδ, C, _, h⟩ :=
    hw.exists_directionalAverage_bounds hD p.isCompact_graph p.graph_subset
  let B := V * markDistance (Δ 1 1 e b) e b p.r p.s
  have hzero : Tendsto (fun d : ℝ => C * d) (𝓝[>] 0) (𝓝 (C * 0)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have hlim : Tendsto (fun d => B + C * d * (b - e) + 2 * (C * d)) (𝓝[>] 0) (𝓝 B) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((hzero.mul_const (b - e)).const_add B).add (hzero.const_mul 2)
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hδ] with d hd
  have := isProbabilityMeasure_shiftBallMeasure (volume : Measure (ℝ × ℝ)) hd.1
  have hu := h d hd (shiftBallMeasure_absolutelyContinuous volume d)
  exact p.J_sub_le_of_approximation (fun y hy => (hu y hy).1)
    (fun y hy => (hu y hy).2.1) (fun a ha => (hu _ (p.mem_graph ha)).2.2 (deriv p.z a))

end EqualSignSegment

theorem Candidate.pos_pos_interior (hw : Candidate V w) (hD : Differential V w)
    (he : 0 < e) (heb : e < b) (hb : b < π)
    {r s : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    J w 1 e r - J w 1 b s ≤ V * markDistance (Δ 1 1 e b) e b r s :=
  (EqualSignSegment.mk r s he heb hb hr hs).J_sub_le hw hD

end DelaunayDirect.SaturatedPrice
