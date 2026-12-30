import DelaunayChains.SaturatedGates.OppositeCauchy
import DelaunayChains.SaturatedGates.OppositeDefinite
import DelaunayChains.SaturatedGates.OppositeDistance

noncomputable section
namespace DelaunayChains.SaturatedGates
open Interfaces Ladder Side

variable {n N : ℕ} {C : DiskChain n} {l j r : Fin n}

section Curvature

variable (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ lower)
  (el : l.succ = j.castSucc) (er : r.castSucc = j.succ)
include el er

theorem equalArcDistance_second_le :
    let z₁ := oppositeLeftVector C j
    let z₂ := oppositeRightVector C j
    let A₁ := hl.leftTriangle
    let A₂ := hr.rightTriangle
    let φ := normalAngle C j
    deriv (deriv (equalArcDistance hl hr)) 0 ≤
      z₁.im * A₁.k ^ 2 * (crossingCoeff φ (normalAngle C l) - A₁.Λ) +
      z₂.im * A₂.k ^ 2 * (crossingCoeff φ (normalAngle C r) - A₂.Λ) := by
  intro z₁ z₂ A₁ A₂ φ
  obtain ⟨ht₁, hd₁, ht₂, hd₂, hD⟩ := opposite_crossing_weights hl hr el er
  obtain ⟨hy₁, hy₂⟩ := opposite_vectors_im_pos C j
  have hc := opposite_cauchySchwarz ht₁ hd₁ ht₂ hd₂
    z₁.im (normalAngle C l) A₁.k z₂.im (normalAngle C r) A₂.k
  rw [outerGap_mul_sub, outerGap_mul_sub, ← hD] at hc
  rw [(equalArcDistance_derivatives hl hr).2.deriv]
  refine (add_le_add le_rfl hc).trans_eq ?_
  rw [neg_add_eq_sub, add_sub_add_comm, crossing_contribution hy₁, crossing_contribution hy₂]

theorem equalArcDistance_second_neg
    (h₁ : (1 + Real.cos hl.leftTriangle.ω) / (2 * Real.sin hl.leftTriangle.ω) <
      hl.leftTriangle.Λ)
    (h₂ : (1 + Real.cos hr.rightTriangle.ω) / (2 * Real.sin hr.rightTriangle.ω) <
      hr.rightTriangle.Λ) :
    deriv (deriv (equalArcDistance hl hr)) 0 < 0 := by
  have term {i : Fin n} {A : ArcTriangle} {z : ℂ} (hy : 0 < z.im)
      (hω : A.ω = normalAngle C j - normalAngle C i)
      (hΛ : (1 + Real.cos A.ω) / (2 * Real.sin A.ω) < A.Λ) :
      z.im * A.k ^ 2 * (crossingCoeff (normalAngle C j) (normalAngle C i) - A.Λ) < 0 := by
    have hb := crossingCoeff_le (normalAngle_mem C j) (normalAngle_mem C i) (hω ▸ A.ω_mem)
    rw [← hω] at hb
    exact mul_neg_of_pos_of_neg (mul_pos hy (sq_pos_of_pos A.k_pos))
      (sub_neg.mpr (hb.trans_lt hΛ))
  obtain ⟨hy₁, hy₂⟩ := opposite_vectors_im_pos C j
  exact (equalArcDistance_second_le hl hr el er).trans_lt
    (add_neg (term hy₁ (hl.left_turn el).1 h₁) (term hy₂ (hr.right_turn er).1 h₂))

end Curvature

theorem MaximalSlackWedge.impossible {B : MaximalChainContract} (h : MaximalSlackWedge B N C j) :
    False := by
  obtain ⟨l, r, el, er⟩ := h.outer_gates
  obtain ⟨h₁, h₂⟩ := h.opposite_angle_bound
  exact (equalArcDistance_second_neg h.left h.right el er h₁ h₂).not_ge
    h.equalArcDistance_second_nonneg

theorem isSigned_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) : C.IsSigned := by
  rcases isSigned_or_opposite_wedges_of_maximal B hn hmax with hs | ⟨A, k, h, _⟩
  · exact hs
  · exact h.impossible.elim

theorem gate_saturation_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (j : Fin n) :
    |C.d j.castSucc.succ| = C.g j.castSucc.succ ∧
    |Fin.partialSum (railImbalance C) j.castSucc.succ| = C.h j.castSucc.succ ∧
    Critical C.weight (.rung j) := by
  have hs := isSigned_of_maximal B hn hmax
  refine ⟨hs.2 j, ?_, (balanced_of_maximal B hn hmax).isSigned_iff.mp hs j⟩
  rw [partialSum_railImbalance, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), hs.2 j, DiskChain.h]

end DelaunayChains.SaturatedGates
