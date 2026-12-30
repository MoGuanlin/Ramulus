module

public import DelaunayChains.MaximalChain.PairedAdmissibility
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain

theorem HasTwoDerivsAt.not_isLocalMin {f : ℝ → ℝ} {v a t : ℝ}
    (h : HasTwoDerivsAt f v a t) (ha : a < 0) : ¬ IsLocalMin f t := by
  have hneg : HasTwoDerivsAt (fun s => -f s) (-v) (-a) t := by
    simpa only [neg_one_mul] using h.const_mul (-1)
  exact fun hm => hneg.not_isLocalMax (neg_pos.mpr ha) hm.neg

variable {n k : ℕ} {C : DiskChain n}

namespace pairedRotation

variable (C) (i j : Fin (n + 1))

theorem displacement_derivatives (hn : IsNormalized C) :
    HasTwoDerivsAt (fun t => x (displacement C i j t))
      (y (C.disk j).center / (C.disk j).radius - y (C.disk i).center / (C.disk i).radius)
      ((x (C.disk j).center - 1) / (C.disk j).radius ^ 2 -
        x (C.disk i).center / (C.disk i).radius ^ 2) 0 ∧
    HasTwoDerivsAt (fun t => y (displacement C i j t))
      ((1 - x (C.disk j).center) / (C.disk j).radius + x (C.disk i).center / (C.disk i).radius)
      (y (C.disk j).center / (C.disk j).radius ^ 2 -
        y (C.disk i).center / (C.disk i).radius ^ 2) 0 := by
  have hu := rotateAbout_derivatives (C.disk i).center (C.pos .source) (C.disk i).radius⁻¹
  have hv := rotateAbout_derivatives (C.disk j).center (C.pos .sink) (C.disk j).radius⁻¹
  simpa only [inv_pow, inv_mul_eq_div, hn.source_x, hn.sink_x, C.source_axis, C.sink_axis,
    sub_zero, zero_sub, neg_div, sub_neg_eq_add] using! And.intro (hv.1.sub hu.1) (hv.2.sub hu.2)

theorem separation_derivatives (hn : IsNormalized C) :
    HasTwoDerivsAt (fun t => ‖displacement C i j t‖)
      (y (C.disk j).center / (C.disk j).radius - y (C.disk i).center / (C.disk i).radius)
      ((x (C.disk i).center / (C.disk i).radius +
        (1 - x (C.disk j).center) / (C.disk j).radius) ^ 2 -
        x (C.disk i).center / (C.disk i).radius ^ 2 -
        (1 - x (C.disk j).center) / (C.disk j).radius ^ 2) 0 := by
  obtain ⟨hx, hy⟩ := displacement_derivatives C i j hn
  convert MaximalChain.separation_derivatives (displacement_zero C i j hn) hx hy using 1
  ring

theorem weighted_sq_gap (a b r s : ℝ) :
    (a + b) * (a / r ^ 2 + b / s ^ 2) - (a / r + b / s) ^ 2 =
      a * b * (r⁻¹ - s⁻¹) ^ 2 := by
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem weighted_sq_lt {a b r s : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1)
    (hr : 0 < r) (hs : 0 < s) : (a / r + b / s) ^ 2 < a / r ^ 2 + b / s ^ 2 := by
  have hcs : (a / r + b / s) ^ 2 ≤ (a + b) * (a / r ^ 2 + b / s ^ 2) := by
    rw [← sub_nonneg, weighted_sq_gap]
    exact mul_nonneg (mul_pos ha hb).le (sq_nonneg _)
  have hp := add_pos (div_pos ha (sq_pos_of_pos hr)) (div_pos hb (sq_pos_of_pos hs))
  exact hcs.trans_lt (mul_lt_of_lt_one_left hp hab)

variable {C i j} (hij : i < j) (hn : IsNormalized C)
include hij hn

theorem separation_curvature_neg :
    deriv (deriv (fun t => ‖displacement C i j t‖)) 0 < 0 := by
  rw [(separation_derivatives C i j hn).second.deriv, sub_sub, sub_neg]
  have hab : x (C.disk i).center + (1 - x (C.disk j).center) < 1 := by
    rw [add_comm]
    exact (add_lt_add_of_le_of_lt le_rfl (C.centers hij)).trans_eq (sub_add_cancel _ _)
  exact weighted_sq_lt (hn.centerX_mem i).1 (sub_pos.mpr (hn.centerX_mem j).2) hab
    (C.disk i).radius_pos (C.disk j).radius_pos

theorem not_isLocalMin_separation : ¬ IsLocalMin (fun t => ‖displacement C i j t‖) 0 := by
  have hd := separation_derivatives C i j hn
  have hneg := separation_curvature_neg hij hn
  rw [hd.second.deriv] at hneg
  exact hd.not_isLocalMin hneg

end pairedRotation

theorem vertex_of_normalized_maximizer (hn : IsNormalized C) (hk : n + 1 ≤ k)
    (hmax : C.P = R_n k) :
    railHalfDiff C ∈ (turnPolytope (railMean C) C.h).extremePoints ℝ := by
  have hz := railHalfDiff_mem_of_maximizer hk
    (show C.P = R_n k * C.L by rw [hn.L_eq_one, mul_one, hmax])
  apply (vertexCriterion hz).mpr
  intro p q B i hi j hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact pairedRotation.not_isLocalMin_separation hij hn
      (pairedRotation.isLocalMin_separation hij hn B hi hj hk hmax)
  · exact pairedRotation.not_isLocalMin_separation hji hn
      (pairedRotation.isLocalMin_separation hji hn B hj hi hk hmax)

section Normalization

variable (C)

theorem normalizedChain_railMean (i : Fin (n + 1)) :
    railMean (normalizedChain C) i = railMean C i / C.L := by
  simp only [railMean, normalizedChain_rail, ← add_div]
  exact div_right_comm _ _ _

theorem normalizedChain_railHalfDiff (i : Fin (n + 1)) :
    railHalfDiff (normalizedChain C) i = railHalfDiff C i / C.L := by
  simp only [railHalfDiff, normalizedChain_rail, ← sub_div]
  exact div_right_comm _ _ _

theorem normalizedChain_h (l : Fin (n + 2)) : (normalizedChain C).h l = C.h l / C.L := by
  simp only [DiskChain.h, normalizedChain_g]
  exact div_right_comm _ _ _

theorem normalizedChain_partialSum (l : Fin (n + 2)) :
    Fin.partialSum (railHalfDiff (normalizedChain C)) l =
      Fin.partialSum (railHalfDiff C) l / C.L := by
  simp only [partialSum_eq_sum_stripDisks, normalizedChain_railHalfDiff, Finset.sum_div]

theorem normalizedChain_railHalfDiff_mem_iff :
    railHalfDiff (normalizedChain C) ∈
      turnPolytope (railMean (normalizedChain C)) (normalizedChain C).h ↔
    railHalfDiff C ∈ turnPolytope (railMean C) C.h := by
  simp only [turnPolytope, Set.mem_ofPred_eq, normalizedChain_railMean,
    normalizedChain_railHalfDiff, normalizedChain_partialSum, normalizedChain_h, abs_div,
    abs_of_pos C.L_pos, div_le_div_iff_of_pos_right C.L_pos, div_eq_zero_iff, C.L_pos.ne', or_false]

theorem normalizedChain_turnCut_iff (l : Fin (n + 2)) :
    TurnCut (normalizedChain C).h (railHalfDiff (normalizedChain C)) l ↔
      TurnCut C.h (railHalfDiff C) l := by
  rw [TurnCut, TurnCut, normalizedChain_partialSum, normalizedChain_h, abs_div,
    abs_of_pos C.L_pos, div_left_inj₀ C.L_pos.ne']

theorem normalizedChain_turnBlock_iff (p q : Fin (n + 2)) :
    TurnBlock (normalizedChain C).h (railHalfDiff (normalizedChain C)) p q ↔
      TurnBlock C.h (railHalfDiff C) p q := by
  have hc := normalizedChain_turnCut_iff C
  constructor
  · intro B
    exact ⟨B.lt, (hc p).mp B.left, (hc q).mp B.right,
      fun l hl hr h => B.interior l hl hr ((hc l).mpr h)⟩
  · intro B
    exact ⟨B.lt, (hc p).mpr B.left, (hc q).mpr B.right,
      fun l hl hr h => B.interior l hl hr ((hc l).mp h)⟩

theorem normalizedChain_strictBlockDisks (p q : Fin (n + 2)) :
    strictBlockDisks (railMean (normalizedChain C)) (railHalfDiff (normalizedChain C)) p q =
      strictBlockDisks (railMean C) (railHalfDiff C) p q := by
  simp only [strictBlockDisks, normalizedChain_railMean, normalizedChain_railHalfDiff,
    abs_div, abs_of_pos C.L_pos, div_lt_div_iff_of_pos_right C.L_pos]

theorem normalizedChain_vertex_iff :
    railHalfDiff (normalizedChain C) ∈
      (turnPolytope (railMean (normalizedChain C)) (normalizedChain C).h).extremePoints ℝ ↔
    railHalfDiff C ∈ (turnPolytope (railMean C) C.h).extremePoints ℝ := by
  have hm := normalizedChain_railHalfDiff_mem_iff C
  by_cases hz : railHalfDiff C ∈ turnPolytope (railMean C) C.h
  · simp only [vertexCriterion (hm.mpr hz), vertexCriterion hz,
      normalizedChain_turnBlock_iff, normalizedChain_strictBlockDisks]
  · exact iff_of_false (fun hv => hz (hm.mp hv.1)) (fun hv => hz hv.1)

end Normalization

theorem vertex_of_maximizer (hk : n + 1 ≤ k) (hmax : C.P = R_n k * C.L) :
    railHalfDiff C ∈ (turnPolytope (railMean C) C.h).extremePoints ℝ := by
  have hm := (normalizedChain_P C).trans ((div_eq_iff C.L_pos.ne').mpr hmax)
  exact (normalizedChain_vertex_iff C).mp
    (vertex_of_normalized_maximizer (normalizedChain_isNormalized C) hk hm)

end DelaunayChains.MaximalChain
