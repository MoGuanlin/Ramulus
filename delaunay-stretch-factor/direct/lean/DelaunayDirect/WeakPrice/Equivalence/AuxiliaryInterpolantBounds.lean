module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryInterpolantConvexity
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set Metric

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n)

theorem q_support (h : D.WeaklyLegal) (i : Fin (n + 1)) {u v : ℝ}
    (hu : u ∈ Icc (D.mark i.castSucc) (D.mark i.succ)) (hv : v ∈ Icc (0 : ℝ) 1) :
    D.q u + D.pieceSlope i * (v - u) ≤ D.q v := by
  refine le_trans (le_of_eq ?_) (D.axisInterpolant_le_q h i hv)
  rw [D.q_eqOn i hu, pieceSlope, AuxiliaryCell.axisInterpolant_apply,
    AuxiliaryCell.axisInterpolant_apply]
  ring

theorem pieceSlope_mem_marks (h : D.WeaklyLegal) (i : Fin (n + 1)) :
    D.pieceSlope i ∈ Icc (D.mark i.succ) (1 + D.mark i.castSucc) := by
  have ha := D.mark_mem i.castSucc
  have hb := D.mark_mem i.succ
  have hab := D.mark_lt i
  constructor
  · have h₀ := D.q_support h i (right_mem_Icc.mpr hab.le) (left_mem_Icc.mpr zero_le_one)
    rw [D.q_zero] at h₀
    apply (mul_le_mul_iff_left₀ (ha.1.trans_lt hab)).mp
    linarith only [h₀, D.sq_le_q hb]
  · have h₁ := D.q_support h i (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr zero_le_one)
    rw [D.q_one] at h₁
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr (hab.trans_le hb.2))).mp
    linarith only [h₁, D.sq_le_q ha]

theorem pieceSlope_mem (h : D.WeaklyLegal) (i : Fin (n + 1)) :
    D.pieceSlope i ∈ Icc (0 : ℝ) 2 := by
  apply Icc_subset_Icc (D.mark_mem i.succ).1 _ (D.pieceSlope_mem_marks h i)
  linarith only [(D.mark_mem i.castSucc).2]

theorem center_re_mem (h : D.WeaklyLegal) (i : Fin (n + 1)) :
    (D.cell i).center.re ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := D.pieceSlope_mem h i
  unfold pieceSlope at hl hu
  constructor <;> linarith only [hl, hu]

end AuxiliaryDevelopment

def separatorBox (c : ℝ) : Set (ℝ × ℂ × ℂ) :=
  Icc (c ^ 2) (1 - c ^ 2) ×ˢ
    closedBall (0 : ℂ) (1 + 1 / (4 * c)) ×ˢ closedBall (0 : ℂ) (1 + 1 / (4 * c))

theorem isCompact_separatorBox (c : ℝ) : IsCompact (separatorBox c) :=
  isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem separatorBox_mark {c : ℝ} (hc : 0 < c) {p : ℝ × ℂ × ℂ}
    (hp : p ∈ separatorBox c) : p.1 ∈ Ioo (0 : ℝ) 1 :=
  Icc_subset_Ioo (pow_pos hc 2) (sub_lt_self _ (pow_pos hc 2)) hp.1

private theorem factor_le {x y u c : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : c ≤ y)
    (hp : x * y ≤ u * (1 - u)) : x ≤ 1 / (4 * c) := by
  apply (le_div_iff₀ (mul_pos (by norm_num) hc)).mpr
  linarith only [mul_le_mul_of_nonneg_left hy hx, hp, sq_nonneg (u - 1 / 2)]

namespace IsAuxiliaryThreshold

variable {n M B : ℕ} {r₀ : ℝ} {T : AuxiliaryTest n}
    (hr : IsAuxiliaryThreshold M B r₀) (hw : weakPrices.Nonempty) (hM : 3 ≤ M)
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
include hr hw hM hT

theorem separator_mark_mem (r : Fin n) :
    (T.separator r).u ∈ Icc (separatorClearance M B r₀ ^ 2)
      (1 - separatorClearance M B r₀ ^ 2) := by
  obtain ⟨hl, hu⟩ := hr.separator_product_mem hw hM hT r
  constructor
  · linarith only [hl.trans hu, sq_nonneg (T.separator r).u]
  · linarith only [hl.trans hu, sq_nonneg (1 - (T.separator r).u)]

theorem separator_dist_mem (r : Fin n) :
    dist (T.separator r).L (T.separator r).u ∈
        Icc (separatorClearance M B r₀) (1 / (4 * separatorClearance M B r₀)) ∧
      dist (T.separator r).U (T.separator r).u ∈
        Icc (separatorClearance M B r₀) (1 / (4 * separatorClearance M B r₀)) := by
  obtain ⟨hc, hl, hu⟩ := hr.separator_separation hw hM hT r
  have hp := (hr.separator_product_mem hw hM hT r).2
  exact ⟨⟨hl, factor_le hc dist_nonneg hu ((mul_comm _ _).trans_le hp)⟩,
    ⟨hu, factor_le hc dist_nonneg hl hp⟩⟩

theorem separator_length_mem (r : Fin n) :
    dist (T.separator r).L (T.separator r).U ∈
      Icc (2 * separatorClearance M B r₀) (1 / (2 * separatorClearance M B r₀)) := by
  obtain ⟨hl, hu⟩ := hr.separator_dist_mem hw hM hT r
  have hs := openSegment_subset_segment ℝ _ _ (T.separator r).onSide
  rw [← dist_add_dist_of_mem_segment hs, dist_comm _ (T.separator r).U, two_mul]
  refine ⟨add_le_add hl.1 hu.1, (add_le_add hl.2 hu.2).trans_eq ?_⟩
  ring

theorem separator_norm_le (r : Fin n) :
    ‖(T.separator r).L‖ ≤ 1 + 1 / (4 * separatorClearance M B r₀) ∧
      ‖(T.separator r).U‖ ≤ 1 + 1 / (4 * separatorClearance M B r₀) := by
  obtain ⟨hl, hu⟩ := hr.separator_dist_mem hw hM hT r
  have hm : ‖((T.separator r).u : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (T.separator r).interior.1]
    exact (T.separator r).interior.2.le
  have bound {z : ℂ} (hz : dist z (T.separator r).u ≤ 1 / (4 * separatorClearance M B r₀)) :
      ‖z‖ ≤ 1 + 1 / (4 * separatorClearance M B r₀) := by
    rw [dist_eq_norm] at hz
    exact (sub_le_iff_le_add'.mp (norm_sub_norm_le z _)).trans (add_le_add hm hz)
  exact ⟨bound hl.2, bound hu.2⟩

theorem separator_mem_box (r : Fin n) :
    ((T.separator r).u, (T.separator r).L, (T.separator r).U) ∈
      separatorBox (separatorClearance M B r₀) := by
  obtain ⟨hl, hu⟩ := hr.separator_norm_le hw hM hT r
  exact ⟨hr.separator_mark_mem hw hM hT r, mem_closedBall.mpr (by rwa [dist_zero_right]),
    mem_closedBall.mpr (by rwa [dist_zero_right])⟩

end IsAuxiliaryThreshold

end DelaunayDirect.SaturatedPrice
