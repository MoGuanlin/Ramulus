module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryCellInterpolant
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set AffineMap TerminalRefinement
open scoped ComplexConjugate

namespace AuxiliaryCell

private theorem cot_rotation {a : ℝ} (ha : a ∈ Ioo 0 π) :
    1 + circleMap 0 1 (2 * a) +
      (cot a : ℂ) * Complex.I * (circleMap 0 1 (2 * a) - 1) = 0 := by
  have hs := sin_pos_of_mem_Ioo ha
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
      Complex.I_re, Complex.I_im, circleMap_zero_re, circleMap_zero_im,
      mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero, sub_zero,
      cot_eq_cos_div_sin, sin_two_mul]
  · rw [cos_two_mul]
    field_simp
    ring
  · rw [cos_two_mul_eq_one_sub]
    field_simp
    ring

theorem twice_center {a b : Option Separator} (C : AuxiliaryCell a b) (i : C.Vertex) :
    2 * C.center = C.vertex i + C.vertex (i + 1) +
      (cot (oppositeAngle C.θ i) : ℂ) * Complex.I * (C.vertex (i + 1) - C.vertex i) := by
  have h := cot_rotation (C.ordered.oppositeAngle_mem i)
  rw [show 2 * oppositeAngle C.θ i = gap C.θ i by unfold oppositeAngle; ring] at h
  have he := congrArg (fun z => z * (C.vertex i - C.center)) h
  rw [add_mul, add_mul, one_mul, mul_assoc _ (_ - 1), sub_mul, one_mul,
    C.rotate_gap, zero_mul] at he
  linear_combination -he

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n)

theorem center_jump (r : Fin n) :
    2 * ((D.cell r.castSucc).center - (D.cell r.succ).center) =
      ↑(cot (D.exitAngle r) + cot (D.entryAngle r)) * Complex.I *
        ((D.separator r).U - (D.separator r).L) := by
  rw [mul_sub, (D.cell r.castSucc).twice_center (D.cell r.castSucc).exit,
    (D.cell r.succ).twice_center (D.cell r.succ).entry, (D.exit_endpoints r).1,
    (D.exit_endpoints r).2, (D.entry_endpoints r).1, (D.entry_endpoints r).2,
    exitAngle, entryAngle, Complex.ofReal_add]
  ring

theorem interpolant_jump (r : Fin n) (z : ℂ) :
    (D.cell r.castSucc).interpolant z - (D.cell r.succ).interpolant z =
      (cot (D.exitAngle r) + cot (D.entryAngle r)) *
        sideDet (D.separator r).L (D.separator r).U z := by
  have he := D.interpolant_eqOn_separator_line r (left_mem_affineSpan_pair _ _ _)
  rw [← sub_sub_sub_cancel_right _ _ ((D.cell r.castSucc).interpolant (D.separator r).L),
    AuxiliaryCell.interpolant_sub, he, AuxiliaryCell.interpolant_sub, ← mul_sub,
    ← Complex.sub_re, ← sub_mul, ← map_sub]
  have h := congrArg (fun w : ℂ => (conj w * (z - (D.separator r).L)).re) (D.center_jump r)
  rw [map_mul, map_ofNat, mul_assoc, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at h
  rw [h, sideDet, transitDet_eq_im]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im]
  ring

def pieceSlope (i : Fin (n + 1)) : ℝ := 2 * (D.cell i).center.re

theorem slope_jump_cot (r : Fin n) :
    D.pieceSlope r.succ - D.pieceSlope r.castSucc =
      ((D.separator r).U.im - (D.separator r).L.im) *
        (cot (D.exitAngle r) + cot (D.entryAngle r)) := by
  have h := congrArg Complex.re (D.center_jump r)
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat] at h
  unfold pieceSlope
  linarith only [h]

theorem slope_jump (r : Fin n) :
    D.pieceSlope r.succ - D.pieceSlope r.castSucc =
      ((D.separator r).U.im - (D.separator r).L.im) *
        (sin (D.exitAngle r + D.entryAngle r) / (sin (D.exitAngle r) * sin (D.entryAngle r))) := by
  have he := sin_pos_of_mem_Ioo (D.exitAngle_mem r)
  have hi := sin_pos_of_mem_Ioo (D.entryAngle_mem r)
  rw [D.slope_jump_cot, cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_add]
  congr 1
  field_simp
  ring

theorem slope_jump_nonneg_iff (r : Fin n) :
    0 ≤ D.pieceSlope r.succ - D.pieceSlope r.castSucc ↔
      D.exitAngle r + D.entryAngle r ≤ π := by
  have he := D.exitAngle_mem r
  have hi := D.entryAngle_mem r
  have hp := mul_pos (sin_pos_of_mem_Ioo he) (sin_pos_of_mem_Ioo hi)
  rw [D.slope_jump, mul_nonneg_iff_right_nonneg_of_pos (D.separator r).height_pos,
    le_div_iff₀ hp, zero_mul]
  refine ⟨fun hs => ?_, sin_nonneg_of_nonneg_of_le_pi (add_pos he.1 hi.1).le⟩
  by_contra! h
  have hpos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith only [he.2, hi.2])
  rw [sin_sub_pi] at hpos
  exact (neg_pos.mp hpos).not_ge hs

theorem axisInterpolant_jump (r : Fin n) (u : ℝ) :
    (D.cell r.succ).axisInterpolant u - (D.cell r.castSucc).axisInterpolant u =
      (D.pieceSlope r.succ - D.pieceSlope r.castSucc) * (u - (D.separator r).u) := by
  rw [← neg_sub, AuxiliaryCell.axisInterpolant_eq, AuxiliaryCell.axisInterpolant_eq,
    D.interpolant_jump, (D.separator r).sideDet_axis, D.slope_jump_cot]
  ring

private theorem le_of_adjacent_le {α : Type*} [Preorder α] (f : Fin (n + 1) → α)
    {i j : Fin (n + 1)} (hij : i ≤ j)
    (h : ∀ r : Fin n, i ≤ r.castSucc → r.succ ≤ j → f r.castSucc ≤ f r.succ) :
    f i ≤ f j := by
  induction j using Fin.induction with
  | zero => exact (congrArg f (hij.antisymm (Fin.zero_le i))).le
  | succ r ih =>
    rcases hij.eq_or_lt with he | hl
    · exact (congrArg f he).le
    have hi := Fin.le_castSucc_iff.mpr hl
    exact (ih hi fun s hs ht => h s hs (ht.trans r.castSucc_le_succ)).trans (h r hi le_rfl)

theorem axisInterpolant_le_q (h : D.WeaklyLegal) (i : Fin (n + 1)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : (D.cell i).axisInterpolant u ≤ D.q u := by
  obtain ⟨j, hj⟩ := D.exists_piece hu
  rw [D.q_eqOn j hj]
  have hn (r : Fin n) := (D.slope_jump_nonneg_iff r).mpr (h r)
  rcases le_total i j with hij | hji
  · refine le_of_adjacent_le (fun k => (D.cell k).axisInterpolant u) hij fun r _ hr => ?_
    rw [← sub_nonneg, D.axisInterpolant_jump, ← D.mark_internal]
    exact mul_nonneg (hn r) (sub_nonneg.mpr
      ((D.strictMono_mark.monotone (Fin.castSucc_le_castSucc_iff.mpr hr)).trans hj.1))
  · refine le_of_adjacent_le (α := ℝᵒᵈ) (fun k => (D.cell k).axisInterpolant u) hji
      fun r hr _ => ?_
    change (D.cell r.succ).axisInterpolant u ≤ (D.cell r.castSucc).axisInterpolant u
    rw [← sub_nonpos, D.axisInterpolant_jump, ← D.mark_internal]
    exact mul_nonpos_of_nonneg_of_nonpos (hn r) (sub_nonpos.mpr
      (hj.2.trans (D.strictMono_mark.monotone (Fin.succ_le_succ_iff.mpr hr))))

theorem convexOn_q (h : D.WeaklyLegal) : ConvexOn ℝ (Icc 0 1) D.q := by
  have hc : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc _ _
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨i, hi⟩ := D.exists_piece (hc hx hy ha hb hab)
  have he := eq_sub_of_add_eq hab
  rw [D.q_eqOn i hi, he, ← lineMap_apply_module, apply_lineMap, lineMap_apply_module, ← he]
  exact add_le_add (mul_le_mul_of_nonneg_left (D.axisInterpolant_le_q h i hx) ha)
    (mul_le_mul_of_nonneg_left (D.axisInterpolant_le_q h i hy) hb)

theorem q_le (h : D.WeaklyLegal) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : D.q u ≤ u := by
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, D.q_zero, D.q_one] using
    (D.convexOn_q h).2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

theorem q_sub_sq_le (h : D.WeaklyLegal) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    D.q u - u ^ 2 ≤ u * (1 - u) := by
  rw [mul_sub, mul_one, ← sq]
  exact sub_le_sub (D.q_le h hu) le_rfl

theorem separator_product_le (h : D.WeaklyLegal) (r : Fin n) :
    dist (D.separator r).U (D.separator r).u * dist (D.separator r).L (D.separator r).u ≤
      (D.separator r).u * (1 - (D.separator r).u) := by
  rw [D.separator_product]
  exact D.q_sub_sq_le h (Ioo_subset_Icc_self (D.separator r).interior)

end AuxiliaryDevelopment

theorem IsAuxiliaryThreshold.separator_product_mem {n M B : ℕ} {r₀ : ℝ}
    {T : AuxiliaryTest n} (hr : IsAuxiliaryThreshold M B r₀)
    (hw : weakPrices.Nonempty) (hM : 3 ≤ M) (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
    (r : Fin n) :
    dist (T.separator r).U (T.separator r).u * dist (T.separator r).L (T.separator r).u ∈
      Icc (separatorClearance M B r₀ ^ 2) ((T.separator r).u * (1 - (T.separator r).u)) := by
  refine ⟨?_, T.separator_product_le (fun j => (T.strictlyLegal j).le) r⟩
  rw [T.separator_product]
  exact hr.separatorClearance_sq_le hw hM hT r

end DelaunayDirect.SaturatedPrice
