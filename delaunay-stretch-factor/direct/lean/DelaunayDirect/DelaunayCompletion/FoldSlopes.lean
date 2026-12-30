module

public import DelaunayDirect.DelaunayCompletion.FoldSimilarity
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Real
open scoped EuclideanGeometry

theorem det₂_smul_eq_sub (u v w : Pt) :
    det₂ u v • w = det₂ u w • v - det₂ v w • u := by
  ext i
  fin_cases i <;> simp [det₂, x, y] <;> ring

variable {A B C D P w : Pt} {L K : Pt →ᵃ[ℝ] ℝ}

namespace InterpolatesSqNorm

theorem eqOn_line (hL : InterpolatesSqNorm L A B C) (hK : InterpolatesSqNorm K B A D) :
    Set.EqOn L K (line[ℝ, A, B] : Set Pt) := by
  apply AffineMap.eqOn_affineSpan
  rintro _ (rfl | h)
  · exact hL.first.trans hK.second.symm
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact hL.second.trans hK.first.symm

private theorem linear_diff (hL : InterpolatesSqNorm L A B C)
    (hK : InterpolatesSqNorm K B A D) (P : Pt) :
    (K.linear - L.linear) (P - A) = K P - L P := by
  change K.linear (P -ᵥ A) - L.linear (P -ᵥ A) = _
  rw [K.linear_apply_vsub, L.linear_apply_vsub, vsub_eq_sub, vsub_eq_sub, hK.second, hL.first,
    sub_sub_sub_cancel_right]

theorem slope_jump (hL : InterpolatesSqNorm L A B C) (hK : InterpolatesSqNorm K B A D)
    (w : Pt) :
    (K.linear w - L.linear w) * orient A B D = (‖D‖ ^ 2 - L D) * det₂ (B - A) w := by
  have h := congrArg (K.linear - L.linear) (det₂_smul_eq_sub (B - A) (D - A) w)
  rw [map_sub, map_smul, map_smul, map_smul, hL.linear_diff hK D, hL.linear_diff hK B,
    hK.first, hL.second, sub_self, smul_zero, sub_zero, hK.third, smul_eq_mul, smul_eq_mul,
    mul_comm, mul_comm (det₂ (B - A) w)] at h
  exact h

theorem value_jump (hL : InterpolatesSqNorm L A B C) (hK : InterpolatesSqNorm K B A D)
    (P : Pt) :
    (K P - L P) * orient A B D = (‖D‖ ^ 2 - L D) * orient A B P := by
  rw [← hL.linear_diff hK P]
  exact hL.slope_jump hK (P - A)

theorem eq_of_orient_eq_zero (hL : InterpolatesSqNorm L A B C)
    (hK : InterpolatesSqNorm K B A D) (hD : orient A B D ≠ 0) (hP : orient A B P = 0) :
    L P = K P := by
  have h := hL.value_jump hK P
  rw [hP, mul_zero, mul_eq_zero_iff_right hD, sub_eq_zero] at h
  exact h.symm

theorem slope_eq_iff (hL : InterpolatesSqNorm L A B C) (hK : InterpolatesSqNorm K B A D)
    (hC : 0 < orient A B C) (hD : orient A B D < 0) (w : Pt) :
    L.linear w = K.linear w ↔ ∠ A C B + ∠ A D B = π ∨ det₂ (B - A) w = 0 := by
  rw [eq_comm, ← sub_eq_zero, ← mul_eq_zero_iff_right hD.ne, hL.slope_jump hK,
    mul_eq_zero, sub_eq_zero, eq_comm, (hL.fold_criterion hC hD).2]

theorem slope_to_right_iff (hL : InterpolatesSqNorm L A B C)
    (hK : InterpolatesSqNorm K B A D) (hC : 0 < orient A B C) (hD : orient A B D < 0)
    (hw : det₂ (B - A) w < 0) :
    (L.linear w ≤ K.linear w ↔ ∠ A C B + ∠ A D B ≤ π) ∧
    (L.linear w = K.linear w ↔ ∠ A C B + ∠ A D B = π) := by
  constructor
  · rw [← sub_nonneg, ← mul_le_mul_right_of_neg hD, zero_mul, hL.slope_jump hK,
      ← zero_mul (det₂ (B - A) w), mul_le_mul_right_of_neg hw, sub_nonneg,
      (hL.fold_criterion hC hD).1]
  · rw [hL.slope_eq_iff hK hC hD, or_iff_left hw.ne]

theorem slope_to_left_iff (hL : InterpolatesSqNorm L A B C)
    (hK : InterpolatesSqNorm K B A D) (hC : 0 < orient A B C) (hD : orient A B D < 0)
    (hw : 0 < det₂ (B - A) w) :
    (K.linear w ≤ L.linear w ↔ ∠ A C B + ∠ A D B ≤ π) ∧
    (K.linear w = L.linear w ↔ ∠ A C B + ∠ A D B = π) := by
  constructor
  · rw [← sub_nonpos, ← mul_le_mul_right_of_neg hD, zero_mul, hL.slope_jump hK,
      mul_nonneg_iff_of_pos_right hw, sub_nonneg, (hL.fold_criterion hC hD).1]
  · rw [eq_comm, hL.slope_eq_iff hK hC hD, or_iff_left hw.ne']

end InterpolatesSqNorm

theorem det₂_smul_right (r : ℝ) (u v : Pt) : det₂ u (r • v) = r * det₂ u v := by
  simp only [det₂, x, y, PiLp.smul_apply, smul_eq_mul]
  ring

theorem orient_along_sub (A B P w : Pt) (t s : ℝ) :
    orient A B (t • w + P) - orient A B (s • w + P) = (t - s) * det₂ (B - A) w := by
  rw [orient_eq_det₂, orient_eq_det₂, ← det₂_sub_right, sub_sub_sub_cancel_right,
    add_sub_add_right_eq_sub, ← sub_smul, det₂_smul_right]

theorem slope_eq_linear_of_endpoints {f : ℝ → ℝ} {s t : ℝ} (hst : s < t)
    (hs : f s = L (s • w + P)) (ht : f t = L (t • w + P)) :
    slope f s t = L.linear w := by
  have h := L.linear_apply_vsub (t • w + P) (s • w + P)
  rw [vsub_eq_sub, vsub_eq_sub, add_sub_add_right_eq_sub, ← sub_smul, map_smul,
    smul_eq_mul] at h
  rw [slope_def_field, ht, hs, ← h, mul_div_cancel_left₀ _ (sub_pos.mpr hst).ne']

def foldHeight (A B : Pt) (L K : Pt →ᵃ[ℝ] ℝ) (Q : Pt) : ℝ :=
  if 0 ≤ orient A B Q then L Q else K Q

theorem InterpolatesSqNorm.transverse_slope_iff (hL : InterpolatesSqNorm L A B C)
    (hK : InterpolatesSqNorm K B A D) (hC : 0 < orient A B C) (hD : orient A B D < 0)
    {s r t : ℝ} (hs : s < r) (ht : r < t) (hr : orient A B (r • w + P) = 0)
    (hw : det₂ (B - A) w ≠ 0) :
    let f := fun u : ℝ => foldHeight A B L K (u • w + P)
    (slope f s r ≤ slope f r t ↔ ∠ A C B + ∠ A D B ≤ π) ∧
    (slope f s r = slope f r t ↔ ∠ A C B + ∠ A D B = π) := by
  intro f
  have hside (u : ℝ) : orient A B (u • w + P) = (u - r) * det₂ (B - A) w := by
    rw [← orient_along_sub, hr, sub_zero]
  have hleft {u : ℝ} (hu : 0 < (u - r) * det₂ (B - A) w) : f u = L (u • w + P) :=
    ite_eq_left (by rw [hside]; exact hu.le)
  have hright {u : ℝ} (hu : (u - r) * det₂ (B - A) w < 0) : f u = K (u • w + P) :=
    ite_eq_right (by rw [hside]; exact hu.not_ge)
  have hLr : f r = L (r • w + P) := ite_eq_left hr.ge
  have hKr := hLr.trans (hL.eq_of_orient_eq_zero hK hD.ne hr)
  rcases lt_or_gt_of_ne hw with hn | hp
  · rw [slope_eq_linear_of_endpoints hs (hleft (mul_pos_of_neg_of_neg (sub_neg.mpr hs) hn)) hLr,
      slope_eq_linear_of_endpoints ht hKr (hright (mul_neg_of_pos_of_neg (sub_pos.mpr ht) hn))]
    exact hL.slope_to_right_iff hK hC hD hn
  · rw [slope_eq_linear_of_endpoints hs (hright (mul_neg_of_neg_of_pos (sub_neg.mpr hs) hp)) hKr,
      slope_eq_linear_of_endpoints ht hLr (hleft (mul_pos (sub_pos.mpr ht) hp))]
    exact hL.slope_to_left_iff hK hC hD hp

end DelaunayDirect.DelaunayCompletion
