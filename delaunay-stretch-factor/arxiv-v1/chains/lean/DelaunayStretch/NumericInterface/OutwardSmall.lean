module

public import DelaunayStretch.NumericInterface.OutwardLocal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration

namespace Calibration

def smallAngle (y : ℝ) : ℝ := opening y - π / 2

theorem smallAngle_domain {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : |smallAngle y| ≤ π / 2 := by
  obtain ⟨h₀, h₁⟩ := opening_mem hy
  rw [smallAngle, abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith

def outwardOpenings : Set ℝ := Icc 0.077 1.4566

end Calibration

namespace ODERootData

variable (R : ODERootData)

theorem H_smallAngle (l y : ℝ) :
    R.H l y (smallAngle y) =
      1 - R.g l - R.U_star * (1 - l) + y * R.A (smallAngle y) := by
  rw [H, smallAngle, sub_sub_cancel, sin_pi_div_two, mul_one]

include R

theorem outward_max_lt_opening_one : 1.4566 < opening 1 := by
  rw [R.opening_one]
  by_contra! h
  have hs := pow_le_pow_left₀ R.D_mem.1.le (show R.D ≤ 0.7283 by linarith) 2
  have hc : 1 - R.D ^ 2 / 2 ≤ R.D := one_sub_sq_div_two_le_cos.trans_eq R.cos_D
  linarith

theorem outwardOpenings_subset : outwardOpenings ⊆ Ioo 0 (opening 1) :=
  Icc_subset_Ioo (by norm_num) R.outward_max_lt_opening_one

theorem openingY_image_outwardOpenings :
    openingY '' outwardOpenings = Icc (openingY 0.077) (openingY 1.4566) :=
  openingY_image_Icc (by norm_num) (by norm_num) R.outward_max_lt_opening_one.le

end ODERootData

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R) {l v y : ℝ}
include C

private theorem antitoneOn_g_piece {a b : ℝ} {m : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt R.g (m x) (Icc a b) x)
    (hm : ∀ x ∈ Icc a b, R.IncidentSlope x (m x)) :
    AntitoneOn (fun x => R.g x - R.U_star * x) (Icc a b) := by
  have hd' (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun t => R.g t - R.U_star * t) (m x - R.U_star) (Icc a b) x := by
    simpa only [mul_one] using
      (hd x hx).fun_sub ((hasDerivAt_id' x).const_mul R.U_star).hasDerivWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f' := fun x => m x - R.U_star)
    (fun x hx => (hd' x hx).continuousWithinAt)
    (fun x hx => (hd' x (interior_subset hx)).mono interior_subset) ?_
  intro x hx
  have h := (C.differential (hm x (interior_subset hx)) (left_mem_Icc.mpr zero_le_one)).2.1
  exact sub_nonpos.mpr ((le_abs_self _).trans h)

theorem antitoneOn_g_sub_linear :
    AntitoneOn (fun x => R.g x - R.U_star * x) (Icc (-1 : ℝ) 1) := by
  have h₀ := C.antitoneOn_g_piece (m := fun _ => 1.18)
    (fun _ => R.hasDerivWithinAt_g_line) (fun _ hx => Or.inl ⟨hx, rfl⟩)
  have h₁ := C.antitoneOn_g_piece (m := Qd)
    (fun _ => R.hasDerivWithinAt_g_poly) (fun _ hx => Or.inr (Or.inl ⟨hx, rfl⟩))
  have h₂ := C.antitoneOn_g_piece (m := fun x => -R.U_star * sin (R.phaseOf x))
    (fun _ => C.hasDerivWithinAt_g_analytic) (fun _ hx => Or.inr (Or.inr ⟨hx, rfl⟩))
  have h₀₁ : AntitoneOn (fun x => R.g x - R.U_star * x) (Icc (-1) R.b_star) :=
    (h₀.union_right h₁ (isGreatest_Icc (by norm_num)) (isLeast_Icc C.join_lt_b_star.le)).mono
      Icc_subset_Icc_union_Icc
  exact (h₀₁.union_right h₂ (isGreatest_Icc (by linarith [C.join_lt_b_star]))
    (isLeast_Icc C.b_star_lt_one.le)).mono Icc_subset_Icc_union_Icc

theorem g_sub_le (hl : l ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) (hlv : l ≤ v) :
    R.g v - R.g l ≤ R.U_star * (v - l) := by
  linarith only [C.antitoneOn_g_sub_linear hl hv hlv]

theorem g_one_sub_le (hl : l ∈ Icc (-1 : ℝ) 1) :
    R.g 1 - R.g l ≤ R.U_star * (1 - l) :=
  C.g_sub_le hl (right_mem_Icc.mpr (hl.1.trans hl.2)) hl.2

theorem H_smallAngle_le (hl : l ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    R.H l y (smallAngle y) ≤ 1 - R.g 1 + 6 * y := by
  rw [R.H_smallAngle]
  have hA := mul_le_mul_of_nonneg_left (C.A_lt_six (smallAngle_domain hy)).le hy.1
  linarith only [C.g_one_sub_le hl, hA]

theorem H_smallAngle_lt (hl : l ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) (1 / 2000)) :
    R.H l y (smallAngle y) < -1 / 500 := by
  refine (C.H_smallAngle_le hl ⟨hy.1, hy.2.trans (by norm_num)⟩).trans_lt ?_
  linarith only [C.g_one_gt, hy.2]

theorem outward_small (hl : l ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) (1 / 2000)) :
    ∃ z, |z| ≤ π / 2 ∧ R.H l y z < 0 :=
  ⟨smallAngle y, smallAngle_domain ⟨hy.1, hy.2.trans (by norm_num)⟩,
    (C.H_smallAngle_lt hl hy).trans (by norm_num)⟩

theorem outward_opening_cover : Icc (1 / 2000 : ℝ) (2 / 3) ⊆ openingY '' outwardOpenings := by
  rw [R.openingY_image_outwardOpenings]
  exact Icc_subset_Icc C.outward_min_check.le C.outward_max_check.le

theorem outward_of_nonlocal (hl : l ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) (2 / 3))
    (h : ∀ w ∈ outwardOpenings, (l, openingY w) ∉ R.localRectangle →
      ∃ z, |z| ≤ π / 2 ∧ R.H l (openingY w) z < 0) :
    ∃ z, |z| ≤ π / 2 ∧ R.H l y z ≤ 0 := by
  rcases Icc_subset_Icc_union_Icc (b := 1 / 2000) hy with hs | ho
  · obtain ⟨z, hz, hlt⟩ := C.outward_small hl hs
    exact ⟨z, hz, hlt.le⟩
  obtain ⟨w, hw, rfl⟩ := C.outward_opening_cover ho
  by_cases hloc : (l, openingY w) ∈ R.localRectangle
  · exact C.outward_local_image hloc
  obtain ⟨z, hz, hlt⟩ := h w hw hloc
  exact ⟨z, hz, hlt.le⟩

end UpperNumericCertificate
end DelaunayStretch
