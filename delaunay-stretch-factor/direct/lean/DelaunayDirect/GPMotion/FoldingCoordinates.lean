module

public import DelaunayDirect.GPMotion.ComplexAngleRate
import Mathlib.Geometry.Euclidean.Similarity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry
open Real (cot sin)
open scoped Real

variable {a b c d : Pt} {L : LiftPlane}

theorem terminalSimilarity_angle (hac : a ≠ c) (p q r : Pt) :
    ∠ (terminalSimilarity hac p) (terminalSimilarity hac q) (terminalSimilarity hac r) =
      ∠ p q r := by
  have he : ![terminalSimilarity hac p, terminalSimilarity hac q, terminalSimilarity hac r] =
      terminalSimilarity hac ∘ ![p, q, r] := by
    funext i
    fin_cases i <;> rfl
  apply Similar.angle_eq
  rw [he, similar_iff_exists_pos_dist_eq]
  refine ⟨(dist a c)⁻¹, inv_pos.mpr (dist_pos.mpr hac), fun i j => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, terminalSimilarity_dist, div_eq_inv_mul]

theorem y_terminalSimilarity (hac : a ≠ c) (p : Pt) :
    y (terminalSimilarity hac p) = orientDet a c p / dist a c ^ 2 := by
  rw [← complexCoord_im, terminalSimilarity_apply, LinearIsometryEquiv.apply_symm_apply,
    im_div_eq_rayRate, rayRate, dist_comm a c, dist_sq_coordinates]
  rfl

theorem height_terminalSimilarity (hac : a ≠ c) (p : Pt) :
    height (terminalSimilarity hac p) =
      (height p - (LiftPlane.radial a 0).eval p) / dist a c ^ 2 := by
  rw [LiftPlane.radial_slack, zero_pow (by decide : 2 ≠ 0), sub_zero, height,
    ← dist_zero_right, ← terminalSimilarity_left hac, terminalSimilarity_dist, div_pow]

namespace LiftPlane

def normalized (L : LiftPlane) (hac : a ≠ c) : LiftPlane :=
  ⟨terminalSimilarity hac L.c,
    (‖L.c‖ ^ 2 + L.a) / dist a c ^ 2 - ‖terminalSimilarity hac L.c‖ ^ 2⟩

theorem slack_normalized (L : LiftPlane) (hac : a ≠ c) (p : Pt) :
    height (terminalSimilarity hac p) - (L.normalized hac).eval (terminalSimilarity hac p) =
      (height p - L.eval p) / dist a c ^ 2 := by
  rw [slack, slack]
  simp only [normalized, terminalSimilarity_dist, div_pow, add_sub_cancel, sub_div]

theorem normalized_eqOn (hac : a ≠ c) {A : Set Pt} (h : Set.EqOn L.eval height A) :
    Set.EqOn (L.normalized hac).eval height (terminalSimilarity hac '' A) := by
  rintro _ ⟨p, hp, rfl⟩
  rw [eq_comm, ← sub_eq_zero, slack_normalized, h hp, sub_self, zero_div]

end LiftPlane

theorem height_coordinates (p : Pt) : height p = x p ^ 2 + y p ^ 2 := by
  simpa [height, x, y] using dist_sq_coordinates p 0

theorem LiftPlane.eval_coordinates (L : LiftPlane) (p : Pt) :
    L.eval p = 2 * (x L.c * x p + y L.c * y p) + L.a := by
  simp [eval, PiLp.inner_apply, Fin.sum_univ_two, x, y, mul_comm]

theorem sin_angle_unitChord_mul (p : Pt) :
    sin (∠ (0 : Pt) p !₂[1, 0]) * (‖(0 : Pt) - p‖ * ‖(!₂[1, 0] : Pt) - p‖) = |y p| := by
  rw [angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.sin_angle_mul_norm_mul_norm,
    ← Real.sqrt_sq_eq_abs]
  congr 1
  simp only [PiLp.inner_apply, Fin.sum_univ_two]
  simp [y]
  ring

theorem cot_angle_unitChord {p : Pt} (hp : y p ≠ 0) :
    cot (∠ (0 : Pt) p !₂[1, 0]) = (x p ^ 2 - x p + y p ^ 2) / |y p| := by
  have hn := right_ne_zero_of_mul ((sin_angle_unitChord_mul p).trans_ne (abs_ne_zero.mpr hp))
  rw [Real.cot_eq_cos_div_sin, ← mul_div_mul_right _ _ hn, sin_angle_unitChord_mul,
    angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  congr 1
  simp [PiLp.inner_apply, Fin.sum_univ_two, x, y]
  ring

theorem LiftPlane.eval_unitChord (hb : 0 < y b)
    (hL : Set.EqOn L.eval height {b, 0, !₂[1, 0]}) (z : Pt) :
    L.eval z = x z + y z * cot (∠ (0 : Pt) b !₂[1, 0]) := by
  have h₀ : L.a = 0 := by
    simpa [eval, height] using hL (show (0 : Pt) ∈ _ by simp)
  have hx : 2 * x L.c = 1 := by
    simpa [eval_coordinates, height_coordinates, x, y, h₀] using
      hL (show (!₂[1, 0] : Pt) ∈ _ by simp)
  have he (p : Pt) : L.eval p = x p + y p * (2 * y L.c) := by
    rw [eval_coordinates, h₀]
    linear_combination x p * hx
  have hy : cot (∠ (0 : Pt) b !₂[1, 0]) = 2 * y L.c := by
    rw [cot_angle_unitChord hb.ne', abs_of_pos hb, div_eq_iff hb.ne']
    have h := hL (Set.mem_insert b _)
    rw [he, height_coordinates] at h
    linear_combination -h
  rw [he, hy]

theorem LiftPlane.slack_unitChord (hb : 0 < y b) (hd : y d < 0)
    (hL : Set.EqOn L.eval height {b, 0, !₂[1, 0]}) :
    height d - L.eval d =
      -y d * (cot (∠ (0 : Pt) b !₂[1, 0]) + cot (∠ (0 : Pt) d !₂[1, 0])) := by
  have h := (eq_div_iff (abs_ne_zero.mpr hd.ne)).mp (cot_angle_unitChord hd.ne)
  rw [abs_of_neg hd] at h
  rw [height_coordinates, eval_unitChord hb hL]
  linear_combination -h

theorem cot_add_cot_eq_sin_add {α β : ℝ} (ha : sin α ≠ 0) (hb : sin β ≠ 0) :
    cot α + cot β = sin (α + β) / (sin α * sin β) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_add_div _ _ ha hb,
    Real.sin_add, add_comm]

end DelaunayDirect.GPMotion
