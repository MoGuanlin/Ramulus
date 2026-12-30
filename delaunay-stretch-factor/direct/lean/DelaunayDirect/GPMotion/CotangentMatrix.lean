module

public import DelaunayDirect.GPMotion.AngleVariation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry
open Real (sin cos cot)
open scoped Real Matrix

variable {x y z : Pt}

private theorem rotate_noncollinear (h : ¬Collinear ℝ ({x, y, z} : Set Pt)) :
    ¬Collinear ℝ ({y, z, x} : Set Pt) := by
  rwa [Set.insert_comm, Set.pair_comm x z] at h

private theorem angle_factor_pos (h : ¬Collinear ℝ ({x, y, z} : Set Pt)) :
    0 < dist x y * dist z y * sin (∠ x y z) :=
  mul_pos (mul_pos (dist_pos.mpr (ne₁₂_of_not_collinear h))
    (dist_pos.mpr (ne₂₃_of_not_collinear h).symm)) (sin_pos_of_not_collinear h)

theorem cot_coefficient_left (h : ¬Collinear ℝ ({x, y, z} : Set Pt)) :
    (dist x y - dist z y * cos (∠ x y z)) / (dist z y * sin (∠ x y z)) =
      cot (∠ z x y) := by
  have hB : ∠ y z x = π - (∠ x y z + ∠ z x y) := by
    linear_combination angle_add_angle_add_angle_eq_pi z (ne₁₂_of_not_collinear h).symm
  have hs := law_sin z x y
  rw [dist_comm y z, hB, Real.sin_pi_sub, Real.sin_add] at hs
  rw [Real.cot_eq_cos_div_sin, div_eq_div_iff
    (mul_ne_zero (dist_ne_zero.mpr (ne₂₃_of_not_collinear h).symm)
      (sin_ne_zero_of_not_collinear h))
    (sin_ne_zero_of_not_collinear (rotate_noncollinear (rotate_noncollinear h)))]
  linear_combination hs

theorem cot_coefficient_right (h : ¬Collinear ℝ ({x, y, z} : Set Pt)) :
    (dist z y - dist x y * cos (∠ x y z)) / (dist x y * sin (∠ x y z)) =
      cot (∠ y z x) := by
  have hr : ¬Collinear ℝ ({z, y, x} : Set Pt) := by
    rw [Set.insert_comm]
    exact rotate_noncollinear h
  rw [angle_comm x y z, angle_comm y z x]
  exact cot_coefficient_left hr

theorem cot_coefficient_diag (h : ¬Collinear ℝ ({x, y, z} : Set Pt)) :
    dist x z ^ 2 / (dist x y * dist z y * sin (∠ x y z)) =
      cot (∠ y z x) + cot (∠ z x y) := by
  have hs := sin_ne_zero_of_not_collinear h
  have hb := dist_ne_zero.mpr (ne₁₂_of_not_collinear h)
  have hc := dist_ne_zero.mpr (ne₂₃_of_not_collinear h).symm
  have hl := (div_eq_iff (mul_ne_zero hc hs)).mp (cot_coefficient_left h)
  have hr := (div_eq_iff (mul_ne_zero hb hs)).mp (cot_coefficient_right h)
  rw [div_eq_iff (angle_factor_pos h).ne']
  linear_combination law_cos x y z + dist x y * hl + dist z y * hr

variable {ι : Type*} [Fintype ι] {p : ι → Pt} {i j k : ι}

theorem angleRate_eq_cot (h : ¬Collinear ℝ ({p i, p j, p k} : Set Pt)) (w : ι → Pt) :
    angleRate p i j k w =
      (cot (∠ (p j) (p k) (p i)) + cot (∠ (p k) (p i) (p j))) * logLengthRate p i k w -
      cot (∠ (p k) (p i) (p j)) * logLengthRate p i j w -
      cot (∠ (p j) (p k) (p i)) * logLengthRate p k j w := by
  have hs := sin_ne_zero_of_not_collinear h
  have hb := dist_ne_zero.mpr (ne₁₂_of_not_collinear h)
  have hc := dist_ne_zero.mpr (ne₂₃_of_not_collinear h).symm
  have hd := (angle_factor_pos h).ne'
  apply mul_left_cancel₀ hd
  rw [angleRate_cosine_law h, (div_eq_iff hd).mp (cot_coefficient_diag h),
    (div_eq_iff (mul_ne_zero hc hs)).mp (cot_coefficient_left h),
    (div_eq_iff (mul_ne_zero hb hs)).mp (cot_coefficient_right h)]
  ring

def cotangentMatrix (x y z : Pt) : Matrix (Fin 3) (Fin 3) ℝ :=
  let cotA := cot (∠ x y z)
  let cotB := cot (∠ y z x)
  let cotC := cot (∠ z x y)
  !![cotB + cotC, -cotC, -cotB;
     -cotC, cotC + cotA, -cotA;
     -cotB, -cotA, cotA + cotB]

theorem angleRates_eq_mulVec (h : ¬Collinear ℝ ({p i, p j, p k} : Set Pt)) (w : ι → Pt) :
    ![angleRate p i j k w, angleRate p j k i w, angleRate p k i j w] =
      cotangentMatrix (p i) (p j) (p k) *ᵥ
        ![logLengthRate p i k w, logLengthRate p i j w, logLengthRate p k j w] := by
  have h' := rotate_noncollinear h
  rw [angleRate_eq_cot h, angleRate_eq_cot h', angleRate_eq_cot (rotate_noncollinear h'),
    logLengthRate_comm p j i, logLengthRate_comm p j k, logLengthRate_comm p k i]
  funext r
  fin_cases r <;> simp [cotangentMatrix, Matrix.mulVec] <;> ring

theorem cotangentMatrix_isSymm (x y z : Pt) : (cotangentMatrix x y z).IsSymm := by
  refine Matrix.IsSymm.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;> rfl

theorem cotangentMatrix_mulVec_const (x y z : Pt) (t : ℝ) :
    cotangentMatrix x y z *ᵥ (fun _ => t) = 0 := by
  funext r
  simp only [Matrix.mulVec, Matrix.vec3_dotProduct]
  fin_cases r <;> simp [cotangentMatrix] <;> ring

theorem cotangentMatrix_diag_pos (h : ¬Collinear ℝ ({x, y, z} : Set Pt)) :
    0 < cotangentMatrix x y z 0 0 := by
  change 0 < cot (∠ y z x) + cot (∠ z x y)
  rw [← cot_coefficient_diag h]
  exact div_pos (sq_pos_of_ne_zero (dist_ne_zero.mpr (ne₁₃_of_not_collinear h)))
    (angle_factor_pos h)

theorem cot_sum_products_eq_one {A B C : ℝ} (hsum : A + B + C = π)
    (ha : sin A ≠ 0) (hb : sin B ≠ 0) (hc : sin C ≠ 0) :
    cot A * cot B + cot B * cot C + cot C * cot A = 1 := by
  have hs := congrArg sin hsum
  rw [Real.sin_pi, Real.sin_add, Real.sin_add, Real.cos_add] at hs
  simp only [Real.cot_eq_cos_div_sin]
  field_simp
  linear_combination hs

theorem cotangentMatrix_leading_det (h : ¬Collinear ℝ ({x, y, z} : Set Pt)) :
    ((cotangentMatrix x y z).submatrix (Fin.castSucc : Fin 2 → Fin 3) Fin.castSucc).det = 1 := by
  have h' := rotate_noncollinear h
  have he := cot_sum_products_eq_one
    (angle_add_angle_add_angle_eq_pi z (ne₁₂_of_not_collinear h).symm)
    (sin_ne_zero_of_not_collinear h) (sin_ne_zero_of_not_collinear h')
    (sin_ne_zero_of_not_collinear (rotate_noncollinear h'))
  simp [Matrix.det_fin_two, cotangentMatrix]
  linear_combination he

theorem cotangentMatrix_form_sub_const (x y z : Pt) (u : Fin 3 → ℝ) (t : ℝ) :
    (u - fun _ => t) ⬝ᵥ cotangentMatrix x y z *ᵥ (u - fun _ => t) =
      u ⬝ᵥ cotangentMatrix x y z *ᵥ u := by
  rw [Matrix.mulVec_sub, cotangentMatrix_mulVec_const, sub_zero, sub_dotProduct,
    (cotangentMatrix_isSymm x y z).dotProduct_mulVec_comm (x := fun _ => t),
    cotangentMatrix_mulVec_const, dotProduct_zero, sub_zero]

theorem cotangentMatrix_form_differences (x y z : Pt) (u : Fin 3 → ℝ) :
    let M := cotangentMatrix x y z
    let r := u 0 - u 2
    let s := u 1 - u 2
    u ⬝ᵥ M *ᵥ u = M 0 0 * r ^ 2 + 2 * M 0 1 * r * s + M 1 1 * s ^ 2 := by
  dsimp only
  rw [← cotangentMatrix_form_sub_const x y z u (u 2)]
  simp only [Matrix.vec3_dotProduct, Matrix.mulVec, Pi.sub_apply, sub_self, zero_mul,
    mul_zero, add_zero, (cotangentMatrix_isSymm x y z).apply 0 1]
  ring

theorem cotangentMatrix_form_squares (h : ¬Collinear ℝ ({x, y, z} : Set Pt)) (u : Fin 3 → ℝ) :
    let M := cotangentMatrix x y z
    M 0 0 * (u ⬝ᵥ M *ᵥ u) =
      (M 0 0 * (u 0 - u 2) + M 0 1 * (u 1 - u 2)) ^ 2 + (u 1 - u 2) ^ 2 := by
  have hd := cotangentMatrix_leading_det h
  simp [Matrix.det_fin_two, (cotangentMatrix_isSymm x y z).apply 0 1] at hd
  dsimp only
  rw [cotangentMatrix_form_differences]
  linear_combination (u 1 - u 2) ^ 2 * hd

theorem cotangentMatrix_form_nonneg (h : ¬Collinear ℝ ({x, y, z} : Set Pt)) (u : Fin 3 → ℝ) :
    0 ≤ u ⬝ᵥ cotangentMatrix x y z *ᵥ u := by
  rw [← mul_nonneg_iff_of_pos_left (cotangentMatrix_diag_pos h), cotangentMatrix_form_squares h]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem cotangentMatrix_form_eq_zero_iff (h : ¬Collinear ℝ ({x, y, z} : Set Pt))
    (u : Fin 3 → ℝ) :
    u ⬝ᵥ cotangentMatrix x y z *ᵥ u = 0 ↔ u 0 = u 2 ∧ u 1 = u 2 := by
  have hd := (cotangentMatrix_diag_pos h).ne'
  rw [← mul_eq_zero_iff_left hd, cotangentMatrix_form_squares h, sq_add_sq_eq_zero,
    sub_eq_zero]
  exact and_congr_left fun he => by
    rw [he, sub_self, mul_zero, add_zero, mul_eq_zero_iff_left hd, sub_eq_zero]

def triangleAngleForm (p : ι → Pt) (i j k : ι) (w : ι → Pt) : ℝ :=
  logLengthRate p i k w * angleRate p i j k w +
  logLengthRate p i j w * angleRate p j k i w +
  logLengthRate p k j w * angleRate p k i j w

theorem triangleAngleForm_eq_dotProduct (h : ¬Collinear ℝ ({p i, p j, p k} : Set Pt))
    (w : ι → Pt) :
    let u := ![logLengthRate p i k w, logLengthRate p i j w, logLengthRate p k j w]
    triangleAngleForm p i j k w = u ⬝ᵥ cotangentMatrix (p i) (p j) (p k) *ᵥ u := by
  dsimp only
  rw [← angleRates_eq_mulVec h, Matrix.vec3_dotProduct, triangleAngleForm]
  rfl

theorem triangleAngleForm_nonneg (h : ¬Collinear ℝ ({p i, p j, p k} : Set Pt)) (w : ι → Pt) :
    0 ≤ triangleAngleForm p i j k w := by
  rw [triangleAngleForm_eq_dotProduct h]
  exact cotangentMatrix_form_nonneg h _

theorem triangleAngleForm_eq_zero_iff (h : ¬Collinear ℝ ({p i, p j, p k} : Set Pt))
    (w : ι → Pt) :
    triangleAngleForm p i j k w = 0 ↔
      logLengthRate p i k w = logLengthRate p k j w ∧
      logLengthRate p i j w = logLengthRate p k j w := by
  rw [triangleAngleForm_eq_dotProduct h, cotangentMatrix_form_eq_zero_iff h]
  rfl

end DelaunayDirect.GPMotion
