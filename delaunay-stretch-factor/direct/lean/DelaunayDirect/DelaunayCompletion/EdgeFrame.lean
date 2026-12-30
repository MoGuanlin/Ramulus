module

public import DelaunayDirect.DelaunayCompletion.NormalizedFold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open scoped InnerProductSpace EuclideanGeometry

theorem orient_reverse (A B P : Pt) : orient B A P = -orient A B P := by
  rw [orient_swap B A P, ← orient_cyclic A B P]

theorem ne_of_orient_ne_zero {A B C : Pt} (h : orient A B C ≠ 0) : A ≠ B := by
  rintro rfl
  simp [orient] at h

namespace EdgeFrame

open NormalizedFold

def axes (d : Pt) : Pt →ₗ[ℝ] Pt :=
  (EuclideanSpace.projₗ 0).smulRight d + (EuclideanSpace.projₗ 1).smulRight (J d)

theorem axes_apply (d P : Pt) : axes d P = x P • d + y P • J d := rfl

theorem inner_axes (d P Q : Pt) : ⟪axes d P, axes d Q⟫_ℝ = ‖d‖ ^ 2 * ⟪P, Q⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_coordinates d d]
  simp [inner_coordinates, axes_apply, J, x, y]
  ring

theorem norm_axes (d P : Pt) : ‖axes d P‖ = ‖d‖ * ‖P‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, ← real_inner_self_eq_norm_sq, inner_axes, real_inner_self_eq_norm_sq]

theorem resolve (d w : Pt) :
    ⟪d, w⟫_ℝ • d + det₂ d w • J d = (‖d‖ ^ 2) • w := by
  rw [← real_inner_self_eq_norm_sq, inner_coordinates d d]
  ext i
  fin_cases i <;> simp [inner_coordinates, det₂, J, x, y] <;> ring

def fromUnit (A B : Pt) : Pt →ᵃ[ℝ] Pt :=
  AffineMap.const ℝ Pt A + (axes (B - A)).toAffineMap

theorem fromUnit_apply (A B P : Pt) : fromUnit A B P = A + axes (B - A) P := rfl

theorem fromUnit_pair (A B : Pt) (s t : ℝ) :
    fromUnit A B !₂[s, t] = A + s • (B - A) + t • J (B - A) := by
  rw [add_assoc]
  rfl

@[simp] theorem fromUnit_zero (A B : Pt) : fromUnit A B 0 = A := by
  rw [fromUnit_apply, map_zero, add_zero]

@[simp] theorem fromUnit_E (A B : Pt) : fromUnit A B E = B := by
  rw [E, fromUnit_pair, one_smul, zero_smul, add_zero, add_sub_cancel]

theorem fromUnit_sub (A B P Q : Pt) :
    fromUnit A B P - fromUnit A B Q = axes (B - A) (P - Q) := by
  rw [fromUnit_apply, fromUnit_apply, add_sub_add_left_eq_sub, map_sub]

variable {A B C D : Pt}

theorem scale_pos (hAB : A ≠ B) : 0 < ‖B - A‖ ^ 2 :=
  sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm))

theorem coordinates (hAB : A ≠ B) (P : Pt) :
    fromUnit A B !₂[⟪B - A, P - A⟫_ℝ / ‖B - A‖ ^ 2, orient A B P / ‖B - A‖ ^ 2] = P := by
  rw [fromUnit_pair, add_assoc, orient_eq_det₂, div_eq_inv_mul, div_eq_inv_mul,
    mul_smul, mul_smul, ← smul_add, resolve, inv_smul_smul₀ (scale_pos hAB).ne', add_sub_cancel]

theorem opposite_vertices (hC : 0 < orient A B C) (hD : orient A B D < 0) :
    ∃ u v r s : ℝ, 0 < v ∧ 0 < s ∧ fromUnit A B !₂[u, v] = C ∧ fromUnit A B !₂[r, -s] = D := by
  have hAB := ne_of_orient_ne_zero hC.ne'
  have hq := scale_pos hAB
  refine ⟨⟪B - A, C - A⟫_ℝ / ‖B - A‖ ^ 2, orient A B C / ‖B - A‖ ^ 2,
    ⟪B - A, D - A⟫_ℝ / ‖B - A‖ ^ 2, -(orient A B D / ‖B - A‖ ^ 2),
    div_pos hC hq, neg_pos.mpr (div_neg_of_neg_of_pos hD hq), coordinates hAB C, ?_⟩
  rw [neg_neg]
  exact coordinates hAB D

theorem angle_fromUnit (hAB : A ≠ B) (P Q R : Pt) :
    ∠ (fromUnit A B P) (fromUnit A B Q) (fromUnit A B R) = ∠ P Q R := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub, fromUnit_sub, InnerProductGeometry.angle,
    inner_axes, norm_axes]
  rw [mul_mul_mul_comm ‖B - A‖, ← sq, mul_div_mul_left _ _ (scale_pos hAB).ne']

theorem angle_opposite (hAB : A ≠ B) (s t : ℝ) :
    ∠ A (fromUnit A B !₂[s, t]) B = opposite s t := by
  simpa only [fromUnit_zero, fromUnit_E, opposite] using angle_fromUnit hAB 0 !₂[s, t] E

end EdgeFrame
end DelaunayDirect.DelaunayCompletion
