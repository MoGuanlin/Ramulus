module

public import DelaunayDirect.DelaunayCompletion.EdgeFrame
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Real
open scoped InnerProductSpace EuclideanGeometry

def translationTerm (A : Pt) : Pt →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Pt (‖A‖ ^ 2) + (2 : ℝ) • (innerₗ Pt A).toAffineMap

theorem translationTerm_apply (A P : Pt) :
    translationTerm A P = ‖A‖ ^ 2 + 2 * ⟪A, P⟫_ℝ := rfl

theorem norm_add_sq_affine (A P : Pt) : ‖A + P‖ ^ 2 = ‖P‖ ^ 2 + translationTerm A P := by
  rw [norm_add_sq_real, add_comm _ (‖P‖ ^ 2), translationTerm_apply]

namespace EdgeFrame

open NormalizedFold

theorem norm_sq_fromUnit (A B P : Pt) :
    ‖fromUnit A B P‖ ^ 2 =
      ‖B - A‖ ^ 2 * ‖P‖ ^ 2 + translationTerm A (axes (B - A) P) := by
  rw [fromUnit_apply, norm_add_sq_affine, norm_axes, mul_pow]

def pullback (A B : Pt) (L : Pt →ᵃ[ℝ] ℝ) : Pt →ᵃ[ℝ] ℝ :=
  (‖B - A‖ ^ 2)⁻¹ •
    (L.comp (fromUnit A B) - (translationTerm A).comp (axes (B - A)).toAffineMap)

theorem pullback_apply (A B : Pt) (L : Pt →ᵃ[ℝ] ℝ) (P : Pt) :
    pullback A B L P =
      (L (fromUnit A B P) - translationTerm A (axes (B - A) P)) / ‖B - A‖ ^ 2 := by
  rw [div_eq_inv_mul]
  rfl

variable {A B : Pt}

theorem excess_eq (hAB : A ≠ B) (L : Pt →ᵃ[ℝ] ℝ) (P : Pt) :
    ‖fromUnit A B P‖ ^ 2 - L (fromUnit A B P) =
      ‖B - A‖ ^ 2 * (‖P‖ ^ 2 - pullback A B L P) := by
  rw [norm_sq_fromUnit, pullback_apply, mul_sub, mul_div_cancel₀ _ (scale_pos hAB).ne']
  ring

theorem pullback_le_iff (hAB : A ≠ B) (L : Pt →ᵃ[ℝ] ℝ) (P : Pt) :
    pullback A B L P ≤ ‖P‖ ^ 2 ↔ L (fromUnit A B P) ≤ ‖fromUnit A B P‖ ^ 2 := by
  symm
  rw [← sub_nonneg, excess_eq hAB, mul_nonneg_iff_of_pos_left (scale_pos hAB), sub_nonneg]

theorem pullback_eq_iff (hAB : A ≠ B) (L : Pt →ᵃ[ℝ] ℝ) (P : Pt) :
    pullback A B L P = ‖P‖ ^ 2 ↔ L (fromUnit A B P) = ‖fromUnit A B P‖ ^ 2 := by
  symm
  rw [eq_comm, ← sub_eq_zero, excess_eq hAB, mul_eq_zero_iff_left (scale_pos hAB).ne',
    sub_eq_zero, eq_comm]

theorem pullback_interpolates (hAB : A ≠ B) {L : Pt →ᵃ[ℝ] ℝ} {P : Pt}
    (hL : InterpolatesSqNorm L A B (fromUnit A B P)) :
    InterpolatesSqNorm (pullback A B L) 0 E P := by
  constructor
  · rw [pullback_eq_iff hAB, fromUnit_zero, hL.first]
  · rw [pullback_eq_iff hAB, fromUnit_E, hL.second]
  · exact (pullback_eq_iff hAB L P).mpr hL.third

end EdgeFrame

namespace InterpolatesSqNorm

open EdgeFrame

variable {A B C D : Pt} {L K : Pt →ᵃ[ℝ] ℝ}

theorem fold_criterion (hL : InterpolatesSqNorm L A B C)
    (hC : 0 < orient A B C) (hD : orient A B D < 0) :
    (L D ≤ ‖D‖ ^ 2 ↔ ∠ A C B + ∠ A D B ≤ π) ∧
    (L D = ‖D‖ ^ 2 ↔ ∠ A C B + ∠ A D B = π) := by
  have hAB := ne_of_orient_ne_zero hC.ne'
  obtain ⟨u, v, r, s, hv, hs, rfl, rfl⟩ := opposite_vertices hC hD
  rw [← pullback_le_iff hAB, ← pullback_eq_iff hAB, angle_opposite hAB, angle_opposite hAB]
  exact NormalizedFold.fold_criterion (pullback_interpolates hAB hL) hv hs

theorem strict_fold_iff (hL : InterpolatesSqNorm L A B C)
    (hC : 0 < orient A B C) (hD : orient A B D < 0) :
    L D < ‖D‖ ^ 2 ↔ ∠ A C B + ∠ A D B < π := by
  obtain ⟨hle, heq⟩ := hL.fold_criterion hC hD
  rw [lt_iff_le_and_ne, hle, Ne, heq, ← lt_iff_le_and_ne]

theorem fold_symmetric (hL : InterpolatesSqNorm L A B C) (hK : InterpolatesSqNorm K B A D)
    (hC : 0 < orient A B C) (hD : orient A B D < 0) :
    (L D ≤ ‖D‖ ^ 2 ↔ K C ≤ ‖C‖ ^ 2) ∧ (L D = ‖D‖ ^ 2 ↔ K C = ‖C‖ ^ 2) := by
  have hD' : 0 < orient B A D := by rwa [orient_reverse, neg_pos]
  have hC' : orient B A C < 0 := by rwa [orient_reverse, neg_lt_zero]
  obtain ⟨hle, heq⟩ := hL.fold_criterion hC hD
  obtain ⟨hle', heq'⟩ := hK.fold_criterion hD' hC'
  rw [hle, heq, hle', heq', EuclideanGeometry.angle_comm B D A,
    EuclideanGeometry.angle_comm B C A, add_comm (∠ A D B)]
  exact ⟨Iff.rfl, Iff.rfl⟩

end InterpolatesSqNorm
end DelaunayDirect.DelaunayCompletion
