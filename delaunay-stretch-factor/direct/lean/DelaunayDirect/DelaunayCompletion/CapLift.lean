module

public import DelaunayDirect.DelaunayCompletion.CapGeometry
public import DelaunayDirect.DelaunayCompletion.FoldSimilarity
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.StraightCap

open Real

variable (C : StraightCap)

def rowSites (k : ℕ) : Set Pt := {C.A k, C.B k}

@[simp] theorem rowSites_zero : C.rowSites 0 = {C.Z} := by simp [rowSites]

@[simp] theorem A_mem_row (k : ℕ) : C.A k ∈ C.rowSites k := Set.mem_insert _ _

@[simp] theorem B_mem_row (k : ℕ) : C.B k ∈ C.rowSites k := Set.mem_insert_of_mem _ rfl

def level : Pt →ᵃ[ℝ] ℝ :=
  (C.h * sin C.φ)⁻¹ •
    (x (unitDir C.α) • EuclideanSpace.projₗ 1 - y (unitDir C.α) • EuclideanSpace.projₗ 0 :
      Pt →ₗ[ℝ] ℝ).toAffineMap.comp (AffineMap.id ℝ Pt - AffineMap.const ℝ Pt C.Z)

theorem level_apply (P : Pt) : C.level P = C.height P / (C.h * sin C.φ) := by
  rw [div_eq_inv_mul]
  rfl

variable {k j : ℕ} {P : Pt}

theorem height_of_mem_row (hp : P ∈ C.rowSites k) : C.height P = C.height (C.A k) := by
  rcases hp with rfl | hp
  · rfl
  · rw [Set.mem_singleton_iff.mp hp, C.height_B, C.height_A]

theorem level_of_mem_row (hp : P ∈ C.rowSites k) : C.level P = k := by
  rw [C.level_apply, C.height_of_mem_row hp, C.height_A, mul_assoc,
    mul_div_cancel_right₀ _ (mul_pos C.step_pos C.sin_pos).ne']

theorem norm_sq_of_mem_row (hp : P ∈ C.rowSites k) :
    ‖P - C.Z‖ ^ 2 = (k : ℝ) ^ 2 * C.h ^ 2 := by
  have hn : 0 ≤ (k : ℝ) * C.h := mul_nonneg (Nat.cast_nonneg k) C.step_pos.le
  rcases hp with rfl | hp
  · rw [norm_sub_rev, C.Z_sub_A, norm_smul, norm_unitDir, mul_one, norm_of_nonneg hn, mul_pow]
  · rw [Set.mem_singleton_iff.mp hp, C.B_sub_Z, norm_smul, norm_unitDir, mul_one,
      norm_of_nonneg hn, mul_pow]

def levelPiece (k : ℕ) : ℝ →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ ℝ ((k : ℝ) ^ 2 * C.h ^ 2) +
    ((2 * (k : ℝ) + 1) * C.h ^ 2) • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (k : ℝ))

theorem levelPiece_apply (k : ℕ) (t : ℝ) :
    C.levelPiece k t = (k : ℝ) ^ 2 * C.h ^ 2 + (2 * k + 1) * C.h ^ 2 * (t - k) := rfl

theorem levelPiece_left (k : ℕ) : C.levelPiece k k = (k : ℝ) ^ 2 * C.h ^ 2 := by
  rw [C.levelPiece_apply, sub_self, mul_zero, add_zero]

theorem levelPiece_right (k : ℕ) :
    C.levelPiece k (k + 1 : ℕ) = ((k + 1 : ℕ) : ℝ) ^ 2 * C.h ^ 2 := by
  rw [C.levelPiece_apply, Nat.cast_add, Nat.cast_one]
  ring

theorem levelPiece_slope (k : ℕ) {s t : ℝ} (hst : s ≠ t) :
    slope (C.levelPiece k) s t = (2 * k + 1) * C.h ^ 2 := by
  rw [slope_def_field, div_eq_iff (sub_ne_zero.mpr hst.symm), C.levelPiece_apply,
    C.levelPiece_apply]
  ring

theorem levelPiece_slope_step (k : ℕ) {s t : ℝ} (hst : s ≠ t) :
    slope (C.levelPiece (k + 1)) s t - slope (C.levelPiece k) s t = 2 * C.h ^ 2 := by
  rw [C.levelPiece_slope _ hst, C.levelPiece_slope _ hst, Nat.cast_add, Nat.cast_one]
  ring

def stripPlane (k : ℕ) : Pt →ᵃ[ℝ] ℝ :=
  (C.levelPiece k).comp C.level +
    (translationTerm C.Z).comp (AffineMap.id ℝ Pt - AffineMap.const ℝ Pt C.Z)

theorem stripPlane_apply (k : ℕ) (P : Pt) :
    C.stripPlane k P = C.levelPiece k (C.level P) + translationTerm C.Z (P - C.Z) := rfl

theorem stripPlane_on_row (hp : P ∈ C.rowSites j) (hj : j = k ∨ j = k + 1) :
    C.stripPlane k P = ‖P‖ ^ 2 := by
  have hn := norm_add_sq_affine C.Z (P - C.Z)
  rw [add_sub_cancel, C.norm_sq_of_mem_row hp] at hn
  rw [C.stripPlane_apply, C.level_of_mem_row hp, hn]
  rcases hj with rfl | rfl
  · rw [C.levelPiece_left]
  · rw [C.levelPiece_right]

theorem stripPlane_jump (k : ℕ) (P : Pt) :
    C.stripPlane (k + 1) P - C.stripPlane k P = 2 * C.h ^ 2 * (C.level P - (k + 1 : ℕ)) := by
  rw [C.stripPlane_apply, C.stripPlane_apply, add_sub_add_right_eq_sub]
  rcases eq_or_ne ((k + 1 : ℕ) : ℝ) (C.level P) with h | h
  · rw [← h, C.levelPiece_left, C.levelPiece_right, sub_self, sub_self, mul_zero]
  · have hs := C.levelPiece_slope_step k h
    rw [slope_def_field, slope_def_field, C.levelPiece_left, C.levelPiece_right, ← sub_div,
      sub_sub_sub_cancel_right, div_eq_iff (sub_ne_zero.mpr h.symm)] at hs
    exact hs

theorem row_excess (hp : P ∈ C.rowSites k) :
    ‖P‖ ^ 2 - C.stripPlane (k + 1) P = 2 * C.h ^ 2 := by
  rw [← C.stripPlane_on_row hp (Or.inl rfl), ← neg_sub, C.stripPlane_jump,
    C.level_of_mem_row hp, Nat.cast_add, Nat.cast_one]
  ring

end DelaunayDirect.DelaunayCompletion.StraightCap
