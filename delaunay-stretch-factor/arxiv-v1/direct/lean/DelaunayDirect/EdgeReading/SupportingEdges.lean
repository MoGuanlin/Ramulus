module

public import DelaunayDirect.EdgeReading.Hinge
import Mathlib.LinearAlgebra.AffineSpace.Ordered

@[expose] public section

noncomputable section

namespace DelaunayDirect

open AffineMap Set
open scoped EuclideanSpace

namespace EdgeReading

variable {A B P Q X : Point}

def sideMap (A B : Point) : Point →ᵃ[ℝ] ℝ :=
  (planeOrientation.areaForm (B - A)).toAffineMap.comp
    (AffineEquiv.vaddConst ℝ A).symm.toAffineMap

@[simp] theorem sideMap_apply (A B P : Point) : sideMap A B P = side A B P := rfl

theorem side_swap (A B P : Point) : side B A P = -side A B P := by
  rw [side_eq_areaForm, side_eq_areaForm, planeOrientation.areaForm_swap (B - P)]

@[simp] theorem side_self_left (A B : Point) : side A B A = 0 := by simp [side]

@[simp] theorem side_self_right (A B : Point) : side A B B = 0 := by
  rw [side, Orientation.areaForm_apply_self]

theorem side_lineMap (A B P Q : Point) (t : ℝ) :
    side A B (lineMap P Q t) = lineMap (side A B P) (side A B Q) t :=
  (sideMap A B).apply_lineMap P Q t

theorem side_eq_zero_of_wbtw (h : Wbtw ℝ A X B) : side A B X = 0 := by
  obtain ⟨t, -, rfl⟩ := h
  simp [side_lineMap]

end EdgeReading

open EdgeReading

variable {S : Finset Point} {x y u v : S} {z : Point}

namespace Consecutive

theorem symm (h : Consecutive x y) : Consecutive y x :=
  ⟨h.1.symm, fun w hw => h.2 w hw.symm⟩

end Consecutive

end DelaunayDirect
