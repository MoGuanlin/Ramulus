module

public import DelaunayDirect.DelaunayCompletion.PlanarAngles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Real
open scoped InnerProductSpace EuclideanGeometry

structure InterpolatesSqNorm (L : Pt →ᵃ[ℝ] ℝ) (A B C : Pt) : Prop where
  first : L A = ‖A‖ ^ 2
  second : L B = ‖B‖ ^ 2
  third : L C = ‖C‖ ^ 2

theorem InterpolatesSqNorm.unique {L K : Pt →ᵃ[ℝ] ℝ} {A B C : Pt}
    (hL : InterpolatesSqNorm L A B C) (hK : InterpolatesSqNorm K A B C)
    (h : orient A B C ≠ 0) : L = K := by
  have hn : ¬Collinear ℝ ({A, B, C} : Set Pt) := fun hc => h (orient_eq_zero_of_collinear hc)
  let T : Affine.Simplex ℝ Pt 2 := ⟨![A, B, C], affineIndependent_iff_not_collinear_set.mpr hn⟩
  apply AffineMap.ext_on (T.affineSpan_eq_top finrank_euclideanSpace_fin)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hL.first.trans hK.first.symm
  · exact hL.second.trans hK.second.symm
  · exact hL.third.trans hK.third.symm

namespace NormalizedFold

def E : Pt := !₂[1, 0]

def opposite (s t : ℝ) : ℝ := ∠ (0 : Pt) !₂[s, t] E

theorem orient_base (s t : ℝ) : orient 0 E !₂[s, t] = t := by
  simp [orient, E, x, y]

theorem opposite_dot (s t : ℝ) :
    ⟪(0 : Pt) - !₂[s, t], E - !₂[s, t]⟫_ℝ = s ^ 2 - s + t ^ 2 := by
  rw [inner_coordinates]
  simp [E, x, y]
  ring

theorem norm_sq_pair (s t : ℝ) : ‖(!₂[s, t] : Pt)‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

theorem cot_opposite (s : ℝ) {t : ℝ} (ht : t ≠ 0) :
    cot (opposite s t) = (s ^ 2 - s + t ^ 2) / |t| := by
  have h : orient 0 E !₂[s, t] ≠ 0 := (orient_base s t).trans_ne ht
  rw [opposite, cot_oppositeAngle h, opposite_dot, orient_base]

variable {u v x y : ℝ}

theorem upper_mem_Ioo (u : ℝ) (hv : 0 < v) : opposite u v ∈ Set.Ioo 0 π :=
  oppositeAngle_mem_Ioo ((orient_base u v).trans_ne hv.ne')

theorem lower_mem_Ioo (x : ℝ) (hy : 0 < y) : opposite x (-y) ∈ Set.Ioo 0 π :=
  oppositeAngle_mem_Ioo ((orient_base x (-y)).trans_ne (neg_lt_zero.mpr hy).ne)

theorem cot_upper (u : ℝ) (hv : 0 < v) :
    cot (opposite u v) = (u ^ 2 - u + v ^ 2) / v := by
  rw [cot_opposite u hv.ne', abs_of_pos hv]

theorem cot_lower (x : ℝ) (hy : 0 < y) :
    cot (opposite x (-y)) = (x ^ 2 - x + y ^ 2) / y := by
  rw [cot_opposite x (neg_lt_zero.mpr hy).ne, neg_sq, abs_neg, abs_of_pos hy]

def plane (u v : ℝ) : Pt →ᵃ[ℝ] ℝ :=
  (EuclideanSpace.projₗ 0 + cot (opposite u v) • EuclideanSpace.projₗ 1 :
    Pt →ₗ[ℝ] ℝ).toAffineMap

theorem plane_apply (u v s t : ℝ) :
    plane u v !₂[s, t] = s + t * cot (opposite u v) := by
  rw [mul_comm t]
  rfl

theorem plane_on_edge (u v s : ℝ) : plane u v !₂[s, 0] = s := by
  rw [plane_apply, zero_mul, add_zero]

theorem plane_interpolates (u : ℝ) (hv : 0 < v) :
    InterpolatesSqNorm (plane u v) 0 E !₂[u, v] := by
  constructor
  · simp [plane]
  · rw [E, plane_on_edge, norm_sq_pair]
    simp
  · rw [plane_apply, cot_upper u hv, mul_div_cancel₀ _ hv.ne', norm_sq_pair]
    ring

def excess (u v x y : ℝ) : ℝ := ‖(!₂[x, -y] : Pt)‖ ^ 2 - plane u v !₂[x, -y]

theorem excess_eq_cot (u v x : ℝ) (hy : 0 < y) :
    excess u v x y = y * (cot (opposite u v) + cot (opposite x (-y))) := by
  rw [excess, norm_sq_pair, plane_apply, cot_lower x hy, mul_add, mul_div_cancel₀ _ hy.ne']
  ring

theorem excess_eq_sin (u x : ℝ) (hv : 0 < v) (hy : 0 < y) :
    excess u v x y = y * (sin (opposite u v + opposite x (-y)) /
      (sin (opposite u v) * sin (opposite x (-y)))) := by
  rw [excess_eq_cot u v x hy, cot_add_cot_eq_sin_add (upper_mem_Ioo u hv) (lower_mem_Ioo x hy)]

theorem excess_nonneg_iff (hv : 0 < v) (hy : 0 < y) :
    0 ≤ excess u v x y ↔ opposite u v + opposite x (-y) ≤ π := by
  have hθ := upper_mem_Ioo u hv
  have hψ := lower_mem_Ioo x hy
  have hd := mul_pos (sin_pos_of_mem_Ioo hθ) (sin_pos_of_mem_Ioo hψ)
  rw [excess_eq_sin u x hv hy, mul_nonneg_iff_of_pos_left hy, le_div_iff₀ hd, zero_mul]
  exact (sin_add_sign hθ hψ).1

theorem excess_eq_zero_iff (hv : 0 < v) (hy : 0 < y) :
    excess u v x y = 0 ↔ opposite u v + opposite x (-y) = π := by
  have hθ := upper_mem_Ioo u hv
  have hψ := lower_mem_Ioo x hy
  have hd := mul_pos (sin_pos_of_mem_Ioo hθ) (sin_pos_of_mem_Ioo hψ)
  rw [excess_eq_sin u x hv hy, mul_eq_zero_iff_left hy.ne', div_eq_zero_iff,
    or_iff_left hd.ne']
  exact (sin_add_sign hθ hψ).2

theorem excess_pos_iff (hv : 0 < v) (hy : 0 < y) :
    0 < excess u v x y ↔ opposite u v + opposite x (-y) < π := by
  rw [lt_iff_le_and_ne, ne_comm, excess_nonneg_iff hv hy, Ne, excess_eq_zero_iff hv hy,
    ← lt_iff_le_and_ne]

theorem fold_criterion {L : Pt →ᵃ[ℝ] ℝ} (hL : InterpolatesSqNorm L 0 E !₂[u, v])
    (hv : 0 < v) (hy : 0 < y) :
    (L !₂[x, -y] ≤ ‖(!₂[x, -y] : Pt)‖ ^ 2 ↔ opposite u v + opposite x (-y) ≤ π) ∧
    (L !₂[x, -y] = ‖(!₂[x, -y] : Pt)‖ ^ 2 ↔ opposite u v + opposite x (-y) = π) := by
  rw [hL.unique (plane_interpolates u hv) ((orient_base u v).trans_ne hv.ne'),
    ← sub_nonneg, eq_comm, ← sub_eq_zero]
  exact ⟨excess_nonneg_iff hv hy, excess_eq_zero_iff hv hy⟩

end NormalizedFold
end DelaunayDirect.DelaunayCompletion
