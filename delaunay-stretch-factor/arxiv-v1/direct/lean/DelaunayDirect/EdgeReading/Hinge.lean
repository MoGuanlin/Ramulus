module

public import DelaunayDirect.EdgeReading.Reading

@[expose] public section

noncomputable section

namespace DelaunayDirect

open EuclideanGeometry Real Set
open scoped EuclideanSpace RealInnerProductSpace

namespace EdgeReading

def planeOrientation : Orientation ℝ Point (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

def side (A B P : Point) : ℝ := planeOrientation.areaForm (B - A) (P - A)

theorem side_eq_areaForm (A B P : Point) :
    side A B P = planeOrientation.areaForm (A - P) (B - P) := by
  rw [side, ← sub_sub_sub_cancel_right B A P, ← neg_sub A P, map_sub,
    LinearMap.sub_apply, map_neg, map_neg, Orientation.areaForm_apply_self,
    planeOrientation.areaForm_swap (B - P) (A - P)]
  ring

theorem sin_angle_mul_dist_mul_dist (A B P : Point) :
    sin (∠ A P B) * (dist A P * dist B P) = |side A B P| := by
  rw [angle, vsub_eq_sub, vsub_eq_sub, dist_eq_norm, dist_eq_norm,
    InnerProductGeometry.sin_angle_mul_norm_mul_norm, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← planeOrientation.inner_sq_add_areaForm_sq,
    ← sq, add_sub_cancel_left, sqrt_sq_eq_abs, side_eq_areaForm]

variable {A B P Q : Point} {c : Sphere Point}

theorem side_eq_zero_iff_collinear : side A B P = 0 ↔ Collinear ℝ ({A, B, P} : Set Point) := by
  rw [← abs_eq_zero, ← sin_angle_mul_dist_mul_dist, mul_eq_zero, mul_eq_zero, dist_eq_zero,
    dist_eq_zero, Set.pair_comm B P, collinear_iff_eq_or_eq_or_sin_eq_zero]
  tauto

theorem angle_mem_of_side_ne_zero (hp : side A B P ≠ 0) : ∠ A P B ∈ Ioo 0 π := by
  have hn := mt side_eq_zero_iff_collinear.mpr hp
  rw [Set.pair_comm B P] at hn
  exact ⟨angle_pos_of_not_collinear hn, angle_lt_pi_of_not_collinear hn⟩

end EdgeReading

end DelaunayDirect
