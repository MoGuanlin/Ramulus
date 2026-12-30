module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonDevelopment

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open EdgeReading
open scoped EuclideanSpace RealInnerProductSpace

variable {A B P : Point} {d r t : ℝ}

private theorem base_inner (A B C : Point) :
    ⟪B - A, C - A⟫ = (dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2) / 2 := by
  rw [dist_eq_norm' A B, dist_eq_norm' A C, dist_eq_norm B C,
    ← sub_sub_sub_cancel_right B C A, norm_sub_sq_real (B - A) (C - A)]
  ring

private theorem base_coordinates_sq (A B C : Point) :
    ⟪B - A, C - A⟫ ^ 2 + side A B C ^ 2 = (dist A B * dist A C) ^ 2 := by
  rw [side, planeOrientation.inner_sq_add_areaForm_sq, mul_pow,
    dist_eq_norm' A B, dist_eq_norm' A C]

private theorem existsUnique_base_coordinates (hAB : A ≠ B) (x y : ℝ) :
    ∃! C : Point, ⟪B - A, C - A⟫ = x ∧ side A B C = y := by
  have hn : ‖B - A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm))
  refine existsUnique_of_exists_of_unique ?_ ?_
  · refine ⟨(x / ‖B - A‖ ^ 2) • (B - A) +
      (y / ‖B - A‖ ^ 2) • planeOrientation.rightAngleRotation (B - A) + A, ?_⟩
    simp only [side, add_sub_cancel_right, inner_add_right, real_inner_smul_right,
      map_add, map_smul, smul_eq_mul, planeOrientation.inner_rightAngleRotation_right,
      planeOrientation.areaForm_rightAngleRotation_right, Orientation.areaForm_apply_self,
      real_inner_self_eq_norm_sq, neg_zero, mul_zero, add_zero, zero_add, div_mul_cancel₀ _ hn,
      and_self]
  · intro C D hC hD
    have h := planeOrientation.inner_sq_add_areaForm_sq (B - A) ((C - A) - (D - A))
    unfold side at hC hD
    rw [inner_sub_right, map_sub, hC.1, hD.1, hC.2, hD.2] at h
    simpa [sub_sub_sub_cancel_right, sub_eq_zero, hn] using h.symm

theorem side_sq_eq_lengths (A B C : Point) :
    side A B C ^ 2 = (dist A B * dist A C) ^ 2 -
      ((dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2) / 2) ^ 2 := by
  rw [← base_coordinates_sq, base_inner, add_sub_cancel_left]

private theorem area_sq_pos_iff (hlo : |r - t| ≤ d) (hhi : d ≤ r + t) :
    0 < (d * r) ^ 2 - ((d ^ 2 + r ^ 2 - t ^ 2) / 2) ^ 2 ↔
      |r - t| < d ∧ d < r + t := by
  have hd := (abs_nonneg _).trans hlo
  have hle : (r - t) ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hd])
  rw [show (d * r) ^ 2 - ((d ^ 2 + r ^ 2 - t ^ 2) / 2) ^ 2 =
        (d ^ 2 - (r - t) ^ 2) * ((r + t) ^ 2 - d ^ 2) / 4 by ring,
    div_pos_iff_of_pos_right (by norm_num), mul_pos_iff,
    or_iff_left (fun h => (sub_nonneg.mpr hle).not_gt h.1), sub_pos, sub_pos,
    sq_lt_sq, abs_of_nonneg hd, sq_lt_sq₀ hd (hd.trans hhi)]

theorem not_collinear_iff_triangle_bounds (A B C : Point) :
    ¬ Collinear ℝ ({A, B, C} : Set Point) ↔
      |dist A C - dist B C| < dist A B ∧ dist A B < dist A C + dist B C := by
  rw [← side_eq_zero_iff_collinear, ← ne_eq, ← sq_pos_iff, side_sq_eq_lengths]
  exact area_sq_pos_iff (abs_dist_sub_le A B C) (dist_triangle_right A B C)

theorem nondegenerate_iff_triangle_bounds {ι : Type*} [DecidableEq ι] {Q : Polygon ι}
    {X : Q.vertices → Point} :
    Q.Nondegenerate X ↔ ∀ u v w : Q.vertices, {u.val, v.val, w.val} ∈ Q.faces →
      |dist (X u) (X w) - dist (X v) (X w)| < dist (X u) (X v) ∧
        dist (X u) (X v) < dist (X u) (X w) + dist (X v) (X w) := by
  simp only [nondegenerate_iff, not_collinear_iff_triangle_bounds]

theorem existsUnique_tip_side_pos (hAB : A ≠ B) (hr : 0 < r) (ht : 0 < t)
    (hlo : |r - t| < dist A B) (hhi : dist A B < r + t) :
    ∃! C : Point, dist A C = r ∧ dist B C = t ∧ 0 < side A B C := by
  let x := (dist A B ^ 2 + r ^ 2 - t ^ 2) / 2
  let y := Real.sqrt ((dist A B * r) ^ 2 - x ^ 2)
  have hp : 0 < (dist A B * r) ^ 2 - x ^ 2 :=
    (area_sq_pos_iff hlo.le hhi.le).mpr ⟨hlo, hhi⟩
  have hy : 0 < y := Real.sqrt_pos.mpr hp
  have hxy : x ^ 2 + y ^ 2 = (dist A B * r) ^ 2 := by
    rw [show y ^ 2 = _ from Real.sq_sqrt hp.le]
    ring
  refine (existsUnique_congr ?_).mp (existsUnique_base_coordinates hAB x y)
  intro C
  have hc := base_coordinates_sq A B C
  constructor
  · rintro ⟨hx, hs⟩
    rw [hx, hs, hxy, mul_pow, mul_pow] at hc
    have hr' := (sq_eq_sq₀ dist_nonneg hr.le).mp
      (mul_left_cancel₀ (pow_ne_zero 2 (dist_pos.mpr hAB).ne') hc.symm)
    refine ⟨hr', (sq_eq_sq₀ dist_nonneg ht.le).mp ?_, hs.symm ▸ hy⟩
    rw [base_inner, hr'] at hx
    unfold x at hx
    linarith only [hx]
  · rintro ⟨hr', ht', hs⟩
    have hx : ⟪B - A, C - A⟫ = x := by rw [base_inner, hr', ht']
    rw [hx, hr', ← hxy] at hc
    exact ⟨hx, (sq_eq_sq₀ hs.le hy.le).mp (add_left_cancel hc)⟩

theorem existsUnique_tip_side_neg (hAB : A ≠ B) (hr : 0 < r) (ht : 0 < t)
    (hlo : |r - t| < dist A B) (hhi : dist A B < r + t) :
    ∃! C : Point, dist A C = r ∧ dist B C = t ∧ side A B C < 0 := by
  rw [abs_sub_comm, dist_comm] at hlo
  rw [dist_comm, add_comm] at hhi
  refine (existsUnique_congr ?_).mp (existsUnique_tip_side_pos hAB.symm ht hr hlo hhi)
  intro C
  rw [side_swap, neg_pos, and_left_comm]

theorem existsUnique_tip_opposite (hP : ¬ Collinear ℝ ({A, B, P} : Set Point))
    (hr : 0 < r) (ht : 0 < t) (hlo : |r - t| < dist A B) (hhi : dist A B < r + t) :
    ∃! C : Point, dist A C = r ∧ dist B C = t ∧ side A B P * side A B C < 0 := by
  have hAB := ne₁₂_of_not_collinear hP
  rcases lt_or_gt_of_ne (mt side_eq_zero_iff_collinear.mp hP) with hp | hp
  · simpa only [mul_neg_iff, hp, hp.not_gt, false_and, true_and, false_or] using
      existsUnique_tip_side_pos hAB hr ht hlo hhi
  · simpa only [mul_neg_iff, hp, hp.not_gt, false_and, true_and, or_false] using
      existsUnique_tip_side_neg hAB hr ht hlo hhi

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
