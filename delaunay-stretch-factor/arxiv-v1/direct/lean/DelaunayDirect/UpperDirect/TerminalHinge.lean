module

public import DelaunayDirect.UpperDirect.TerminalRemainder
public import DelaunayDirect.UpperDirect.TerminalCrossings
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set EuclideanGeometry AffineMap
open scoped RealInnerProductSpace EuclideanSpace

namespace TerminalRefinement

variable {A B X Z : Point} {c : Sphere Point} {t : ℝ}

private theorem balance (hy : lineMap X Z t ∈ line[ℝ, A, B])
    (f : Point →ₗ[ℝ] ℝ) (hf : f (B - A) = 0) :
    (1 - t) * f (X - A) + t * f (Z - A) = 0 := by
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  have he : lineMap (X -ᵥ A) (Z -ᵥ A) t = r • (B -ᵥ A) := by
    rw [← lineMap_vsub_lineMap, lineMap_same, const_apply, ← hr, lineMap_vsub_left]
  simpa only [vsub_eq_sub, lineMap_apply_module, map_add, map_smul, smul_eq_mul, hf, mul_zero]
    using congrArg f he

private theorem power_sub_cos (ha : A ∈ c) (B X : Point) :
    c.power X - cos (∠ A X B) * (dist A X * dist B X) =
      ⟪(A - c.center) + (B - c.center), X - A⟫ := by
  rw [Sphere.power, ← mem_sphere.mp ha, angle, vsub_eq_sub, vsub_eq_sub,
    dist_eq_norm A X, dist_eq_norm B X, InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  simp only [dist_eq_norm, norm_sub_sq_real, inner_add_left, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm]
  ring

private theorem sin_mul_dist_eq_area (o : Orientation ℝ Point (Fin 2)) (A B X : Point) :
    sin (∠ A X B) * (dist A X * dist B X) = |o.areaForm (B - A) (X - A)| := by
  rw [angle, vsub_eq_sub, vsub_eq_sub, dist_eq_norm, dist_eq_norm,
    InnerProductGeometry.sin_angle_mul_norm_mul_norm, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← sq, ← o.inner_sq_add_areaForm_sq, add_sub_cancel_left,
    Real.sqrt_sq_eq_abs]
  rw [← sub_add_sub_cancel B A X, map_add, o.areaForm_apply_self, add_zero,
    o.areaForm_swap, ← neg_sub X A, map_neg, neg_neg]

private theorem area_balance (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : lineMap X Z t ∈ line[ℝ, A, B]) :
    (1 - t) * (sin (∠ A X B) * (dist A X * dist B X)) =
      t * (sin (∠ A Z B) * (dist A Z * dist B Z)) := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  have h := balance hy (o.areaForm (B - A)) (o.areaForm_apply_self _)
  rw [sin_mul_dist_eq_area o, sin_mul_dist_eq_area o]
  simpa only [abs_neg, abs_mul, abs_of_pos ht.1, abs_of_pos (sub_pos.mpr ht.2)] using
    congrArg abs (eq_neg_iff_add_eq_zero.mpr h)

theorem sin_angle_add_mul_eq_power (ha : A ∈ c) (hb : B ∈ c)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hy : lineMap X Z t ∈ line[ℝ, A, B]) :
    sin (∠ A X B + ∠ A Z B) * ((1 - t) * (dist A X * dist B X)) =
      sin (∠ A Z B) * ((1 - t) * c.power X + t * c.power Z) := by
  have hb₀ := (Sphere.power_eq_zero_iff_mem_sphere (Sphere.radius_nonneg_of_mem ha)).mpr hb
  have hperp : innerₗ Point ((A - c.center) + (B - c.center)) (B - A) = 0 := by
    rw [innerₗ_apply_apply, ← power_sub_cos ha, hb₀, dist_self, mul_zero, mul_zero, sub_zero]
  have hp := balance hy _ hperp
  rw [innerₗ_apply_apply, innerₗ_apply_apply, ← power_sub_cos ha, ← power_sub_cos ha] at hp
  rw [Real.sin_add]
  linear_combination cos (∠ A Z B) * area_balance ht hy - sin (∠ A Z B) * hp

private theorem not_collinear_of_off_line (hab : A ≠ B) (hx : X ∉ line[ℝ, A, B]) :
    ¬ Collinear ℝ ({A, X, B} : Set Point) :=
  fun h => hx (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)

theorem hinge_angles_of_circle (hab : A ≠ B) (hop : line[ℝ, A, B].SOppSide X Z)
    (ha : A ∈ c) (hb : B ∈ c) (hx : c.radius ≤ dist X c.center) (hz : c.radius ≤ dist Z c.center) :
    ∠ A X B + ∠ A Z B ≤ π ∧ (∠ A X B + ∠ A Z B = π ↔ X ∈ c ∧ Z ∈ c) := by
  have hnX := not_collinear_of_off_line hab hop.left_notMem
  have hnZ := not_collinear_of_off_line hab hop.right_notMem
  obtain ⟨Y, hy, hY⟩ := hop.exists_sbtw
  obtain ⟨t, ht, rfl⟩ := hY.mem_image_Ioo
  have h₁ := sub_pos.mpr ht.2
  have hd := mul_pos h₁ (mul_pos (dist_pos.mpr (ne₁₂_of_not_collinear hnX))
    (dist_pos.mpr (ne₂₃_of_not_collinear hnX).symm))
  have hs := sin_pos_of_not_collinear hnZ
  have hr := Sphere.radius_nonneg_of_mem ha
  have hX := mul_nonneg h₁.le ((Sphere.power_nonneg_iff_radius_le_dist_center hr).mpr hx)
  have hZ := mul_nonneg ht.1.le ((Sphere.power_nonneg_iff_radius_le_dist_center hr).mpr hz)
  have hp := sin_angle_add_mul_eq_power ha hb ht hy
  have hsin : 0 ≤ sin (∠ A X B + ∠ A Z B) := by
    rw [← mul_nonneg_iff_left_nonneg_of_pos hd, hp]
    exact mul_nonneg hs.le (add_nonneg hX hZ)
  have hle : ∠ A X B + ∠ A Z B ≤ π := by
    by_contra! hlt
    have hpos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt)
      (by linarith only [angle_lt_pi_of_not_collinear hnX, angle_lt_pi_of_not_collinear hnZ])
    rw [sin_sub_pi] at hpos
    exact (neg_pos.mp hpos).not_ge hsin
  have heq : ∠ A X B + ∠ A Z B = π ↔ sin (∠ A X B + ∠ A Z B) = 0 := by
    refine ⟨fun h => h.symm ▸ sin_pi, fun h => hle.eq_or_lt.resolve_right fun hlt => ?_⟩
    exact (sin_pos_of_pos_of_lt_pi (add_pos (angle_pos_of_not_collinear hnX)
      (angle_pos_of_not_collinear hnZ)) hlt).ne' h
  refine ⟨hle, ?_⟩
  rw [heq, ← mul_eq_zero_iff_right hd.ne', hp, mul_eq_zero_iff_left hs.ne',
    add_eq_zero_iff_of_nonneg hX hZ, mul_eq_zero_iff_left h₁.ne', mul_eq_zero_iff_left ht.1.ne',
    Sphere.power_eq_zero_iff_mem_sphere hr, Sphere.power_eq_zero_iff_mem_sphere hr]

end TerminalRefinement

variable {S : Finset Point}

namespace LegalDelaunay

open TerminalRefinement

variable (D : LegalDelaunay S) {A B X Z : S}

theorem hinge_angle_le (e : D.graph.Adj A B)
    (hop : line[ℝ, (A : Point), (B : Point)].SOppSide (X : Point) (Z : Point)) :
    ∠ (A : Point) (X : Point) (B : Point) + ∠ (A : Point) (Z : Point) (B : Point) ≤ π := by
  obtain ⟨c, ha, hb, hc⟩ := D.empty_circle e
  exact (hinge_angles_of_circle (Subtype.coe_ne_coe.mpr e.ne) hop ha hb (hc X) (hc Z)).1

end LegalDelaunay

namespace TerminalRefinement

variable {D : LegalDelaunay S} {u v : FaceExit D}

theorem FaceExit.entryAngle_eq_of_shared (shared : s(u.A, u.B) = s(v.A, v.X)) :
    v.entryAngle = ∠ (u.A : Point) (v.B : Point) (u.B : Point) := by
  unfold FaceExit.entryAngle
  rcases Sym2.eq_iff.mp shared with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb]
  · rw [← ha, ← hb, angle_comm]

namespace Transit

theorem of_sOppSide (shared : s(u.A, u.B) = s(v.A, v.X))
    (hop : line[ℝ, (u.A : Point), (u.B : Point)].SOppSide (u.X : Point) (v.B : Point)) :
    Transit u v := by
  refine ⟨shared, ?_⟩
  rw [FaceExit.entryAngle_eq_of_shared shared]
  exact D.hinge_angle_le u.edgeAB hop

theorem of_crossing {X Q : S} {t : ℝ} (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (c : Crossing D X Q u.A u.B t) (shared : s(u.A, u.B) = s(v.A, v.X))
    (hX : line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (u.X : Point) (X : Point))
    (hQ : line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (v.B : Point) (Q : Point)) :
    Transit u v :=
  of_sOppSide shared ((hX.trans_sOppSide (c.transverse h hne).1).trans_sSameSide hQ.symm)

end Transit

end TerminalRefinement

end DelaunayDirect
