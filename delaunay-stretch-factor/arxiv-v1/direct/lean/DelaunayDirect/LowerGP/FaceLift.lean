module

public import DelaunayDirect.LowerGP.TriangleCrossing
public import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

theorem gram_eq_det₂_sq (u v : Point) :
    inner ℝ u u * inner ℝ v v - inner ℝ u v * inner ℝ u v = det₂ u v ^ 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, det₂]
  ring

namespace Face.Clockwise

variable {G : Face Site} (hG : G.Clockwise)
include hG

theorem sin_angle_mul_norm_mul_norm :
    sin G.angle * (‖G.src.point - G.apex.point‖ * ‖G.dst.point - G.apex.point‖) =
      -orient G.src.point G.dst.point G.apex.point := by
  rw [angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    InnerProductGeometry.sin_angle_mul_norm_mul_norm, gram_eq_det₂_sq, ← orient,
    orient_rot G.dst.point G.apex.point G.src.point, orient_rot G.src.point,
    sqrt_sq_eq_abs, abs_of_neg hG]

theorem sin_angle_pos : 0 < sin G.angle :=
  pos_of_mul_pos_left (hG.sin_angle_mul_norm_mul_norm.trans_gt (neg_pos.mpr hG))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem angle_mem : G.angle ∈ Ioo 0 π := by
  have hn := hG.sin_angle_pos.ne'
  exact ⟨(EuclideanGeometry.angle_nonneg ..).lt_of_ne fun e =>
      hn ((congrArg sin e.symm).trans sin_zero),
    (EuclideanGeometry.angle_le_pi ..).lt_of_ne fun e =>
      hn ((congrArg sin e).trans sin_pi)⟩

theorem cot_angle_mul_neg_orient :
    cot G.angle * -orient G.src.point G.dst.point G.apex.point =
      inner ℝ (G.src.point - G.apex.point) (G.dst.point - G.apex.point) := by
  rw [← hG.sin_angle_mul_norm_mul_norm, ← mul_assoc, cot_eq_cos_div_sin,
    div_mul_cancel₀ _ hG.sin_angle_pos.ne']
  exact InnerProductGeometry.cos_angle_mul_norm_mul_norm _ _

theorem cot_angle :
    cot G.angle = inner ℝ (G.src.point - G.apex.point) (G.dst.point - G.apex.point) /
      (-orient G.src.point G.dst.point G.apex.point) :=
  (eq_div_iff (neg_pos.mpr hG).ne').mpr hG.cot_angle_mul_neg_orient

end Face.Clockwise

def orientAffine (a b : Point) : Point →ᴬ[ℝ] ℝ where
  toFun := orient a b
  linear := {
    toFun := det₂ (b - a)
    map_add' := det₂_add_right _
    map_smul' := by
      intro t v
      simp only [det₂, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
      ring }
  map_vadd' := by
    intro x v
    change det₂ (b - a) (v + x - a) = det₂ (b - a) v + det₂ (b - a) (x - a)
    rw [add_sub_assoc, det₂_add_right]
  cont := continuous_orient a b

theorem orient_mul_affine_apply (f : Point →ᴬ[ℝ] ℝ) (a b c x : Point) :
    orient a b c * f x =
      orient b c x * f a + orient c a x * f b + orient a b x * f c := by
  have he (y : Point) : f.contLinear y = f y - f 0 := by
    simpa only [vsub_eq_sub, sub_zero] using f.contLinear_apply_vsub y 0
  have hv := congrArg f.contLinear (orient_smul_sum a b c x)
  simp only [map_add, map_smul, smul_eq_mul] at hv
  simp only [he] at hv
  linear_combination -hv - f 0 * orient_sum a b c x

namespace Face

variable (G : Face Site)

def heightPlane : Point →ᴬ[ℝ] ℝ :=
  (innerSL ℝ (G.src.point + G.dst.point)).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ Point (inner ℝ G.src.point G.dst.point) -
    cot G.angle • orientAffine G.src.point G.dst.point

theorem heightPlane_apply (x : Point) :
    G.heightPlane x = inner ℝ (G.src.point + G.dst.point) x - inner ℝ G.src.point G.dst.point -
      orient G.src.point G.dst.point x * cot G.angle := by
  rw [mul_comm _ (cot G.angle)]
  rfl

theorem norm_sq_sub_heightPlane (x : Point) :
    ‖x‖ ^ 2 - G.heightPlane x = inner ℝ (G.src.point - x) (G.dst.point - x) +
      orient G.src.point G.dst.point x * cot G.angle := by
  rw [heightPlane_apply, inner_add_left, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm G.dst.point x]
  ring

theorem heightPlane_src : G.heightPlane G.src.point = ‖G.src.point‖ ^ 2 := by
  symm
  rw [← sub_eq_zero, norm_sq_sub_heightPlane, orient_eq_zero_of_mem_segment (left_mem_segment ..)]
  simp

theorem heightPlane_dst : G.heightPlane G.dst.point = ‖G.dst.point‖ ^ 2 := by
  symm
  rw [← sub_eq_zero, norm_sq_sub_heightPlane, orient_eq_zero_of_mem_segment (right_mem_segment ..)]
  simp

theorem heightPlane_lineMap (p q : Point) (t : ℝ) :
    G.heightPlane (AffineMap.lineMap p q t) = (1 - t) * G.heightPlane p + t * G.heightPlane q := by
  rw [ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]

theorem heightPlane_contLinear (v : Point) :
    G.heightPlane.contLinear v = inner ℝ (G.src.point + G.dst.point) v -
      det₂ (G.dst.point - G.src.point) v * cot G.angle := by
  rw [mul_comm _ (cot G.angle)]
  change inner ℝ (G.src.point + G.dst.point) v - 0 -
    cot G.angle * det₂ (G.dst.point - G.src.point) v = _
  rw [sub_zero]

namespace Clockwise

variable {G} (hG : G.Clockwise)
include hG

theorem heightPlane_apex : G.heightPlane G.apex.point = ‖G.apex.point‖ ^ 2 := by
  symm
  rw [← sub_eq_zero, norm_sq_sub_heightPlane, ← hG.cot_angle_mul_neg_orient]
  ring

theorem heightPlane_unique {f : Point →ᴬ[ℝ] ℝ}
    (ha : f G.src.point = ‖G.src.point‖ ^ 2) (hb : f G.dst.point = ‖G.dst.point‖ ^ 2)
    (hc : f G.apex.point = ‖G.apex.point‖ ^ 2) : f = G.heightPlane := by
  ext x
  apply mul_left_cancel₀ (ne_of_lt hG)
  rw [orient_mul_affine_apply f, orient_mul_affine_apply G.heightPlane, ha, hb, hc,
    heightPlane_src, heightPlane_dst, hG.heightPlane_apex]

theorem heightPlane_rot : G.rot.heightPlane = G.heightPlane :=
  hG.heightPlane_unique hG.rot.heightPlane_apex G.rot.heightPlane_src G.rot.heightPlane_dst

end Clockwise

theorem heightPlane_map_eq_of_mem_sides {ι : Type*} {s : ι → Site} {F J : Face ι}
    (hj : J ∈ F.sides) (hf : (F.map s).Clockwise) :
    (J.map s).heightPlane = (F.map s).heightPlane := by
  simp only [sides, Multiset.mem_add, Multiset.mem_singleton] at hj
  rcases hj with (rfl | rfl) | rfl
  · rfl
  · exact hf.heightPlane_rot
  · exact hf.rot.heightPlane_rot.trans hf.heightPlane_rot

end Face

end DelaunayDirect.LowerGP
