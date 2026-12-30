module

public import DelaunayDirect.LowerGP.FaceLift
public import Mathlib.Analysis.InnerProductSpace.Dual
import DelaunayDirect.LowerGP.SiteInjective
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open EuclideanGeometry

def circlePlane (c : Sphere Point) : Point →ᴬ[ℝ] ℝ :=
  (2 : ℝ) • (innerSL ℝ c.center).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ Point (c.radius ^ 2 - ‖c.center‖ ^ 2)

theorem circlePlane_apply (c : Sphere Point) (x : Point) :
    circlePlane c x = 2 * inner ℝ c.center x + (c.radius ^ 2 - ‖c.center‖ ^ 2) := rfl

theorem circlePlane_contLinear (c : Sphere Point) (v : Point) :
    (circlePlane c).contLinear v = 2 * inner ℝ c.center v := by
  change 2 * inner ℝ c.center v + 0 = _
  rw [add_zero]

theorem power_eq_norm_sq_sub_circlePlane (c : Sphere Point) (x : Point) :
    c.power x = ‖x‖ ^ 2 - circlePlane c x := by
  rw [Sphere.power, dist_eq_norm, norm_sub_sq_real, real_inner_comm c.center x, circlePlane_apply]
  ring

theorem circlePlane_eq_norm_sq_of_mem {c : Sphere Point} {x : Point} (hx : x ∈ c) :
    circlePlane c x = ‖x‖ ^ 2 := by
  have hp := (Sphere.power_eq_zero_iff_mem_sphere (Sphere.radius_nonneg_of_mem hx)).mpr hx
  rwa [power_eq_norm_sq_sub_circlePlane, sub_eq_zero, eq_comm] at hp

theorem circlePlane_eq_iff {c d : Sphere Point} (hc : 0 ≤ c.radius) (hd : 0 ≤ d.radius) :
    circlePlane c = circlePlane d ↔ c = d := by
  refine ⟨fun he => ?_, congrArg circlePlane⟩
  have ho : c.center = d.center := by
    apply ext_inner_right ℝ
    intro v
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
    rw [← circlePlane_contLinear, ← circlePlane_contLinear, he]
  have h₀ := ContinuousAffineMap.congr_fun he 0
  rw [circlePlane_apply, circlePlane_apply, ho, add_right_inj, sub_left_inj,
    pow_left_inj₀ hc hd two_ne_zero] at h₀
  exact Sphere.ext ho h₀

namespace Face

variable (G : Face Site)

def circumcenter : Point :=
  (1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ Point).symm G.heightPlane.contLinear

theorem two_mul_inner_circumcenter (v : Point) :
    2 * inner ℝ G.circumcenter v = G.heightPlane.contLinear v := by
  rw [circumcenter, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  ring

def circumcircle : Sphere Point :=
  ⟨G.circumcenter, dist G.src.point G.circumcenter⟩

theorem circumcircle_radius_nonneg : 0 ≤ G.circumcircle.radius := dist_nonneg

theorem src_mem_circumcircle : G.src.point ∈ G.circumcircle := mem_sphere.mpr rfl

theorem circlePlane_circumcircle : circlePlane G.circumcircle = G.heightPlane := by
  apply ContinuousAffineMap.toAffineMap_injective
  refine AffineMap.ext_linear ?_ (p := G.src.point)
    ((circlePlane_eq_norm_sq_of_mem G.src_mem_circumcircle).trans G.heightPlane_src.symm)
  exact LinearMap.ext fun v =>
    (circlePlane_contLinear G.circumcircle v).trans (G.two_mul_inner_circumcenter v)

theorem circumcircle_power (x : Point) :
    G.circumcircle.power x = ‖x‖ ^ 2 - G.heightPlane x := by
  rw [power_eq_norm_sq_sub_circlePlane, circlePlane_circumcircle]

theorem mem_circumcircle_iff (x : Point) :
    x ∈ G.circumcircle ↔ G.heightPlane x = ‖x‖ ^ 2 := by
  rw [← Sphere.power_eq_zero_iff_mem_sphere G.circumcircle_radius_nonneg,
    circumcircle_power, sub_eq_zero, eq_comm]

theorem circumcircle_radius_le_dist_iff (x : Point) :
    G.circumcircle.radius ≤ dist x G.circumcircle.center ↔ G.heightPlane x ≤ ‖x‖ ^ 2 := by
  rw [← Sphere.power_nonneg_iff_radius_le_dist_center G.circumcircle_radius_nonneg,
    circumcircle_power, sub_nonneg]

theorem circumcircle_radius_lt_dist_iff (x : Point) :
    G.circumcircle.radius < dist x G.circumcircle.center ↔ G.heightPlane x < ‖x‖ ^ 2 := by
  rw [← Sphere.power_pos_iff_radius_lt_dist_center G.circumcircle_radius_nonneg,
    circumcircle_power, sub_pos]

theorem dst_mem_circumcircle : G.dst.point ∈ G.circumcircle :=
  (G.mem_circumcircle_iff _).mpr G.heightPlane_dst

namespace Clockwise

variable {G} (hG : G.Clockwise)
include hG

theorem apex_mem_circumcircle : G.apex.point ∈ G.circumcircle :=
  (G.mem_circumcircle_iff _).mpr hG.heightPlane_apex

theorem circumcircle_radius_pos : 0 < G.circumcircle.radius :=
  dist_nonneg.trans_lt (Sphere.dist_center_midpoint_lt_radius
    G.src_mem_circumcircle G.dst_mem_circumcircle hG.src_point_ne_dst_point)

theorem circumcircle_unique {c : Sphere Point} (ha : G.src.point ∈ c)
    (hb : G.dst.point ∈ c) (hc : G.apex.point ∈ c) : c = G.circumcircle := by
  rw [← circlePlane_eq_iff (Sphere.radius_nonneg_of_mem ha) G.circumcircle_radius_nonneg,
    circlePlane_circumcircle]
  exact hG.heightPlane_unique (circlePlane_eq_norm_sq_of_mem ha)
    (circlePlane_eq_norm_sq_of_mem hb) (circlePlane_eq_norm_sq_of_mem hc)

theorem cospherical_iff_mem_circumcircle (x : Point) :
    Cospherical ({G.src.point, G.dst.point, G.apex.point, x} : Set Point) ↔ x ∈ G.circumcircle := by
  rw [cospherical_iff_exists_sphere]
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Sphere.mem_coe]
  constructor
  · rintro ⟨c, ha, hb, hc, hx⟩
    rwa [hG.circumcircle_unique ha hb hc] at hx
  · exact fun hx => ⟨_, G.src_mem_circumcircle, G.dst_mem_circumcircle,
      hG.apex_mem_circumcircle, hx⟩

end Clockwise

end Face

end DelaunayDirect.LowerGP
