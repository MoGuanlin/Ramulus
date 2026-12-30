module

public import DelaunayDirect.LowerGP.LiftIntersections

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.LiftMinimum

open EuclideanGeometry Set

variable {S : Finset Point} {x : Point} {b : S → ℝ} {u v : S} {G : Face S}
  {c : Sphere Point}

theorem cost_sub_norm_sq_eq_sum (hb : b ∈ feasible S x) :
    cost b - ‖x‖ ^ 2 = ∑ v, b v * dist (v : Point) x ^ 2 := by
  have hx : x ∈ (⟨x, 0⟩ : Sphere Point) := mem_sphere.mpr (dist_self x)
  rw [← circlePlane_eq_norm_sq_of_mem hx, cost_sub_affine_eq_sum hb,
    sum_positiveSites_eq_sum hb _ (fun v hv => by rw [hv, zero_mul])]
  simp only [← power_eq_norm_sq_sub_circlePlane, Sphere.power, zero_pow (by decide : 2 ≠ 0),
    sub_zero]

theorem norm_sq_le_cost (hb : b ∈ feasible S x) : ‖x‖ ^ 2 ≤ cost b := by
  rw [← sub_nonneg, cost_sub_norm_sq_eq_sum hb]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hb.1 v) (sq_nonneg _)

theorem norm_sq_le_height (hx : x ∈ convexHull ℝ (S : Set Point)) :
    ‖x‖ ^ 2 ≤ height S x :=
  (norm_sq_le_cost (weights_mem_feasible hx)).trans_eq (cost_weights hx)

theorem single_mem_feasible (v : S) : Pi.single v (1 : ℝ) ∈ feasible S v :=
  ⟨Pi.single_nonneg.mpr zero_le_one, Fintype.sum_pi_single' v 1,
    by rw [Fintype.sum_single_smul, one_smul]⟩

theorem cost_single (v : S) : cost (Pi.single v (1 : ℝ)) = ‖(v : Point)‖ ^ 2 := by
  simpa only [cost, smul_eq_mul, one_mul] using
    Fintype.sum_single_smul (fun w : S => ‖(w : Point)‖ ^ 2) (1 : ℝ) v

theorem height_site (v : S) : height S v = ‖(v : Point)‖ ^ 2 :=
  le_antisymm ((height_le_cost (single_mem_feasible v)).trans_eq (cost_single v))
    (norm_sq_le_height (subset_convexHull ℝ _ v.property))

theorem Supported.site_mem_hull_iff (H : Supported G) :
    (v : Point) ∈ (G.map site).hull ↔ v ∈ corners G := by
  rw [← H.height_eq_heightPlane_iff (subset_convexHull ℝ _ v.property),
    height_site, eq_comm, H.heightPlane_eq_norm_sq_iff]

theorem emptyCircle_iff_circlePlane_le_norm_sq (hr : 0 ≤ c.radius) :
    EmptyCircle S c ↔ ∀ v : S, circlePlane c v ≤ ‖(v : Point)‖ ^ 2 := by
  simp only [EmptyCircle, ← Sphere.power_nonneg_iff_radius_le_dist_center hr,
    power_eq_norm_sq_sub_circlePlane, sub_nonneg]

namespace Supported

variable (H : Supported G)
include H

theorem segment_subset_hull (hu : u ∈ corners G) (hv : v ∈ corners G) :
    segment ℝ (u : Point) (v : Point) ⊆ (G.map site).hull :=
  (convex_convexHull ℝ _).segment_subset (H.site_mem_hull_iff.mpr hu) (H.site_mem_hull_iff.mpr hv)

theorem segment_inter_hull_of_emptyCircle (hc : EmptyCircle S c)
    (hu : (u : Point) ∈ c) (hv : (v : Point) ∈ c) :
    segment ℝ (u : Point) (v : Point) ∩ (G.map site).hull =
      convexHull ℝ (Subtype.val '' (↑({u, v} ∩ corners G) : Set S)) := by
  have hf := (emptyCircle_iff_circlePlane_le_norm_sq (Sphere.radius_nonneg_of_mem hu)).mp hc
  have he : ∀ w ∈ ({u, v} : Finset S), circlePlane c w = ‖(w : Point)‖ ^ 2 := by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨circlePlane_eq_norm_sq_of_mem hu, circlePlane_eq_norm_sq_of_mem hv⟩
  rw [← H.convexHull_inter_hull hf he, Finset.coe_insert, Finset.coe_singleton, image_pair,
    convexHull_pair]

private theorem left_mem_corners_of_sbtw (hc : EmptyCircle S c)
    (hu : (u : Point) ∈ c) (hv : (v : Point) ∈ c)
    (hx : Sbtw ℝ (u : Point) x (v : Point)) (hg : x ∈ (G.map site).hull) :
    u ∈ corners G := by
  by_contra hn
  have hi : x ∈ segment ℝ (u : Point) (v : Point) ∩ (G.map site).hull :=
    ⟨hx.wbtw.mem_segment, hg⟩
  rw [H.segment_inter_hull_of_emptyCircle hc hu hv, Finset.insert_inter_of_notMem hn,
    Finset.coe_inter, Finset.coe_singleton] at hi
  have he : x ∈ convexHull ℝ (Subtype.val '' ({v} : Set S)) :=
    convexHull_mono (image_mono inter_subset_left) hi
  rw [image_singleton, convexHull_singleton, mem_singleton_iff] at he
  exact hx.ne_right he

theorem mem_hull_iff_of_sbtw (hc : EmptyCircle S c)
    (hu : (u : Point) ∈ c) (hv : (v : Point) ∈ c)
    (hx : Sbtw ℝ (u : Point) x (v : Point)) :
    x ∈ (G.map site).hull ↔ u ∈ corners G ∧ v ∈ corners G :=
  ⟨fun hg => ⟨H.left_mem_corners_of_sbtw hc hu hv hx hg,
    H.left_mem_corners_of_sbtw hc hv hu hx.symm hg⟩,
    fun h => H.segment_subset_hull h.1 h.2 hx.wbtw.mem_segment⟩

theorem midpoint_mem_hull_iff (hc : EmptyCircle S c)
    (hu : (u : Point) ∈ c) (hv : (v : Point) ∈ c) :
    midpoint ℝ (u : Point) (v : Point) ∈ (G.map site).hull ↔ u ∈ corners G ∧ v ∈ corners G := by
  rcases eq_or_ne u v with rfl | hne
  · rw [midpoint_self, H.site_mem_hull_iff, and_self]
  exact H.mem_hull_iff_of_sbtw hc hu hv (sbtw_midpoint_of_ne ℝ (Subtype.val_injective.ne hne))

end Supported

theorem exists_emptyCircle_iff_exists_supported (hS : GeneralPosition S) (hcard : 3 ≤ S.card) :
    (∃ c : Sphere Point, (u : Point) ∈ c ∧ (v : Point) ∈ c ∧ EmptyCircle S c) ↔
      ∃ G : Face S, Supported G ∧ u ∈ corners G ∧ v ∈ corners G := by
  constructor
  · rintro ⟨c, hu, hv, hc⟩
    have hm : midpoint ℝ (u : Point) (v : Point) ∈ convexHull ℝ (S : Set Point) :=
      segment_subset_convexHull u.property v.property (midpoint_mem_segment ..)
    obtain ⟨G, H, hg⟩ := (mem_convexHull_iff_exists_supported hS hcard).mp hm
    exact ⟨G, H, (H.midpoint_mem_hull_iff hc hu hv).mp hg⟩
  · rintro ⟨G, H, hu, hv⟩
    exact ⟨_, H.mem_circumcircle_iff.mpr hu, H.mem_circumcircle_iff.mpr hv, H.emptyCircle⟩

end DelaunayDirect.LowerGP.LiftMinimum
