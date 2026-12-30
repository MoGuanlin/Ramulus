module

public import DelaunayDirect.LowerGP.LiftCoverage

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.LiftMinimum

open Set

variable {S : Finset Point} {x : Point} {b : S → ℝ} {T : Finset S}
  {f : Point →ᴬ[ℝ] ℝ} {G F : Face S}

theorem mem_convexHull_image_iff_exists_feasible :
    x ∈ convexHull ℝ (Subtype.val '' (T : Set S)) ↔
      ∃ b ∈ feasible S x, positiveSites b ⊆ T := by
  constructor
  · rw [← Finset.coe_image]
    intro hx
    obtain ⟨w, hw, hs, hp⟩ := Finset.mem_convexHull'.mp hx
    rw [Finset.sum_image Subtype.val_injective.injOn] at hs hp
    refine ⟨fun v => if v ∈ T then w v else 0, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v
      dsimp only
      split
      · exact hw _ (Finset.mem_image_of_mem _ ‹v ∈ T›)
      · exact le_rfl
    · rwa [Fintype.sum_ite_mem]
    · simpa only [ite_smul, zero_smul, Fintype.sum_ite_mem] using hp
    · intro v hv
      by_contra hn
      simp [hn] at hv
  · rintro ⟨b, hb, hT⟩
    exact mem_convexHull_of_positiveSites hb fun v hv => ⟨v, hT hv, rfl⟩

theorem cost_sub_affine_eq_sum (hb : b ∈ feasible S x) (f : Point →ᴬ[ℝ] ℝ) :
    cost b - f x = ∑ v ∈ positiveSites b, b v * (‖(v : Point)‖ ^ 2 - f v) := by
  have he : f x = ∑ v ∈ positiveSites b, b v * f v := by
    simpa only [Finset.affineCombination_eq_linear_combination _ _ _ (sum_positiveSites hb),
      Function.comp_apply, ContinuousAffineMap.coe_toAffineMap, smul_eq_mul,
      barycenter_positiveSites hb] using
      (positiveSites b).map_affineCombination (fun v => (v : Point)) b (sum_positiveSites hb)
        f.toAffineMap
  simp only [cost_eq_sum_positiveSites hb, he, mul_sub, Finset.sum_sub_distrib]

theorem affine_le_cost (hb : b ∈ feasible S x) (hf : ∀ v : S, f v ≤ ‖(v : Point)‖ ^ 2) :
    f x ≤ cost b := by
  rw [← sub_nonneg, cost_sub_affine_eq_sum hb]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hb.1 v) (sub_nonneg.mpr (hf v))

theorem cost_eq_affine_iff (hb : b ∈ feasible S x) (hf : ∀ v : S, f v ≤ ‖(v : Point)‖ ^ 2) :
    cost b = f x ↔ ∀ v ∈ positiveSites b, f v = ‖(v : Point)‖ ^ 2 := by
  rw [← sub_eq_zero, cost_sub_affine_eq_sum hb,
    Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (hb.1 v) (sub_nonneg.mpr (hf v))]
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  rw [mul_eq_zero, or_iff_right (mem_positiveSites.mp hv).ne', sub_eq_zero, eq_comm]

theorem affine_le_height (hx : x ∈ convexHull ℝ (S : Set Point))
    (hf : ∀ v : S, f v ≤ ‖(v : Point)‖ ^ 2) : f x ≤ height S x :=
  (affine_le_cost (weights_mem_feasible hx) hf).trans_eq (cost_weights hx)

theorem mem_minimizers_of_affine_eq (hb : b ∈ feasible S x)
    (hf : ∀ v : S, f v ≤ ‖(v : Point)‖ ^ 2)
    (he : ∀ v ∈ positiveSites b, f v = ‖(v : Point)‖ ^ 2) : b ∈ minimizers S x := by
  refine mem_minimizers_iff.mpr ⟨hb, isMinOn_iff.mpr fun _ hc => ?_⟩
  exact ((cost_eq_affine_iff hb hf).mpr he).trans_le (affine_le_cost hc hf)

namespace Supported

variable (H : Supported G)
include H

theorem cost_eq_heightPlane_iff (hb : b ∈ feasible S x) :
    cost b = (G.map site).heightPlane x ↔ positiveSites b ⊆ corners G := by
  rw [cost_eq_affine_iff hb H.heightPlane_le_norm_sq]
  simp only [H.heightPlane_eq_norm_sq_iff, Finset.subset_iff]

theorem heightPlane_le_height (hx : x ∈ convexHull ℝ (S : Set Point)) :
    (G.map site).heightPlane x ≤ height S x :=
  affine_le_height hx H.heightPlane_le_norm_sq

theorem height_eqOn_hull : EqOn (height S) (G.map site).heightPlane (G.map site).hull := by
  intro x hx
  refine le_antisymm ?_ (H.heightPlane_le_height (hull_subset_convexHull G hx))
  rw [hull_eq_convexHull_corners, mem_convexHull_image_iff_exists_feasible] at hx
  obtain ⟨b, hb, hs⟩ := hx
  exact (height_le_cost hb).trans_eq ((H.cost_eq_heightPlane_iff hb).mpr hs)

theorem mem_minimizers_iff_of_mem_hull (hx : x ∈ (G.map site).hull) (hb : b ∈ feasible S x) :
    b ∈ minimizers S x ↔ positiveSites b ⊆ corners G := by
  rw [minimizers, mem_ofPred_eq, and_iff_right hb, H.height_eqOn_hull hx,
    H.cost_eq_heightPlane_iff hb]

theorem mem_hull_iff_of_mem_minimizers (hb : b ∈ minimizers S x) :
    x ∈ (G.map site).hull ↔ positiveSites b ⊆ corners G :=
  ⟨fun hx => (H.mem_minimizers_iff_of_mem_hull hx hb.1).mp hb,
    mem_hull_of_positiveSites_subset hb.1⟩

theorem height_eq_heightPlane_iff (hx : x ∈ convexHull ℝ (S : Set Point)) :
    height S x = (G.map site).heightPlane x ↔ x ∈ (G.map site).hull := by
  rw [← cost_weights hx, H.cost_eq_heightPlane_iff (weights_mem_feasible hx),
    H.mem_hull_iff_of_mem_minimizers (weights_mem_minimizers hx)]

theorem convexHull_inter_hull (hf : ∀ v : S, f v ≤ ‖(v : Point)‖ ^ 2)
    (hT : ∀ v ∈ T, f v = ‖(v : Point)‖ ^ 2) :
    convexHull ℝ (Subtype.val '' (T : Set S)) ∩ (G.map site).hull =
      convexHull ℝ (Subtype.val '' (↑(T ∩ corners G) : Set S)) := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hg⟩
    obtain ⟨b, hb, hs⟩ := mem_convexHull_image_iff_exists_feasible.mp hx
    have hm := mem_minimizers_of_affine_eq hb hf fun v hv => hT v (hs hv)
    exact mem_convexHull_image_iff_exists_feasible.mpr
      ⟨b, hb, Finset.subset_inter hs ((H.mem_hull_iff_of_mem_minimizers hm).mp hg)⟩
  · rw [hull_eq_convexHull_corners, Finset.coe_inter]
    exact subset_inter (convexHull_mono (image_mono inter_subset_left))
      (convexHull_mono (image_mono inter_subset_right))

end Supported

end DelaunayDirect.LowerGP.LiftMinimum
