module

public import DelaunayDirect.LowerGP.SegmentLift
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.LeftRight

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set Filter Topology
open AffineMap (lineMap)

variable {C s : Set Point} {x y z : Point}

theorem exists_mem_interior_orient_ne (hi : (interior C).Nonempty) (hne : x ≠ y) :
    ∃ z ∈ interior C, orient x y z ≠ 0 := by
  obtain ⟨p, hp⟩ := hi
  by_cases he : orient x y p = 0
  · obtain ⟨v, _, hv⟩ := RayCrossing.exists_transverse (finite_singleton (y - x))
    have hd := hv _ (mem_singleton _) (sub_ne_zero.mpr hne.symm)
    have hc : Continuous (fun r : ℝ => p + r • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨r, hr, hm⟩ := (hc.tendsto' 0 p (by simp)).eventually_mem
      (isOpen_interior.mem_nhds hp) |>.exists_gt
    refine ⟨_, hm, ?_⟩
    rw [RayCrossing.orient_ray, he, zero_add]
    exact mul_ne_zero hr.ne' hd
  exact ⟨p, hp, he⟩

theorem lineMap_towards_lineMap (x y z : Point) (t r : ℝ) :
    lineMap (lineMap x y t) z r = lineMap (lineMap x z r) (lineMap y z r) t := by
  simpa only [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_one_sub] using
    (AffineMap.homothety z (1 - r)).apply_lineMap x y t

theorem orient_lineMap_towards (x y z : Point) (t r : ℝ) :
    orient x y (lineMap (lineMap x z r) (lineMap y z r) t) = r * orient x y z := by
  rw [← lineMap_towards_lineMap, orient_lineMap, orient_lineMap,
    orient_eq_zero_of_mem_segment (left_mem_segment ℝ x y),
    orient_eq_zero_of_mem_segment (right_mem_segment ℝ x y)]
  simp

theorem eventually_lineMap_notMem_finite (hs : s.Finite) (hz : orient x y z ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ, lineMap (lineMap x z r) (lineMap y z r) t ∉ s := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have havoid : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ s, r * orient x y z ≠ orient x y p := by
    refine hs.eventually_all.mpr fun p _ => ?_
    rcases eq_or_ne (orient x y p) 0 with hp | hp
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [hp]
      exact mul_ne_zero (ne_of_gt hr) hz
    exact (ht.mul_const _).eventually_ne (by rw [zero_mul]; exact hp.symm)
  filter_upwards [havoid] with r hr t hmem
  exact hr _ hmem (orient_lineMap_towards x y z t r).symm

theorem exists_interior_segments_disjoint (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    (hs : s.Finite) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    ∃ z ∈ interior C, orient x y z ≠ 0 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      lineMap x z r ≠ lineMap y z r ∧
      segment ℝ (lineMap x z r) (lineMap y z r) ⊆ interior C ∧
      Disjoint (segment ℝ (lineMap x z r) (lineMap y z r)) s := by
  obtain ⟨z, hz, ho⟩ := exists_mem_interior_orient_ne hi hne
  refine ⟨z, hz, ho, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, eventually_lineMap_notMem_finite hs ho]
    with r hr hoff
  refine ⟨?_, hc.interior.segment_subset
    (hc.openSegment_self_interior_subset_interior hx hz (lineMap_mem_openSegment ℝ _ _ hr))
    (hc.openSegment_self_interior_subset_interior hy hz (lineMap_mem_openSegment ℝ _ _ hr)), ?_⟩
  · simpa only [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_one_sub] using
      (AffineMap.homothety_injective z (sub_pos.mpr hr.2).ne').ne hne
  · rw [segment_eq_image_lineMap, Set.disjoint_left]
    rintro _ ⟨t, _, rfl⟩
    exact hoff t

private theorem tendsto_along_segment {f : Point → ℝ} (hc : Convex ℝ C)
    (hf : ContinuousOn f C) (hx : x ∈ C) (hz : z ∈ C) :
    Tendsto (fun r : ℝ => f (lineMap x z r)) (𝓝[>] 0) (𝓝 (f x)) := by
  have ht : Tendsto (lineMap x z) (𝓝[>] (0 : ℝ)) (𝓝[C] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (AffineMap.lineMap_continuous.tendsto' _ _ (AffineMap.lineMap_apply_zero x z)), ?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    exact hc.lineMap_mem hx hz ⟨hr.1.le, hr.2⟩
  exact (hf x hx).tendsto.comp ht

theorem convexOn_of_lineMap_le_off_finite {f : Point → ℝ} (hc : Convex ℝ C)
    (hi : (interior C).Nonempty) (hs : s.Finite) (hf : ContinuousOn f C)
    (hle : ∀ ⦃u v⦄, u ∈ interior C → v ∈ interior C → u ≠ v →
      Disjoint (segment ℝ u v) s → ∀ ⦃t : ℝ⦄, t ∈ Icc 0 1 →
        f (lineMap u v t) ≤ (1 - t) * f u + t * f v) :
    ConvexOn ℝ C f := by
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  rcases eq_or_ne x y with rfl | hne
  · rw [Convex.combo_self hab, Convex.combo_self hab]
  have he : 1 - b = a := sub_eq_iff_eq_add.mpr hab.symm
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, sub_nonneg.mp (by rwa [he])⟩
  rw [← he, ← AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  obtain ⟨z, hz, _, hseg⟩ := exists_interior_segments_disjoint hc hi hs hx hy hne
  have hlim {p : Point} (hp : p ∈ C) := tendsto_along_segment hc hf hp (interior_subset hz)
  refine le_of_tendsto_of_tendsto (hlim (hc.lineMap_mem hx hy ht))
    (((hlim hx).const_mul (1 - b)).add ((hlim hy).const_mul b)) ?_
  filter_upwards [hseg] with r hr
  rw [lineMap_towards_lineMap]
  exact hle (hr.2.1 (left_mem_segment ..)) (hr.2.1 (right_mem_segment ..)) hr.1 hr.2.2 ht

namespace RhombusSort.Sorted

variable {n : ℕ} {S : CoreStrip n} {D : RhombusSort S}
    {h : ℝ} {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem convexOn_hullLift : ConvexOn ℝ (boundaryHull D.site D.boundary) D.hullLift := by
  refine convexOn_of_lineMap_le_off_finite (convex_boundaryHull ..)
    H.interior_boundaryHull_nonempty D.sitePoints.finite_toSet H.continuousOn_hullLift ?_
  intro u v hu hv _ hoff t ht
  exact H.hullLift_lineMap_le_of_disjoint (interior_subset hu) (interior_subset hv)
    (hoff.mono_left (openSegment_subset_segment ℝ u v)) ht

theorem hullLift_lineMap_le (hx : x ∈ boundaryHull D.site D.boundary)
    (hy : y ∈ boundaryHull D.site D.boundary) {t : ℝ} (ht : t ∈ Icc 0 1) :
    D.hullLift (lineMap x y t) ≤ (1 - t) * D.hullLift x + t * D.hullLift y := by
  rw [AffineMap.lineMap_apply_module]
  exact H.convexOn_hullLift.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem convexOn_hullLift_lineMap (hx : x ∈ boundaryHull D.site D.boundary)
    (hy : y ∈ boundaryHull D.site D.boundary) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (D.hullLift ∘ lineMap x y) :=
  (H.convexOn_hullLift.comp_affineMap (lineMap x y)).subset
    ((convex_boundaryHull ..).mapsTo_lineMap hx hy) (convex_Icc ..)

theorem hullLift_slope_mono (hx : x ∈ boundaryHull D.site D.boundary)
    (hy : y ∈ boundaryHull D.site D.boundary) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hac : a ≤ c) (hbd : b ≤ d) (hcd : c < d) (hd : d ≤ 1) :
    (D.hullLift (lineMap x y b) - D.hullLift (lineMap x y a)) / (b - a) ≤
      (D.hullLift (lineMap x y d) - D.hullLift (lineMap x y c)) / (d - c) := by
  have hf := H.convexOn_hullLift_lineMap hx hy
  have had := hab.trans_le hbd
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha, had.le.trans hd⟩
  have hd' : d ∈ Icc (0 : ℝ) 1 := ⟨ha.trans had.le, hd⟩
  refine (hf.secant_mono ha' ⟨ha.trans hab.le, hbd.trans hd⟩ hd' hab.ne' had.ne' hbd).trans ?_
  rcases hac.eq_or_lt with rfl | hac
  · exact le_rfl
  exact hf.secant_mono_aux3 ha' hd' hac hcd

end RhombusSort.Sorted

end DelaunayDirect.LowerGP
