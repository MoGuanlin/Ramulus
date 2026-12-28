module

public import DelaunayDirect.LowerGP.HullLift
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set Filter Topology

private theorem le_left_of_local_affine_lower {g : ℝ → ℝ} {a b x : ℝ}
    (hc : ContinuousOn g (Icc a b)) (he : g b ≤ g a)
    (hl : ∀ t ∈ Ioo a b, ∃ m : ℝ, ∀ᶠ u in 𝓝 t, g t + (u - t) * m ≤ g u)
    (hx : x ∈ Icc a b) : g x ≤ g a := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hc
  have hcomp : IsCompact (Icc a b ∩ g ⁻¹' {g s}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ⟨ht, htval⟩, hlast⟩ := hcomp.exists_isGreatest ⟨s, hs, rfl⟩
  change g t = g s at htval
  have hup {u : ℝ} (hu : u ∈ Icc a b) : g u ≤ g t :=
    (isMaxOn_iff.mp hmax u hu).trans_eq htval.symm
  by_contra! h
  have hat := h.trans_le (hup hx)
  have ht' : t ∈ Ioo a b := ⟨ht.1.lt_of_ne (ne_of_apply_ne g hat.ne),
    ht.2.lt_of_ne (ne_of_apply_ne g (he.trans_lt hat).ne')⟩
  obtain ⟨m, hm⟩ := hl t ht'
  have hn := (eventually_mem_set.mpr (Icc_mem_nhds ht'.1 ht'.2)).and hm
  obtain ⟨u, hut, hu, hlu⟩ := hn.exists_lt
  have hm₀ := nonneg_of_mul_nonpos_right
    ((add_le_iff_nonpos_right _).mp (hlu.trans (hup hu))) (sub_neg.mpr hut)
  obtain ⟨v, htv, hv, hlv⟩ := hn.exists_gt
  have htv' : g t ≤ g v :=
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr htv.le) hm₀)).trans hlv
  exact htv.not_ge (hlast ⟨hv, ((hup hv).antisymm htv').trans htval⟩)

theorem convexOn_Icc_of_local_affine_lower {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hl : ∀ t ∈ Ioo a b, ∃ m : ℝ, ∀ᶠ u in 𝓝 t, f t + (u - t) * m ≤ f u) :
    ConvexOn ℝ (Icc a b) f := by
  apply convexOn_of_slope_mono_adjacent (convex_Icc ..)
  intro x y z hx hz hxy hyz
  let g (u : ℝ) := (z - x) * f u - (f z - f x) * u
  have hg : ContinuousOn g (Icc x z) :=
    ((hc.mono (Icc_subset_Icc hx.1 hz.2)).const_mul _).sub (continuousOn_id.const_mul _)
  have he : g z = g x := by
    unfold g
    ring
  have hloc (t : ℝ) (ht : t ∈ Ioo x z) :
      ∃ m : ℝ, ∀ᶠ u in 𝓝 t, g t + (u - t) * m ≤ g u := by
    obtain ⟨m, hm⟩ := hl t (Ioo_subset_Ioo hx.1 hz.2 ht)
    refine ⟨(z - x) * m - (f z - f x), ?_⟩
    filter_upwards [hm] with u hu
    unfold g
    linear_combination mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (hxy.trans hyz).le)
  have h := le_left_of_local_affine_lower hg he.le hloc ⟨hxy.le, hyz.le⟩
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  unfold g at h
  linear_combination h

theorem Face.heightPlane_lineMap_shift (G : Face Site) (x y : Point) (t u : ℝ) :
    G.heightPlane (AffineMap.lineMap x y u) = G.heightPlane (AffineMap.lineMap x y t) +
      (u - t) * G.heightPlane.contLinear (y - x) := by
  rw [G.heightPlane_lineMap, G.heightPlane_lineMap, ← vsub_eq_sub y x,
    ContinuousAffineMap.contLinear_apply_vsub, vsub_eq_sub]
  ring

namespace RhombusSort

variable {n : ℕ} {S : CoreStrip n} {D : RhombusSort S} {x y : Point} {t : ℝ}

namespace Sorted

variable {h : ℝ} {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w) {i : Fin D.faces.length}

include H

theorem continuousOn_hullLift_lineMap (hx : x ∈ boundaryHull D.site D.boundary)
    (hy : y ∈ boundaryHull D.site D.boundary) :
    ContinuousOn (D.hullLift ∘ AffineMap.lineMap x y) (Icc (0 : ℝ) 1) :=
  H.continuousOn_hullLift.comp AffineMap.lineMap_continuous.continuousOn
    ((convex_boundaryHull ..).mapsTo_lineMap hx hy)

theorem hullLift_slope_of_mem_face {a b : ℝ} (hab : a ≠ b)
    (ha : AffineMap.lineMap x y a ∈ ((D.faces.get i).map D.site).hull)
    (hb : AffineMap.lineMap x y b ∈ ((D.faces.get i).map D.site).hull) :
    (D.hullLift (AffineMap.lineMap x y b) - D.hullLift (AffineMap.lineMap x y a)) / (b - a) =
      ((D.faces.get i).map D.site).heightPlane.contLinear (y - x) := by
  rw [H.hullLift_eqOn_face i hb, H.hullLift_eqOn_face i ha,
    Face.heightPlane_lineMap_shift _ x y a b, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hab.symm)]

theorem hullLift_lineMap_local_lower (hx : x ∈ boundaryHull D.site D.boundary)
    (hy : y ∈ boundaryHull D.site D.boundary) (ht : t ∈ Ioo 0 1)
    (hs : AffineMap.lineMap x y t ∉ D.sitePoints)
    (hi : AffineMap.lineMap x y t ∈ ((D.faces.get i).map D.site).hull) :
    ∀ᶠ u in 𝓝 t, D.hullLift (AffineMap.lineMap x y t) +
      (u - t) * ((D.faces.get i).map D.site).heightPlane.contLinear (y - x) ≤
        D.hullLift (AffineMap.lineMap x y u) := by
  obtain ⟨j, _, heq⟩ := H.exists_hullLift_eventuallyEq_max hi hs
  have hlim : Tendsto (AffineMap.lineMap x y) (𝓝 t)
      (𝓝[boundaryHull D.site D.boundary] (AffineMap.lineMap x y t)) := by
    rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)]
    exact AffineMap.lineMap_continuous.continuousWithinAt.tendsto_nhdsWithin
      ((convex_boundaryHull ..).mapsTo_lineMap hx hy)
  filter_upwards [heq.comp_tendsto hlim] with u hu
  simp only [Function.comp_apply] at hu
  rw [hu, H.hullLift_eqOn_face i hi, ← Face.heightPlane_lineMap_shift]
  exact le_max_left ..

theorem convexOn_hullLift_lineMap_of_disjoint (hx : x ∈ boundaryHull D.site D.boundary)
    (hy : y ∈ boundaryHull D.site D.boundary)
    (hoff : Disjoint (openSegment ℝ x y) (D.sitePoints : Set Point)) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (D.hullLift ∘ AffineMap.lineMap x y) := by
  apply convexOn_Icc_of_local_affine_lower (H.continuousOn_hullLift_lineMap hx hy)
  intro t ht
  have hm := (convex_boundaryHull ..).lineMap_mem hx hy (mem_Icc_of_Ioo ht)
  obtain ⟨i, hi⟩ := H.mem_boundaryHull_iff_exists_face_index.mp hm
  exact ⟨_, H.hullLift_lineMap_local_lower hx hy ht
    (Set.disjoint_left.mp hoff (lineMap_mem_openSegment ℝ x y ht)) hi⟩

theorem hullLift_lineMap_le_of_disjoint (hx : x ∈ boundaryHull D.site D.boundary)
    (hy : y ∈ boundaryHull D.site D.boundary)
    (hoff : Disjoint (openSegment ℝ x y) (D.sitePoints : Set Point)) (ht : t ∈ Icc 0 1) :
    D.hullLift (AffineMap.lineMap x y t) ≤ (1 - t) * D.hullLift x + t * D.hullLift y := by
  have hc := H.convexOn_hullLift_lineMap_of_disjoint hx hy hoff
  simpa only [Function.comp_apply, smul_eq_mul, mul_zero, mul_one, zero_add,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
    hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
