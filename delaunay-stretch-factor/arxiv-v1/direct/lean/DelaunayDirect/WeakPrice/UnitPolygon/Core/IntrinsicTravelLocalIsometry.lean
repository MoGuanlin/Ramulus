module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelTopology
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonInterior

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open scoped unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {x y z : P.vertices → ℝ} {r s : ℝ} {U : Set (P.vertices → ℝ)}

def LiftsSegments (X : P.vertices → Point) (U : Set (P.vertices → ℝ)) : Prop :=
  ∀ ⦃y⦄, y ∈ U → ∀ ⦃z⦄, z ∈ U → ∃ γ : Path y z, Set.range γ ⊆ U ∧
    γ.map (P.develop X).continuous = Path.segment (P.develop X y) (P.develop X z)

theorem liftsSegments_of_convex {S : Set Point} (hs : Convex ℝ S)
    (hb : Set.BijOn (P.develop X) U S) {δ : S → P.vertices → ℝ} (hc : Continuous δ)
    (hδ : ∀ Z, δ Z ∈ U ∧ P.develop X (δ Z) = Z.val) : LiftsSegments X U := by
  intro y hy z hz
  let p := Path.segment (P.develop X y) (P.develop X z)
  have hm : ∀ t, p t ∈ S := by
    rw [← Set.range_subset_iff, Path.range_segment]
    exact hs.segment_subset (hb.mapsTo hy) (hb.mapsTo hz)
  let q : I → S := fun t => ⟨p t, hm t⟩
  have hq : Continuous q := p.continuous.subtype_mk hm
  have he (t : I) : P.develop X (δ (q t)) = p t := (hδ (q t)).2
  have h₀ := hb.injOn (hδ (q 0)).1 hy ((he 0).trans p.source)
  have h₁ := hb.injOn (hδ (q 1)).1 hz ((he 1).trans p.target)
  exact ⟨⟨⟨δ ∘ q, hc.comp hq⟩, h₀, h₁⟩, Set.range_subset_iff.mpr fun t => (hδ (q t)).1,
    Path.ext (funext he)⟩

theorem LiftsSegments.dist_eq (hl : LiftsSegments X U) (hu : U ⊆ P.realization)
    (hy : y ∈ U) (hz : z ∈ U) :
    intrinsicDist X y z = dist (P.develop X y) (P.develop X z) := by
  obtain ⟨γ, hγ, he⟩ := hl hy hz
  exact intrinsicDist_eq_dist_of_straight_lift γ (hγ.trans hu) he

theorem develop_image_range_of_straight_lift {γ : Path y z}
    (he : γ.map (P.develop X).continuous = Path.segment (P.develop X y) (P.develop X z)) :
    P.develop X '' Set.range γ = segment ℝ (P.develop X y) (P.develop X z) := by
  rw [← Set.range_comp, ← Path.map_coe γ (P.develop X).continuous, he, Path.range_segment]

structure IsInteriorDisk (X : P.vertices → Point) (x : P.vertices → ℝ) (r : ℝ) : Prop where
  center_mem : x ∈ intrinsicBall X x r
  subset_interior : intrinsicBall X x r ⊆ P.interiorRegion
  bijOn : Set.BijOn (P.develop X) (intrinsicBall X x r) (Metric.ball (P.develop X x) r)
  exists_straight_lift : LiftsSegments X (intrinsicBall X x r)

theorem IsInteriorDisk.dist_eq (h : IsInteriorDisk X x r)
    (hy : y ∈ intrinsicBall X x r) (hz : z ∈ intrinsicBall X x r) :
    intrinsicDist X y z = dist (P.develop X y) (P.develop X z) :=
  h.exists_straight_lift.dist_eq (fun _ hw => hw.1) hy hz

private theorem isInteriorDisk_of_subset (hx : x ∈ U) (hi : U ⊆ P.interiorRegion)
    (hb : Set.BijOn (P.develop X) U (Metric.ball (P.develop X x) r))
    (hl : LiftsSegments X U) (hs : 0 < s) (hsr : s ≤ r) (hu : intrinsicBall X x s ⊆ U) :
    IsInteriorDisk X x s := by
  have hx' := (hi hx).1
  have hm := mapsTo_develop_intrinsicBall X hx' s
  have hreal := hi.trans P.interiorRegion_subset_realization
  have hmem {w} (hw : w ∈ U) (hw' : P.develop X w ∈ Metric.ball (P.develop X x) s) :
      w ∈ intrinsicBall X x s :=
    ⟨hreal hw, (hl.dist_eq hreal hw hx).trans_lt (Metric.mem_ball.mp hw')⟩
  refine ⟨mem_intrinsicBall_self X hx' hs, hu.trans hi, ⟨hm, hb.injOn.mono hu, ?_⟩, ?_⟩
  · intro Z hZ
    obtain ⟨w, hw, rfl⟩ := hb.surjOn (Metric.ball_subset_ball hsr hZ)
    exact ⟨w, hmem hw hZ, rfl⟩
  · intro y hy z hz
    obtain ⟨γ, hγ, he⟩ := hl (hu hy) (hu hz)
    have hseg := (convex_ball _ _).segment_subset (hm hy) (hm hz)
    rw [← develop_image_range_of_straight_lift he] at hseg
    exact ⟨γ, fun _ ha => hmem (hγ ha) (hseg (Set.mem_image_of_mem _ ha)), he⟩

theorem exists_intrinsicBall_isometry (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
    (hx : x ∈ P.interiorRegion) : ∃ r > 0, IsInteriorDisk X x r := by
  obtain ⟨U, hU, hi, r, hr, hb, δ, ⟨hc, _, hδ⟩, _⟩ := exists_ball_lift_interiorRegion hX ho hx
  obtain ⟨s, hs, hu⟩ := (mem_nhdsWithin_realization_iff_intrinsicBall hX hx.1).mp hU
  have hl := liftsSegments_of_convex (convex_ball _ _) hb hc hδ
  have hpos := lt_min hr hs
  exact ⟨min r s, hpos, isInteriorDisk_of_subset (mem_of_mem_nhdsWithin hx.1 hU) hi hb hl
    hpos (min_le_left _ _) ((intrinsicBall_mono (min_le_right _ _)).trans hu)⟩

theorem exists_intrinsicBall_dist_eq_of_notMem_range_vertex (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (hx : x ∈ P.realization) (hv : x ∉ Set.range P.vertex) :
    ∃ r > 0, ∀ y ∈ intrinsicBall X x r, ∀ z ∈ intrinsicBall X x r,
      intrinsicDist X y z = dist (P.develop X y) (P.develop X z) := by
  by_cases hb : x ∈ P.boundaryRegion
  · obtain ⟨e, ⟨he, hm⟩, _⟩ := (mem_boundaryRegion_iff.mp hb).resolve_left hv
    obtain ⟨r, hr, hs⟩ := (mem_nhdsWithin_realization_iff_intrinsicBall hX hx).mp
      (boundaryFace_mem_nhdsWithin he hm)
    exact ⟨r, hr, fun _ hy _ hz => intrinsicDist_eq_dist_of_mem_face X (hs hy) (hs hz)⟩
  · obtain ⟨r, hr, h⟩ := exists_intrinsicBall_isometry hX ho ⟨hx, hb⟩
    exact ⟨r, hr, fun _ hy _ hz => h.dist_eq hy hz⟩

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
