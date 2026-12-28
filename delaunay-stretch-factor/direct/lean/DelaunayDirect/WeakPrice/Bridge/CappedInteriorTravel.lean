module

public import DelaunayDirect.WeakPrice.Bridge.CappedWalls

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Polygon

namespace Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι}
  {x y z : P.vertices → ℝ} {γ : Path x y} {η : Path y z}

theorem mapsTo_interiorRegion_symm (hγ : Set.MapsTo γ (Set.Ioo 0 1) P.interiorRegion) :
    Set.MapsTo γ.symm (Set.Ioo 0 1) P.interiorRegion := by
  intro t ht
  exact hγ (show unitInterval.symm t ∈ Set.Ioo 0 1 from
    ⟨by simpa using unitInterval.strictAnti_symm ht.2,
     by simpa using unitInterval.strictAnti_symm ht.1⟩)

theorem mapsTo_interiorRegion_trans (hγ : Set.MapsTo γ (Set.Ioo 0 1) P.interiorRegion)
    (hη : Set.MapsTo η (Set.Ioo 0 1) P.interiorRegion) (hy : y ∈ P.interiorRegion) :
    Set.MapsTo (γ.trans η) (Set.Ioo 0 1) P.interiorRegion := by
  have hleft : Set.MapsTo γ (Set.Ioc 0 1) P.interiorRegion := by
    intro s hs
    rcases hs.2.lt_or_eq with h | rfl
    · exact hγ ⟨hs.1, h⟩
    · rwa [γ.target]
  intro t ht
  rw [Path.trans_apply]
  split
  · apply hleft
    exact ⟨mul_pos zero_lt_two (unitInterval.coe_pos.mpr ht.1), unitInterval.le_one'⟩
  · apply hη
    change (0 : ℝ) < 2 * t - 1 ∧ 2 * (t : ℝ) - 1 < 1
    constructor <;> linarith [unitInterval.coe_lt_one.mpr ht.2]

theorem range_subset_realization_of_mapsTo_interiorRegion
    (hγ : Set.MapsTo γ (Set.Ioo 0 1) P.interiorRegion) : Set.range γ ⊆ P.realization := by
  have hc := hγ.closure γ.continuous
  rw [closure_Ioo zero_ne_one, ← unitInterval.univ_eq_Icc, closure_interiorRegion] at hc
  exact Set.range_subset_iff.mpr fun t => hc (Set.mem_univ t)

namespace RealizesMarks

variable {X M : Type} [DecidableEq X] {P : Polygon X} {Z : P.vertices → Point}
  {A : Faces M} {v : X → M} {φ : M → P.vertices → ℝ} {wall : M → M → Prop}
  {p q : M} {D : ℝ}

theorem route_mem_developedPathLengths (hφ : P.RealizesMarks Z A v φ)
    (r : A.Route wall p q D) :
    ENNReal.ofReal D ∈ developedPathLengths Z (φ p) (φ q) := by
  apply r.mem_developedPathLengths _ _ hφ.mem
  intro a b d h
  obtain ⟨⟨f, ha, hb⟩, he⟩ := hφ.leg h
  refine ⟨Path.segment _ _, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, Path.range_segment]
    exact ((P.convex_simplex _).segment_subset ha hb).trans (face_subset_realization f)
  · rw [developedPathLength_segment, edist_dist, he]

theorem exists_interiorPath_or_refl (hφ : P.RealizesMarks Z A v φ)
    (r : A.Route wall p q D)
    (leg : ∀ ⦃a b d⦄, A.leg a b d → ¬ wall a b →
      openSegment ℝ (φ a) (φ b) ⊆ P.interiorRegion)
    (junction : ∀ ⦃a⦄, ¬ wall a a → φ a ∈ P.interiorRegion) :
    (p = q ∧ D = 0) ∨ ∃ γ : Path (φ p) (φ q),
      Set.MapsTo γ (Set.Ioo 0 1) P.interiorRegion ∧
      developedPathLength Z γ = ENNReal.ofReal D := by
  induction r with
  | refl => exact .inl ⟨rfl, rfl⟩
  | single h hc =>
    refine .inr ⟨Path.segment _ _, ?_, ?_⟩
    · rw [Set.mapsTo_iff_image_subset, image_segment_Ioo]
      exact leg h hc
    · rw [developedPathLength_segment, edist_dist, (hφ.leg h).2]
  | symm _ ih =>
    rcases ih with ⟨he, hd⟩ | ⟨γ, hγ, he⟩
    · exact .inl ⟨he.symm, hd⟩
    · exact .inr ⟨γ.symm, mapsTo_interiorRegion_symm hγ, (developedPathLength_symm ..).trans he⟩
  | join r s hc ih ik =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨γ, hγ, he⟩
    · rw [zero_add]
      exact ik
    rcases ik with ⟨rfl, rfl⟩ | ⟨η, hη, hf⟩
    · rw [add_zero]
      exact .inr ⟨γ, hγ, he⟩
    refine .inr ⟨γ.trans η, mapsTo_interiorRegion_trans hγ hη (junction hc), ?_⟩
    rw [developedPathLength_trans, he, hf,
      ENNReal.ofReal_add (Faces.travel_nonneg r.travel) (Faces.travel_nonneg s.travel)]

end RealizesMarks

end Polygon

theorem FanCap.exists_travel_attachFaces {b : ℕ} (F : FanCap b) {M : Type}
    (base : unitInterval → M) {A : Faces M} (h : ∀ a c, ∃ d, A.Travel a c d)
    (p q : F.WithMarks M) : ∃ D, (F.attachFaces base A).Travel p q D := by
  have reach (a : F.WithMarks M) :
      ∃ d, (F.attachFaces base A).Travel (.inl (base 0)) a d := by
    rcases a with x | ⟨i, z⟩
    · obtain ⟨d, r⟩ := h (base 0) x
      exact ⟨d, r.map Sum.inl (fun _ _ _ he => FanCap.Leg.old he) (fun _ _ hf => hf)⟩
    · let w : unitInterval := ⟨z.val, z.property.1.le, z.property.2⟩
      have hw : F.spokeMark base i w = .inr (i, z) :=
        dite_eq_left ⟨i.isLt, z.property.1⟩
      have h₀ : F.spokeMark base i 0 = .inl (base 0) := by simp [FanCap.spokeMark]
      rw [← hw, ← h₀]
      exact ⟨_, Faces.travel_single (FanCap.Leg.fan i i (.inl rfl) (by omega) 0 w)⟩
  obtain ⟨_, hp⟩ := reach p
  obtain ⟨_, hq⟩ := reach q
  exact ⟨_, hp.symm.join hq id⟩

namespace Core

variable {b n : ℕ}

theorem exists_travel_marks (C : Core b n) (p q : Mark n) : ∃ D, C.faces.Travel p q D := by
  obtain ⟨i, z, rfl⟩ := C.exists_mark p
  obtain ⟨j, w, rfl⟩ := C.exists_mark q
  obtain ⟨_, h⟩ := C.exists_travel (C.endpoint i false) (C.endpoint j false)
  rw [← C.mark_zero i, ← C.mark_zero j] at h
  exact ⟨_, ((C.travel_along i z 0).join h id).join (C.travel_along j 0 w) id⟩

variable (C : Core b (n + 1)) {p q : C.CappedMark} {D : ℝ}

theorem exists_cappedTravel (p q : C.CappedMark) : ∃ D, C.cappedFaces.Travel p q D :=
  C.finalCap.exists_travel_attachFaces C.finalMark
    (C.initialCap.exists_travel_attachFaces (C.mark 0) C.exists_travel_marks) p q

theorem intrinsicDist_le_cappedRoute {wall : C.CappedMark → C.CappedMark → Prop}
    (r : C.cappedFaces.Route wall p q D) :
    intrinsicDist C.cappedPlacement (C.cappedPolygonMark p) (C.cappedPolygonMark q) ≤ D :=
  (ENNReal.ofReal_le_ofReal_iff (Faces.travel_nonneg r.travel)).mp
    ((isLeast_ofReal_intrinsicDist _ (C.cappedPolygonMark_mem_realization p)
      (C.cappedPolygonMark_mem_realization q)).2
        (C.cappedPolygon_realizesMarks.route_mem_developedPathLengths r))

theorem intrinsicDist_le_capped_d_I (p q : C.CappedMark) :
    intrinsicDist C.cappedPlacement (C.cappedPolygonMark p) (C.cappedPolygonMark q) ≤
      C.cappedFaces.d_I p q :=
  le_csInf (C.exists_cappedTravel p q) fun _ r => C.intrinsicDist_le_cappedRoute r

theorem intrinsicDist_le_cappedDistance (x y : C.CappedVertex) :
    intrinsicDist C.cappedPlacement (C.cappedPolygon.vertex (C.cappedPolygonVertex x))
      (C.cappedPolygon.vertex (C.cappedPolygonVertex y)) ≤ C.cappedDistance x y := by
  simpa only [cappedDistance, cappedPolygonMark_cappedMark] using
    C.intrinsicDist_le_capped_d_I (C.cappedMark x) (C.cappedMark y)

theorem exists_path_of_cappedRoute (r : C.cappedFaces.Route C.cappedWall p q D) :
    ∃ γ : Path (C.cappedPolygonMark p) (C.cappedPolygonMark q),
      Set.range γ ⊆ C.cappedPolygon.realization ∧
      developedPathLength C.cappedPlacement γ = ENNReal.ofReal D ∧
      (0 < D → Set.MapsTo γ (Set.Ioo 0 1) C.cappedPolygon.interiorRegion) := by
  rcases C.cappedPolygon_realizesMarks.exists_interiorPath_or_refl r
      (fun _ _ _ => C.openSegment_cappedPolygonMark_subset_interiorRegion)
      (fun _ => C.cappedPolygonMark_mem_interiorRegion_of_not_cappedWall) with
    ⟨rfl, rfl⟩ | ⟨γ, hγ, he⟩
  · refine ⟨Path.refl _, ?_, by simp, fun h => (lt_irrefl _ h).elim⟩
    rintro _ ⟨t, rfl⟩
    exact C.cappedPolygonMark_mem_realization _
  · exact ⟨γ, range_subset_realization_of_mapsTo_interiorRegion hγ, he, fun _ => hγ⟩

theorem exists_interiorPath_of_cappedInteriorLift {x y : C.CappedVertex}
    (h : C.CappedInteriorLift x y D) :
    ∃ γ : Path (C.cappedPolygon.vertex (C.cappedPolygonVertex x))
        (C.cappedPolygon.vertex (C.cappedPolygonVertex y)),
      Set.range γ ⊆ C.cappedPolygon.realization ∧
      developedPathLength C.cappedPlacement γ = ENNReal.ofReal D ∧
      Set.MapsTo γ (Set.Ioo 0 1) C.cappedPolygon.interiorRegion := by
  have hd := (intrinsicDist_pos_iff C.cappedPolygon_legalPlacement.nondegenerate
    (vertex_mem_realization _) (vertex_mem_realization _)).mpr
      (C.cappedPolygon.vertex_injective.ne (C.cappedPolygonVertex.injective.ne h.1))
  have hD : 0 < D := hd.trans_le ((C.intrinsicDist_le_cappedDistance x y).trans_eq h.2.1)
  have hr := C.exists_path_of_cappedRoute h.2.2
  rw [cappedPolygonMark_cappedMark, cappedPolygonMark_cappedMark] at hr
  obtain ⟨γ, hγ, he, hi⟩ := hr
  exact ⟨γ, hγ, he, hi hD⟩

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
