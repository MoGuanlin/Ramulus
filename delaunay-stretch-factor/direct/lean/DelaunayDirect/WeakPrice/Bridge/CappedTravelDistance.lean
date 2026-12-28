module

public import DelaunayDirect.WeakPrice.Bridge.FanFaceTravel

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Polygon

theorem Faces.travel_sum {M : Type} {A : Faces M} {k : ℕ}
    (m : Fin (k + 1) → M) (d : Fin k → ℝ)
    (step : ∀ i, A.Travel (m i.castSucc) (m i.succ) (d i)) :
    A.Travel (m 0) (m (Fin.last k)) (∑ i, d i) := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact .refl _
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    exact (step 0).join (ih (Fin.tail m) (Fin.tail d) fun i => step i.succ) id

namespace Core

variable {b n : ℕ} (C : Core b (n + 1))

theorem cappedTravel_of_facewiseSteps {k : ℕ} {m : Fin (k + 2) → C.CappedMark}
    (ha : FacewiseSteps (C.cappedPolygonMark ∘ m)) :
    C.cappedFaces.Travel (m 0) (m (Fin.last (k + 1)))
      (developedLength C.cappedPlacement (C.cappedPolygonMark ∘ m)) := by
  unfold developedLength
  refine Faces.travel_sum m _ fun i => ?_
  obtain ⟨f, hp, hq⟩ := ha i
  exact C.cappedTravel_of_mem_face (f := f) hp hq

theorem cappedTravel_intrinsicDist (p q : C.CappedMark) :
    C.cappedFaces.Travel p q
      (intrinsicDist C.cappedPlacement (C.cappedPolygonMark p) (C.cappedPolygonMark q)) := by
  obtain ⟨_, _, _, m, _, hp, hq, ha, hd⟩ := C.exists_minimizing_cappedMarks p q
  simpa only [hp, hq, hd] using C.cappedTravel_of_facewiseSteps ha.facewiseSteps

theorem capped_d_I_le_intrinsicDist (p q : C.CappedMark) :
    C.cappedFaces.d_I p q ≤
      intrinsicDist C.cappedPlacement (C.cappedPolygonMark p) (C.cappedPolygonMark q) :=
  Faces.d_I_le (C.cappedTravel_intrinsicDist p q)

theorem capped_d_I_eq_intrinsicDist (p q : C.CappedMark) :
    C.cappedFaces.d_I p q =
      intrinsicDist C.cappedPlacement (C.cappedPolygonMark p) (C.cappedPolygonMark q) :=
  le_antisymm (C.capped_d_I_le_intrinsicDist p q) (C.intrinsicDist_le_capped_d_I p q)

theorem cappedDistance_eq_intrinsicDist (x y : C.CappedVertex) :
    C.cappedDistance x y =
      intrinsicDist C.cappedPlacement (C.cappedPolygon.vertex (C.cappedPolygonVertex x))
        (C.cappedPolygon.vertex (C.cappedPolygonVertex y)) := by
  rw [cappedDistance, C.capped_d_I_eq_intrinsicDist, cappedPolygonMark_cappedMark,
    cappedPolygonMark_cappedMark]

theorem exists_minimizingPath_of_cappedInteriorLift {x y : C.CappedVertex} {D : ℝ}
    (h : C.CappedInteriorLift x y D) :
    ∃ γ : Path (C.cappedPolygon.vertex (C.cappedPolygonVertex x))
        (C.cappedPolygon.vertex (C.cappedPolygonVertex y)),
      IsMinimizingPath C.cappedPlacement γ ∧
      Set.MapsTo γ (Set.Ioo 0 1) C.cappedPolygon.interiorRegion := by
  obtain ⟨γ, hγ, hd, hi⟩ := C.exists_interiorPath_of_cappedInteriorLift h
  exact ⟨γ, ⟨hγ, by rw [hd, ← C.cappedDistance_eq_intrinsicDist, h.2.1]⟩, hi⟩

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
