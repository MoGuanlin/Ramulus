module

public import DelaunayDirect.WeakPrice.Bridge.DirectBounds
public import DelaunayDirect.WeakPrice.Bridge.PolygonGrid
public import DelaunayDirect.WeakPrice.Bridge.PolygonReconstruction
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonReadingLimit

@[expose] public section

namespace DelaunayDirect.WeakPrice.Repair

open Set UnitPolygon UnitPolygon.Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {p q : P.vertices} {γ : Path (P.vertex p) (P.vertex q)} {b : ℕ}

theorem V_W_mem_Icc_of_attained (hatt : ∃ f, WeakReading f V_W) :
    V_W ∈ Icc (1 : ℝ) 2 :=
  hatt.elim fun _ hf => hf.1.price

namespace PriceBounds

variable {U : ℝ} (h : PriceBounds U) (hatt : ∃ f, WeakReading f V_W)
include h hatt

theorem exists_polygon_reconstruction (l : Level) :
    ∃ F : Nodal l, (∀ r : Rounding l, Feasible r F V_W) ∧
      IsReconstructedReading (V_W + 3 * UnitPolygon.ε l.b) (repairedReading F V_W) := by
  obtain ⟨F, hF⟩ := h.exists_feasible_V_W hatt l
  refine ⟨F, hF, ?_⟩
  rw [l.polygon_ε]
  exact (hF l.rationalRounding).isReconstructedReading

theorem hasReconstructedReadings : HasReconstructedReadings V_W := by
  intro b' hb'
  obtain ⟨F, _, hf⟩ := h.exists_polygon_reconstruction hatt ⟨b', hb'⟩
  exact ⟨repairedReading F V_W, hf⟩

theorem graphDist_le_V_W_mul_intrinsicDist (hX : P.LegalPlacement X) (p q : P.vertices) :
    graphDist X p q ≤ V_W * intrinsicDist X (P.vertex p) (P.vertex q) :=
  (h.hasReconstructedReadings hatt).graphDist_le (V_W_mem_Icc_of_attained hatt) hX p q

theorem graphDist_le_two_mul_of_intrinsicDist_le (hX : P.LegalPlacement X) {D : ℝ}
    (hD : intrinsicDist X (P.vertex p) (P.vertex q) ≤ D) :
    graphDist X p q ≤ 2 * D := by
  have hv := V_W_mem_Icc_of_attained hatt
  exact (h.graphDist_le_V_W_mul_intrinsicDist hatt hX p q).trans
    (mul_le_mul hv.2 hD (intrinsicDist_nonneg ..) zero_le_two)

theorem W_le_V_W (b : ℕ) : UnitPolygon.W b ≤ V_W :=
  (h.hasReconstructedReadings hatt).W_le (V_W_mem_Icc_of_attained hatt) b

end PriceBounds

end DelaunayDirect.WeakPrice.Repair
