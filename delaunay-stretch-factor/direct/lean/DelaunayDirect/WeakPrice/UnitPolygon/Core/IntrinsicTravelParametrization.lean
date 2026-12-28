module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelSubpath

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon.IsMinimizingPath

open Topology
open scoped unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {x y : P.vertices → ℝ} {γ : Path x y} (h : IsMinimizingPath X γ)

local notation "J" => Set.Icc 0 (intrinsicDist X x y)

def arcTime : C(I, J) :=
  ⟨_, h.continuous_intrinsicDist.subtype_mk (fun t => by
    rw [← h.range_intrinsicDist]
    exact ⟨t, rfl⟩)⟩

@[simp] theorem coe_arcTime (t : I) : (h.arcTime t).val = intrinsicDist X x (γ t) := rfl

theorem monotone_arcTime : Monotone h.arcTime :=
  fun _ _ hab => h.monotone_intrinsicDist hab

theorem surjective_arcTime : Function.Surjective h.arcTime := by
  rintro ⟨s, hs⟩
  rw [← h.range_intrinsicDist] at hs
  obtain ⟨t, ht⟩ := hs
  exact ⟨t, Subtype.ext ht⟩

theorem isQuotientMap_arcTime : IsQuotientMap h.arcTime :=
  IsQuotientMap.of_surjective_continuous h.surjective_arcTime h.arcTime.continuous

theorem arcTime_eq_iff (hX : P.Nondegenerate X) {a b : I} :
    h.arcTime a = h.arcTime b ↔ γ a = γ b :=
  Subtype.ext_iff.trans (h.intrinsicDist_eq_iff hX)

theorem factorsThrough_arcTime (hX : P.Nondegenerate X) : Function.FactorsThrough γ h.arcTime :=
  fun _ _ => (h.arcTime_eq_iff hX).mp

variable (hX : P.Nondegenerate X)

def arcPath : C(J, P.vertices → ℝ) :=
  h.isQuotientMap_arcTime.lift γ.toContinuousMap (h.factorsThrough_arcTime hX)

@[simp] theorem arcPath_arcTime (t : I) : h.arcPath hX (h.arcTime t) = γ t :=
  DFunLike.congr_fun
    (h.isQuotientMap_arcTime.lift_comp γ.toContinuousMap (h.factorsThrough_arcTime hX)) t

theorem arcPath_comp_arcTime : h.arcPath hX ∘ h.arcTime = γ :=
  funext (h.arcPath_arcTime hX)

@[simp] theorem range_arcPath : Set.range (h.arcPath hX) = Set.range γ := by
  rw [← h.surjective_arcTime.range_comp (h.arcPath hX), h.arcPath_comp_arcTime]

theorem arcPath_mem_range (s : J) : h.arcPath hX s ∈ Set.range γ :=
  h.range_arcPath hX ▸ Set.mem_range_self s

theorem arcPath_mem (s : J) : h.arcPath hX s ∈ P.realization :=
  h.range_subset (h.arcPath_mem_range hX s)

theorem intrinsicDist_arcPath (s t : J) :
    intrinsicDist X (h.arcPath hX s) (h.arcPath hX t) = |s.val - t.val| := by
  obtain ⟨a, rfl⟩ := h.surjective_arcTime s
  obtain ⟨b, rfl⟩ := h.surjective_arcTime t
  rw [h.arcPath_arcTime, h.arcPath_arcTime, h.intrinsicDist_eq_abs_sub, h.coe_arcTime, h.coe_arcTime]

def vertexTimes : Set J := h.arcPath hX ⁻¹' Set.range P.vertex

theorem lipschitzWith_develop_arcPath : LipschitzWith 1 (P.develop X ∘ h.arcPath hX) :=
  LipschitzWith.mk_one fun s t =>
    (dist_develop_le_intrinsicDist X (h.arcPath_mem hX s) (h.arcPath_mem hX t)).trans_eq
      (h.intrinsicDist_arcPath hX s t)

theorem exists_ball_dist_develop_arcPath (ho : P.OppositeTips X) {τ : J}
    (hv : τ ∉ h.vertexTimes hX) :
    ∃ r > 0, ∀ s ∈ Metric.ball τ r, ∀ t ∈ Metric.ball τ r,
      dist (P.develop X (h.arcPath hX s)) (P.develop X (h.arcPath hX t)) = |s.val - t.val| := by
  obtain ⟨r, hr, he⟩ := exists_intrinsicBall_dist_eq_of_notMem_range_vertex hX ho
    (h.arcPath_mem hX τ) hv
  have hm : Set.MapsTo (h.arcPath hX) (Metric.ball τ r) (intrinsicBall X (h.arcPath hX τ) r) :=
    fun s hs => ⟨h.arcPath_mem hX s,
      (h.intrinsicDist_arcPath hX s τ).trans_lt (Metric.mem_ball.mp hs)⟩
  exact ⟨r, hr, fun s hs t ht =>
    (he _ (hm hs) _ (hm ht)).symm.trans (h.intrinsicDist_arcPath hX s t)⟩

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon.IsMinimizingPath
