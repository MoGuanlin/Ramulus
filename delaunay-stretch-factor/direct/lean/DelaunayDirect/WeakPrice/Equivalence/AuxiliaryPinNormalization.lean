module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPinRecursion
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryNormalization
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Order.Filter.Finite

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Filter Metric Set Topology TerminalRefinement

namespace SegmentNormalization

theorem circleMap_div (T c : ℂ) (ρ t : ℝ) :
    circleMap c ρ t / T = circleMap (c / T) (ρ / ‖T‖) (t - T.arg) := by
  simpa only [toUnit_apply, sub_zero, dist_zero_left] using toUnit_circleMap 0 T c ρ t

end SegmentNormalization

namespace AuxiliaryDevelopment

open SegmentNormalization EuclideanGeometry

variable {n : ℕ} [NeZero n] (D : AuxiliaryDevelopment n)

def normalizedVertex (u : Fin (n + 1) → ℂ) (v : D.boundary.Vertex) : ℂ :=
  D.movedVertex u v / D.movedVertex u D.boundary.target

@[simp] theorem normalizedVertex_zero : D.normalizedVertex 0 = D.develop := by
  funext v
  rw [normalizedVertex, D.movedVertex_zero, D.develop_target, div_one]

theorem analyticAt_normalizedVertex_apply (v : D.boundary.Vertex) :
    AnalyticAt ℂ (fun u => D.normalizedVertex u v) 0 :=
  (D.analyticAt_movedVertex_apply v).fun_div (D.analyticAt_movedVertex_apply D.boundary.target)
    (by simp)

theorem analyticAt_normalizedVertex : AnalyticAt ℂ D.normalizedVertex 0 :=
  AnalyticAt.pi (f := fun v u => D.normalizedVertex u v) D.analyticAt_normalizedVertex_apply

theorem tendsto_normalizedVertex : Tendsto D.normalizedVertex (𝓝 0) (𝓝 D.develop) := by
  simpa only [D.normalizedVertex_zero] using D.analyticAt_normalizedVertex.continuousAt.tendsto

theorem normalizedVertex_vertexMap {u : Fin (n + 1) → ℂ} (hu : ∀ i, u i ≠ -1)
    (i : Fin (n + 1)) (x : (D.cell i).Vertex) :
    D.normalizedVertex u (D.vertexMap i x) =
      D.movedCellVertex u i x / D.movedVertex u D.boundary.target := by
  rw [normalizedVertex, D.movedVertex_vertexMap hu]

theorem normalizedVertex_fixed {u : Fin (n + 1) → ℂ} (hu : ∀ i, u i ≠ -1)
    (ht : D.movedVertex u D.boundary.target ≠ 0) :
    D.normalizedVertex u D.boundary.source = 0 ∧ D.normalizedVertex u D.boundary.target = 1 := by
  simp only [normalizedVertex, (D.movedVertex_fixed hu).1, zero_div, div_self ht, and_self]

theorem eventually_normalizedVertex :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), AnalyticAt ℂ D.normalizedVertex u ∧
      D.normalizedVertex u D.boundary.source = 0 ∧ D.normalizedVertex u D.boundary.target = 1 := by
  filter_upwards [D.analyticAt_normalizedVertex.eventually_analyticAt, D.eventually_pinDomain,
    D.tendsto_movedTarget.eventually_ne one_ne_zero] with u ha hu ht
  exact ⟨ha, D.normalizedVertex_fixed hu.1 ht⟩

def movedCellCenter (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ℂ :=
  (D.cell i).variationCenter (D.cell i).entry (D.secondPin i)
    (D.pinTargets u i).1 (D.pinTargets u i).2 (u i)

def movedCellRadius (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ℝ :=
  (D.cell i).variationRadius (D.cell i).entry (D.secondPin i)
    (D.pinTargets u i).1 (D.pinTargets u i).2 (u i)

def movedCellAngles (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : (D.cell i).Vertex → ℝ :=
  (D.cell i).variationAngles (D.cell i).entry (D.secondPin i)
    (D.pinTargets u i).1 (D.pinTargets u i).2 (u i)

def normalizedCenter (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ℂ :=
  D.movedCellCenter u i / D.movedVertex u D.boundary.target

def normalizedRadius (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ℝ :=
  D.movedCellRadius u i / ‖D.movedVertex u D.boundary.target‖

def normalizedAngles (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : (D.cell i).Vertex → ℝ :=
  lifts 0 (D.movedVertex u D.boundary.target) (D.movedCellAngles u i)

omit [NeZero n] in
private theorem tendsto_param (i : Fin (n + 1)) :
    Tendsto (fun u : Fin (n + 1) → ℂ => u i) (𝓝 0) (𝓝 0) :=
  (continuous_apply i).tendsto 0

theorem eventually_normalizedOrder :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ i : Fin (n + 1),
      0 < D.normalizedRadius u i ∧ Ordered (D.normalizedAngles u i) ∧
        ∀ x, circleMap (D.normalizedCenter u i) (D.normalizedRadius u i)
          (D.normalizedAngles u i x) = D.normalizedVertex u (D.vertexMap i x) := by
  filter_upwards [D.eventually_pinDomain, D.tendsto_movedTarget.eventually_ne one_ne_zero,
    eventually_all.mpr (fun i => (tendsto_param i).eventually
      ((D.cell i).eventually_variationOrder (D.pins_ne i)))] with u hu ht hc i
  obtain ⟨hr, ho, hv⟩ := hc i _ _ (hu.2.1 i)
  refine ⟨div_pos hr (norm_pos_iff.mpr ht), ordered_lifts _ _ ho, fun x => ?_⟩
  rw [D.normalizedVertex_vertexMap hu.1, normalizedCenter, normalizedRadius,
    normalizedAngles, lifts, sub_zero, ← circleMap_div]
  exact congrArg (· / D.movedVertex u D.boundary.target) (hv x)

theorem tendsto_normalizedAngles (i : Fin (n + 1)) :
    Tendsto (fun u => D.normalizedAngles u i) (𝓝 0) (𝓝 (D.cell i).θ) := by
  have h := D.tendsto_pinTargets i
  have ha := (D.cell i).tendsto_variationAngles (D.pins_ne i) h.fst_nhds h.snd_nhds
    (tendsto_param i)
  have ht := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp D.tendsto_movedTarget
  refine tendsto_pi_nhds.mpr fun x => ?_
  simpa only [normalizedAngles, lifts, Function.comp_apply, sub_zero, Complex.arg_one] using!
    (ha.apply_nhds x).sub ht

theorem tendsto_normalizedOppositeAngles (i : Fin (n + 1)) :
    Tendsto (fun u => oppositeAngle (D.normalizedAngles u i)) (𝓝 0)
      (𝓝 (oppositeAngle (D.cell i).θ)) :=
  tendsto_oppositeAngle (D.tendsto_normalizedAngles i)

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
