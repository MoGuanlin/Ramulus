module

public import DelaunayStretch.Criticality.WedgeInverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public noncomputable section

namespace DelaunayStretch
open EuclideanGeometry Filter Ladder Set Side
open scoped Real Topology

theorem continuousAt_rotateAbout {α : Type*} [TopologicalSpace α] {s : α}
    {θ : α → ℝ} {p : α → Pt} (T : Pt) (hθ : ContinuousAt θ s) (hp : ContinuousAt p s) :
    ContinuousAt (fun t => rotateAbout T (θ t) (p t)) s := by
  simp only [rotateAbout_apply]
  have hd := hp.sub (continuousAt_const (y := T))
  exact continuousAt_const.add (((Real.continuous_cos.continuousAt.comp hθ).smul hd).add
    ((Real.continuous_sin.continuousAt.comp hθ).smul (continuous_quarterTurn.continuousAt.comp hd)))
end DelaunayStretch
