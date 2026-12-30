module

public import DelaunayChains.SaturatedGates.ArcAngle
public import DelaunayChains.SaturatedGates.OppositeFrames

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Side

def clockwiseMultipliers (ε : ℝ × ℝ) : ℂ × ℂ :=
  (Circle.exp (-ε.1), Circle.exp (-ε.2))

@[simp] theorem clockwiseMultipliers_zero : clockwiseMultipliers 0 = (1, 1) := by
  simp [clockwiseMultipliers]

theorem clockwiseMultipliers_scales (ε : ℝ × ℝ) :
    ‖(clockwiseMultipliers ε).1‖ = 1 ∧ ‖(clockwiseMultipliers ε).2‖ = 1 :=
  ⟨Circle.norm_coe _, Circle.norm_coe _⟩

theorem tendsto_clockwiseMultipliers :
    Tendsto clockwiseMultipliers (𝓝 0) (𝓝 (1, 1)) := by
  have he : Continuous (fun t => (Circle.exp t : ℂ)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_circle_exp t).continuousAt
  have hm : Continuous clockwiseMultipliers :=
    (he.comp continuous_fst.neg).prodMk (he.comp continuous_snd.neg)
  simpa only [clockwiseMultipliers_zero] using hm.tendsto 0

theorem eventually_oppositeArcs_rotate {n : ℕ} {C : DiskChain n} {j : Fin n}
    (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ lower) :
    ∀ᶠ ε in 𝓝 (0 : ℝ × ℝ),
      oppositeLeftArc C j (clockwiseMultipliers ε) =
        hl.leftTriangle.angleArc (hl.leftTriangle.ω + ε.1) ∧
      oppositeRightArc C j (clockwiseMultipliers ε) =
        hr.rightTriangle.angleArc (hr.rightTriangle.ω + ε.2) := by
  have hm := tendsto_clockwiseMultipliers
  have h₁ := hl.leftTriangle.eventually_movingArc_rotate.comp_tendsto
    (continuous_fst.tendsto (0 : ℝ × ℝ))
  have h₂ := hr.rightTriangle.eventually_movingArc_rotate.comp_tendsto
    (continuous_snd.tendsto (0 : ℝ × ℝ))
  filter_upwards [hm.eventually hl.eventually_oppositeLeftArc,
    hm.eventually hr.eventually_oppositeRightArc, h₁, h₂] with ε hL hR he₁ he₂
  exact ⟨hL.trans he₁, hR.trans he₂⟩

end DelaunayChains.SaturatedGates
