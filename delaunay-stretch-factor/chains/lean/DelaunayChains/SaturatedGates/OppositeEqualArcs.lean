import DelaunayChains.SaturatedGates.ArcAngleInverse
import DelaunayChains.SaturatedGates.OppositeCompetitor
import DelaunayChains.SaturatedGates.OppositeRotation

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Interfaces Side

section Rotations

variable (A₁ A₂ : ArcTriangle)

def equalArcMultipliers (t : ℝ) : ℂ × ℂ :=
  clockwiseMultipliers (A₁.angleIncrement t, A₂.angleIncrement t)

@[simp] theorem equalArcMultipliers_zero : equalArcMultipliers A₁ A₂ 0 = (1, 1) := by
  rw [equalArcMultipliers, A₁.angleIncrement_zero, A₂.angleIncrement_zero]
  exact clockwiseMultipliers_zero

theorem equalArcMultipliers_scales (t : ℝ) :
    ‖(equalArcMultipliers A₁ A₂ t).1‖ = 1 ∧ ‖(equalArcMultipliers A₁ A₂ t).2‖ = 1 :=
  clockwiseMultipliers_scales _

private theorem tendsto_angleIncrement_pair :
    Tendsto (fun t => (A₁.angleIncrement t, A₂.angleIncrement t)) (𝓝 0) (𝓝 0) :=
  A₁.tendsto_angleIncrement.prodMk_nhds A₂.tendsto_angleIncrement

theorem tendsto_equalArcMultipliers :
    Tendsto (equalArcMultipliers A₁ A₂) (𝓝 0) (𝓝 (1, 1)) :=
  tendsto_clockwiseMultipliers.comp (tendsto_angleIncrement_pair A₁ A₂)

end Rotations

variable {n N : ℕ} {C : DiskChain n} {j : Fin n} {B : MaximalChainContract}

section Costs

variable (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ lower)

theorem eventually_oppositeArcs_add :
    ∀ᶠ t in 𝓝 0, let z := equalArcMultipliers hl.leftTriangle hr.rightTriangle t
      oppositeLeftArc C j z = oppositeLeftArc C j (1, 1) + t ∧
      oppositeRightArc C j z = oppositeRightArc C j (1, 1) + t := by
  have hrot := eventually_oppositeArcs_rotate hl hr
  have h₀ := hrot.self_of_nhds
  simp only [clockwiseMultipliers_zero, Prod.fst_zero, Prod.snd_zero, add_zero] at h₀
  have ht := tendsto_angleIncrement_pair hl.leftTriangle hr.rightTriangle
  filter_upwards [ht.eventually hrot, hl.leftTriangle.eventually_angleArc_add_increment,
    hr.rightTriangle.eventually_angleArc_add_increment] with t ⟨hL, hR⟩ h₁ h₂
  rw [h₀.1, h₀.2]
  exact ⟨hL.trans h₁, hR.trans h₂⟩

theorem Balanced.eventually_oppositeCost_add (hc : Balanced C) :
    ∀ᶠ t in 𝓝 0, ∀ s : Side,
      oppositeCost C j s (equalArcMultipliers hl.leftTriangle hr.rightTriangle t) = C.P + t := by
  filter_upwards [eventually_oppositeArcs_add hl hr] with t ⟨hL, hR⟩ s
  obtain ⟨h₁, h₂⟩ := equalArcMultipliers_scales hl.leftTriangle hr.rightTriangle t
  rw [← hc.oppositeCost_initial hl hr s]
  cases s <;> simp only [oppositeCost, h₁, h₂, hL, hR, norm_one, ← add_assoc] <;>
    rw [add_right_comm]

def equalArcDisplacement (t : ℝ) : ℂ :=
  oppositeDisplacement C j (equalArcMultipliers hl.leftTriangle hr.rightTriangle t)

def equalArcDistance (t : ℝ) : ℝ := ‖equalArcDisplacement hl hr t‖

@[simp] theorem equalArcDisplacement_zero : equalArcDisplacement hl hr 0 = (C.L : ℂ) := by
  rw [equalArcDisplacement, equalArcMultipliers_zero, oppositeDisplacement_initial]

@[simp] theorem equalArcDistance_zero : equalArcDistance hl hr 0 = C.L := by
  rw [equalArcDistance, equalArcDisplacement_zero, Complex.norm_of_nonneg C.L_pos.le]

end Costs

namespace MaximalSlackWedge

variable (h : MaximalSlackWedge B N C j)

theorem exists_equalArc_competitors :
    ∃ A : ℝ → DiskChain n, A 0 = C ∧
      (∀ e, Tendsto (fun t => (A t).weight e) (𝓝 0) (𝓝 (C.weight e))) ∧
      ∀ᶠ t in 𝓝 0,
        OppositeCompetitor C j (equalArcMultipliers h.left.leftTriangle h.right.rightTriangle t)
          (A t) ∧ (A t).P = C.P + t ∧ (A t).L = equalArcDistance h.left h.right t := by
  obtain ⟨A, h₀, hw, ha⟩ := h.exists_opposite_min
  have ht := tendsto_equalArcMultipliers h.left.leftTriangle h.right.rightTriangle
  refine ⟨A ∘ equalArcMultipliers h.left.leftTriangle h.right.rightTriangle,
    by rw [Function.comp_apply, equalArcMultipliers_zero, h₀], fun e => (hw e).comp ht, ?_⟩
  filter_upwards [ht.eventually ha, h.balanced.eventually_oppositeCost_add h.left h.right]
    with t ⟨hc, hp, hL⟩ he
  rw [he upper, he lower, min_self] at hp
  exact ⟨hc, hp, hL⟩

theorem eventually_equalArc_bound :
    ∀ᶠ t in 𝓝 0, C.P + t ≤ B.K_cap N * equalArcDistance h.left h.right t := by
  obtain ⟨A, _, _, ha⟩ := h.exists_equalArc_competitors
  filter_upwards [ha] with t ⟨_, hp, hL⟩
  rw [← hp, ← hL]
  exact B.le_K_cap N n h.count (A t)

theorem equalArc_localMax :
    IsLocalMax (fun t => C.P + t - B.K_cap N * equalArcDistance h.left h.right t) 0 := by
  change ∀ᶠ t in 𝓝 0, _ ≤ C.P + 0 - B.K_cap N * equalArcDistance h.left h.right 0
  rw [add_zero, equalArcDistance_zero, ← h.maximal, sub_self]
  exact h.eventually_equalArc_bound.mono fun _ ht => sub_nonpos.mpr ht

end MaximalSlackWedge
end DelaunayChains.SaturatedGates
