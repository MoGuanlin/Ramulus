module

public import DelaunayStretch.Shape.BudgetGateSlide

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Real Set Side
open scoped InnerProductSpace Topology

variable {m n : ℕ} {C : DiskChain n} {marks : Finset (Fin (n + 1))} {j : Fin n}

namespace OppositeTies

variable (ho : C.OppositeTies j)
include ho

theorem variation_rigidOffGate (q : OppositeParams) : ho.variation.RigidOffGate q j :=
  ho.rigid q

theorem variation_preservesMarks (hb : C.Admissible m marks) (q : OppositeParams) :
    ho.variation.PreservesMarks q marks :=
  (ho.variation_rigidOffGate q).preservesMarks hb (hb.ordinary_of_wedge ho.left_wedge)
    (hb.ordinary_of_wedge ⟨lower, ho.right⟩)

theorem variation_chain_admissible (hb : C.Admissible m marks) {q : OppositeParams}
    (ha : ho.variation.Admissible q) : (ho.variation.chain ha).Admissible m marks :=
  (ho.variation.chain_admissible_iff ha hb).mpr (ho.variation_preservesMarks hb q)

theorem eventually_throughIncrement_div :
    ∀ᶠ q in 𝓝 0,
      ho.variation.throughIncrement q j lower / C.g j.castSucc.succ =
        C.oppositeCost₁ j q - C.oppositeCost₁ j 0 ∧
      ho.variation.throughIncrement q j upper / C.g j.castSucc.succ =
        C.oppositeCost₂ j q - C.oppositeCost₂ j 0 := by
  have h₀ := Motion.weight_zero ho.variation ▸ ho.eventually_throughLength.self_of_nhds
  filter_upwards [ho.eventually_throughLength] with q ht
  simp only [Motion.throughIncrement, ht.1, ht.2, h₀.1, h₀.2, oppositeCost₁,
    oppositeCost₂, PiLp.zero_apply, sub_div, and_self]

end OppositeTies

theorem HasPureLabels.eventuallyEq_opposite_P_sub_div (hl : C.HasPureLabels)
    (hn : ¬ Critical C.weight (.rung j)) (ho : C.OppositeTies j) :
    (fun q => (ho.variation.P q - C.P) / C.g j.castSucc.succ) =ᶠ[𝓝 0] fun q =>
      min (C.oppositeCost₁ j q - C.oppositeCost₁ j 0)
        (C.oppositeCost₂ j q - C.oppositeCost₂ j 0) := by
  have he := hl.eventuallyEq_P_sub_of_unused_gate hn le_rfl ho.eventually_admissible
    (Eventually.of_forall ho.variation_rigidOffGate)
  filter_upwards [he, ho.eventually_throughIncrement_div] with q hp ht
  rw [hp, ← min_div_div_right (C.g_pos j).le, ht.1, ht.2, min_comm]

namespace UnusedOrdinaryGate

variable (h : C.UnusedOrdinaryGate m marks j) (ho : C.OppositeTies j)
include h ho

theorem eventuallyEq_P_sub_div :
    (fun q => (ho.variation.P q - C.P) / C.g j.castSucc.succ) =ᶠ[𝓝 0] fun q =>
      min (C.oppositeCost₁ j q - C.oppositeCost₁ j 0)
        (C.oppositeCost₂ j q - C.oppositeCost₂ j 0) :=
  h.maximizer.pure_labels.eventuallyEq_opposite_P_sub_div h.unused ho

theorem eventually_min_cost_sub_le :
    ∀ᶠ q in 𝓝 0, min (C.oppositeCost₁ j q - C.oppositeCost₁ j 0)
        (C.oppositeCost₂ j q - C.oppositeCost₂ j 0) ≤
      B_m m * (C.oppositeSpan j q - C.oppositeSpan j 0) := by
  filter_upwards [h.eventuallyEq_P_sub_div ho, ho.eventually_admissible] with q hp ha
  have hb := h.maximizer.P_sub_P_le (ho.variation_chain_admissible h.maximizer.admissible ha)
  rw [Motion.chain_P, Motion.chain_L] at hb
  rw [← hp, C.oppositeSpan_zero, oppositeSpan, ← ho.span, ← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb (C.g_pos j).le

theorem min_inner_le (v : OppositeParams) :
    min ⟪C.oppositeCostGradient₁ j, v⟫_ℝ ⟪C.oppositeCostGradient₂ j, v⟫_ℝ ≤
      ⟪B_m m • C.oppositeSpanGradient j, v⟫_ℝ :=
  ho.min_inner_le_of_min_cost_sub_le (h.eventually_min_cost_sub_le ho) v

theorem gradient_mem_segment :
    B_m m • gradient (C.oppositeSpan j) 0 ∈
      segment ℝ (gradient (C.oppositeCost₁ j) 0) (gradient (C.oppositeCost₂ j) 0) :=
  ho.gradient_mem_segment_of_min_inner_le (h.min_inner_le ho)

theorem stationarity :
    let ρ := B_m m
    let R := C.symmetry .reverse
    let V₁ := C.oppositePartials j
    let V₂ := R.oppositePartials j.rev
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ + p₂ = 1 ∧
      ρ * y (C.tipVector j) = p₁ * x V₁ ∧
      ρ * y (R.tipVector j.rev) = p₂ * x V₂ ∧
      ρ • (!₂[cos (C.normalAngle j), sin (C.normalAngle j)] : Pt) = p₁ • V₁ + p₂ • V₂ :=
  ho.stationarity_of_gradient_mem_segment (B_m_pos h.maximizer.one_le_budget)
    (h.gradient_mem_segment ho)

theorem scaled_normal_mem_openSegment :
    B_m m • C.normal j.castSucc.succ ∈
      openSegment ℝ (C.oppositePartials j) ((C.symmetry .reverse).oppositePartials j.rev) := by
  obtain ⟨p, q, hp, hq, hs, _, _, he⟩ := h.stationarity ho
  rw [C.normal_eq_angle]
  exact ⟨p, q, hp, hq, hs, he.symm⟩

end UnusedOrdinaryGate
end DelaunayStretch.DiskChain
