import DelaunayChains.SaturatedGates.ArcRotationDerivatives
import DelaunayChains.SaturatedGates.OppositeEqualArcs

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Interfaces Side

variable {n : ℕ} {C : DiskChain n} {j : Fin n}
  (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ lower)

theorem equalArcDisplacement_eq (t : ℝ) :
    equalArcDisplacement hl hr t =
      complexCoord (C.pos (.gate j lower) - C.pos (.gate j upper)) +
        hl.leftTriangle.equalArcVector (oppositeLeftVector C j) t +
        hr.rightTriangle.equalArcVector (oppositeRightVector C j) t := rfl

theorem equalArcDisplacement_derivatives :
    let V₁ := hl.leftTriangle.equalArcVector (oppositeLeftVector C j)
    let V₂ := hr.rightTriangle.equalArcVector (oppositeRightVector C j)
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (equalArcDisplacement hl hr) t) ∧
      HasDerivAt (equalArcDisplacement hl hr) (deriv V₁ 0 + deriv V₂ 0) 0 ∧
      HasDerivAt (deriv (equalArcDisplacement hl hr))
        (deriv (deriv V₁) 0 + deriv (deriv V₂) 0) 0 := by
  intro V₁ V₂
  have hv : ∀ᶠ t in 𝓝 0,
      HasDerivAt (equalArcDisplacement hl hr) (deriv V₁ t + deriv V₂ t) t := by
    filter_upwards [hl.leftTriangle.eventually_differentiableAt_equalArcVector
      (oppositeLeftVector C j), hr.rightTriangle.eventually_differentiableAt_equalArcVector
      (oppositeRightVector C j)] with t h₁ h₂
    exact (h₁.hasDerivAt.const_add
      (complexCoord (C.pos (.gate j lower) - C.pos (.gate j upper)))).fun_add h₂.hasDerivAt
  refine ⟨hv.mono fun _ ht => ht.differentiableAt, hv.self_of_nhds, ?_⟩
  have ha₁ := (hl.leftTriangle.equalArcVector_derivatives (oppositeLeftVector C j)).2
  have ha₂ := (hr.rightTriangle.equalArcVector_derivatives (oppositeRightVector C j)).2
  exact (ha₁.differentiableAt.hasDerivAt.fun_add
    ha₂.differentiableAt.hasDerivAt).congr_of_eventuallyEq (hv.mono fun _ ht => ht.deriv)

theorem equalArcDisplacement_velocity :
    let z₁ := oppositeLeftVector C j
    let z₂ := oppositeRightVector C j
    let k₁ := hl.leftTriangle.k
    let k₂ := hr.rightTriangle.k
    (deriv (equalArcDisplacement hl hr) 0).re = z₁.im * k₁ + z₂.im * k₂ ∧
    (deriv (equalArcDisplacement hl hr) 0).im = -(z₁.re * k₁ + z₂.re * k₂) := by
  intro z₁ z₂ k₁ k₂
  obtain ⟨hx₁, hy₁⟩ := hl.leftTriangle.equalArcVector_velocity z₁
  obtain ⟨hx₂, hy₂⟩ := hr.rightTriangle.equalArcVector_velocity z₂
  rw [(equalArcDisplacement_derivatives hl hr).2.1.deriv, Complex.add_re, Complex.add_im,
    hx₁, hx₂, hy₁, hy₂, neg_add]
  exact ⟨rfl, rfl⟩

theorem equalArcDisplacement_acceleration_re :
    let z₁ := oppositeLeftVector C j
    let z₂ := oppositeRightVector C j
    let A₁ := hl.leftTriangle
    let A₂ := hr.rightTriangle
    (deriv (deriv (equalArcDisplacement hl hr)) 0).re =
      -((z₁.re + z₁.im * A₁.Λ) * A₁.k ^ 2 + (z₂.re + z₂.im * A₂.Λ) * A₂.k ^ 2) := by
  intro z₁ z₂ A₁ A₂
  rw [(equalArcDisplacement_derivatives hl hr).2.2.deriv, Complex.add_re,
    A₁.equalArcVector_acceleration_re, A₂.equalArcVector_acceleration_re, neg_add]

theorem equalArcDisplacement_component_derivatives :
    let V := equalArcDisplacement hl hr
    HasDerivAt (fun t => (V t).im) (deriv V 0).im 0 ∧
      HasDerivAt (deriv fun t => (V t).re) (deriv (deriv V) 0).re 0 := by
  intro V
  obtain ⟨hd, _, ha⟩ := equalArcDisplacement_derivatives hl hr
  have hx : deriv (fun t => (V t).re) =ᶠ[𝓝 0] fun t => (deriv V t).re := by
    filter_upwards [hd] with t ht
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  exact ⟨Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd.self_of_nhds.hasDerivAt,
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      ha.differentiableAt.hasDerivAt).congr_of_eventuallyEq hx⟩

theorem eventually_differentiableAt_equalArcDistance :
    ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (equalArcDistance hl hr) t := by
  have hd := (equalArcDisplacement_derivatives hl hr).1
  have hn : equalArcDisplacement hl hr 0 ≠ 0 := by
    rw [equalArcDisplacement_zero]
    exact Complex.ofReal_ne_zero.mpr C.L_pos.ne'
  filter_upwards [hd, hd.self_of_nhds.continuousAt.eventually_ne hn] with t ht hne
  exact ht.norm ℝ hne

private theorem equalArcDistance_norm_derivatives :
    let V := equalArcDisplacement hl hr
    HasDerivAt (equalArcDistance hl hr) (deriv V 0).re 0 ∧
      HasDerivAt (deriv (equalArcDistance hl hr))
        ((deriv (deriv V) 0).re + (deriv V 0).im ^ 2 / C.L) 0 := by
  obtain ⟨hd, _, ha⟩ := equalArcDisplacement_derivatives hl hr
  exact complex_norm_derivatives C.L_pos (equalArcDisplacement_zero hl hr)
    (hd.mono fun _ ht => ht.hasDerivAt) ha.differentiableAt.hasDerivAt

theorem equalArcDistance_second_eq :
    let V := equalArcDisplacement hl hr
    deriv (deriv (equalArcDistance hl hr)) 0 =
      deriv (deriv fun t => (V t).re) 0 + (deriv (fun t => (V t).im) 0) ^ 2 / C.L := by
  intro V
  obtain ⟨hy, hx₂⟩ := equalArcDisplacement_component_derivatives hl hr
  rw [hx₂.deriv, hy.deriv]
  exact (equalArcDistance_norm_derivatives hl hr).2.deriv

theorem equalArcDistance_derivatives :
    let z₁ := oppositeLeftVector C j
    let z₂ := oppositeRightVector C j
    let A₁ := hl.leftTriangle
    let A₂ := hr.rightTriangle
    HasDerivAt (equalArcDistance hl hr) (z₁.im * A₁.k + z₂.im * A₂.k) 0 ∧
      HasDerivAt (deriv (equalArcDistance hl hr))
        (-((z₁.re + z₁.im * A₁.Λ) * A₁.k ^ 2 + (z₂.re + z₂.im * A₂.Λ) * A₂.k ^ 2) +
          (z₁.re * A₁.k + z₂.re * A₂.k) ^ 2 / C.L) 0 := by
  have h := equalArcDistance_norm_derivatives hl hr
  dsimp only at h
  obtain ⟨hx, hy⟩ := equalArcDisplacement_velocity hl hr
  rw [hx, hy, neg_sq, equalArcDisplacement_acceleration_re hl hr] at h
  exact h

theorem MaximalSlackWedge.equalArcDistance_second_nonneg {B : MaximalChainContract} {N : ℕ}
    (h : MaximalSlackWedge B N C j) : 0 ≤ deriv (deriv (equalArcDistance h.left h.right)) 0 := by
  have hK : 0 < B.K_cap N := (mul_pos_iff_of_pos_right C.L_pos).mp
    ((C.L_pos.trans_le C.L_le_P).trans_eq h.maximal)
  refine le_of_not_gt fun hn => ?_
  apply no_affine_bound_of_second_neg (eventually_differentiableAt_equalArcDistance h.left h.right)
    hn hK (P := C.P) (by rw [equalArcDistance_zero, h.maximal]) 1
  simpa only [one_mul] using h.eventually_equalArc_bound

end DelaunayChains.SaturatedGates
