import DelaunayChains.SaturatedGates.ArcAngleBound
import DelaunayChains.SaturatedGates.OppositeKernel

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Interfaces Side

theorem common_deriv_eq_zero {f g : ℝ → ℝ} (hf : f 0 = 0) (hg : g 0 = 0)
    (he : deriv f 0 = deriv g 0) (hb : ∀ᶠ t in 𝓝 0, ¬(0 < f t ∧ 0 < g t)) :
    deriv f 0 = 0 := by
  rcases lt_trichotomy (deriv f 0) 0 with hn | hz | hp
  · have hu := eventually_nhdsWithin_sign_eq_of_deriv_neg hn hf
    have hl := eventually_nhdsWithin_sign_eq_of_deriv_neg (he ▸ hn) hg
    obtain ⟨t, ht, h, h₁, h₂⟩ := (hb.and (hu.and hl)).exists_lt
    have hs := sign_pos (sub_pos.mpr ht)
    exact (h ⟨sign_eq_one_iff.mp (h₁.trans hs), sign_eq_one_iff.mp (h₂.trans hs)⟩).elim
  · exact hz
  · have hu := eventually_nhdsWithin_sign_eq_of_deriv_pos hp hf
    have hl := eventually_nhdsWithin_sign_eq_of_deriv_pos (he ▸ hp) hg
    obtain ⟨t, ht, h, h₁, h₂⟩ := (hb.and (hu.and hl)).exists_gt
    have hs := sign_pos (sub_pos.mpr ht)
    exact (h ⟨sign_eq_one_iff.mp (h₁.trans hs), sign_eq_one_iff.mp (h₂.trans hs)⟩).elim

theorem eventually_pos_of_second_pos {f : ℝ → ℝ} (h₀ : f 0 = 0) (hc : ContinuousAt f 0)
    (h₁ : deriv f 0 = 0) (h₂ : 0 < deriv (deriv f) 0) :
    ∀ᶠ t in 𝓝[≠] 0, 0 < f t := by
  have hm : ∀ᶠ t in 𝓝 0, f 0 ≤ f t := isLocalMin_of_deriv_deriv_pos h₂ h₁ hc
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos h₂ h₁
  filter_upwards [nhdsWithin_le_nhds hm.eventually_nhds, nhdsWithin_le_nhds hs,
    self_mem_nhdsWithin] with t ht he (hne : t ≠ 0)
  rw [← h₀]
  refine ht.self_of_nhds.lt_of_ne fun h => ?_
  have hmin : IsLocalMin f t := by
    change ∀ᶠ u in 𝓝 t, f t ≤ f u
    rwa [← h]
  have hz := he.symm.trans (sign_eq_zero_iff.mpr hmin.deriv_eq_zero)
  exact hne (sub_eq_zero.mp (sign_eq_zero_iff.mp hz))

variable {n N : ℕ} {C : DiskChain n} {j : Fin n} {B : MaximalChainContract}
  {v : OppositeVelocity}

theorem oppositeExcess_derivatives (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ lower)
    (K : ℝ) (s : Side) (hy : (oppositeDisplacementVelocity C j v).im = 0) :
    let F := oppositeCost C j s ∘ affineMultipliers v
    let E := oppositeExcess C j K s ∘ affineMultipliers v
    HasDerivAt E (deriv F 0 - K * (oppositeDisplacementVelocity C j v).re) 0 ∧
      HasDerivAt (deriv E) (deriv (deriv F) 0) 0 := by
  intro F E
  obtain ⟨hF, _, h₂⟩ := oppositeCost_derivatives hl hr s v
  let x := (oppositeDisplacementVelocity C j v).re
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt E (deriv F t - K * x) t := by
    filter_upwards [hF, (norm_oppositeDisplacement_affine hy).eventuallyEq_nhds] with t ht he
    have ha : HasDerivAt (fun u => C.L + u * x) x t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const x).const_add C.L
    exact ht.hasDerivAt.fun_sub ((ha.congr_of_eventuallyEq he).const_mul K)
  have hE : deriv E =ᶠ[𝓝 0] fun t => deriv F t - K * x := hd.mono fun _ ht => ht.deriv
  exact ⟨hd.self_of_nhds,
    (h₂.differentiableAt.hasDerivAt.sub_const (K * x)).congr_of_eventuallyEq hE⟩

namespace MaximalSlackWedge

variable (h : MaximalSlackWedge B N C j)

theorem oppositeExcess_stationary (hk : v ∈ (oppositeAffineConstraints h.left h.right).ker)
    (s : Side) : deriv (oppositeExcess C j (B.K_cap N) s ∘ affineMultipliers v) 0 = 0 := by
  obtain ⟨he, hy⟩ := (mem_ker_oppositeAffineConstraints h.left h.right v).mp hk
  let E (s : Side) := oppositeExcess C j (B.K_cap N) s ∘ affineMultipliers v
  have h₀ (s : Side) : E s 0 = 0 := by
    simp only [E, Function.comp_apply, affineMultipliers_zero, h.oppositeExcess_initial]
  have hb : ∀ᶠ t in 𝓝 0, ¬(0 < E upper t ∧ 0 < E lower t) :=
    h.eventually_not_both_excess_pos (tendsto_affineMultipliers v)
  have hd (s : Side) := oppositeExcess_derivatives h.left h.right (B.K_cap N) s hy
  have he' : deriv (E upper) 0 = deriv (E lower) 0 := by
    unfold E
    rw [(hd upper).1.deriv, (hd lower).1.deriv, he]
  have hu := common_deriv_eq_zero (h₀ upper) (h₀ lower) he' hb
  cases s with
  | upper => exact hu
  | lower => exact he'.symm.trans hu

theorem oppositeVelocity_eq_zero (hk : v ∈ (oppositeAffineConstraints h.left h.right).ker)
    (hl : |arcLogDeriv h.left.leftTriangle.ω * Real.cot h.left.leftTriangle.p| < 1 ∨ v.1.2 = 0)
    (hr : |arcLogDeriv h.right.rightTriangle.ω * Real.cot h.right.rightTriangle.p| < 1 ∨ v.2.2 = 0)
    : v = 0 := by
  by_contra hv
  have hy := ((mem_ker_oppositeAffineConstraints h.left h.right v).mp hk).2
  have hp (s : Side) : ∀ᶠ t in 𝓝[≠] 0, 0 < oppositeExcess C j (B.K_cap N) s
      (affineMultipliers v t) := by
    have hd := oppositeExcess_derivatives h.left h.right (B.K_cap N) s hy
    refine eventually_pos_of_second_pos ?_ hd.1.continuousAt (h.oppositeExcess_stationary hk s) ?_
    · simp only [affineMultipliers_zero, h.oppositeExcess_initial]
    · exact lt_of_lt_of_eq (h.oppositeCost_second_pos hv hy hl hr s) hd.2.deriv.symm
  have hboth := (hp upper).and (hp lower)
  have hb := h.eventually_not_both_excess_pos (tendsto_affineMultipliers v)
  obtain ⟨t, hpos, hbound⟩ := (hboth.and (hb.filter_mono nhdsWithin_le_nhds)).exists
  exact hbound hpos

theorem opposite_angle_range :
    1 ≤ |arcLogDeriv h.left.leftTriangle.ω * Real.cot h.left.leftTriangle.p| ∧
    1 ≤ |arcLogDeriv h.right.rightTriangle.ω * Real.cot h.right.rightTriangle.p| := by
  obtain ⟨hl, hr⟩ := exists_opposite_kernel (oppositeAffineConstraints h.left h.right)
  constructor
  · obtain ⟨v, hk, hv, h₂⟩ := hl
    exact le_of_not_gt fun hp => hv (h.oppositeVelocity_eq_zero hk (.inl hp) (.inr h₂))
  · obtain ⟨v, hk, hv, h₁⟩ := hr
    exact le_of_not_gt fun hp => hv (h.oppositeVelocity_eq_zero hk (.inr h₁) (.inl hp))

theorem opposite_angle_bound :
    let A₁ := h.left.leftTriangle
    let A₂ := h.right.rightTriangle
    (1 + Real.cos A₁.ω) / (2 * Real.sin A₁.ω) < A₁.Λ ∧
    (1 + Real.cos A₂.ω) / (2 * Real.sin A₂.ω) < A₂.Λ := by
  obtain ⟨h₁, h₂⟩ := h.opposite_angle_range
  exact ⟨h.left.leftTriangle.Λ_bound h₁, h.right.rightTriangle.Λ_bound h₂⟩

end MaximalSlackWedge
end DelaunayChains.SaturatedGates
