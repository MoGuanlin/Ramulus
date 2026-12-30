import DelaunayChains.SaturatedGates.OppositeAffine
import DelaunayChains.SaturatedGates.OppositeCompetitor

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Interfaces Side

private theorem exists_kernel_triple (f : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ × ℝ) :
    ∃ u ∈ f.ker, u ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  apply LinearMap.ker_ne_bot_of_finrank_lt
  simp [Module.finrank_prod]

theorem exists_opposite_kernel (f : OppositeVelocity →ₗ[ℝ] ℝ × ℝ) :
    (∃ v ∈ f.ker, v ≠ 0 ∧ v.2.2 = 0) ∧
    (∃ v ∈ f.ker, v ≠ 0 ∧ v.1.2 = 0) := by
  let turn := LinearMap.fst ℝ (ℝ × ℝ) ℝ
  let scale : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.snd ℝ _ _).prod 0
  constructor
  · obtain ⟨u, hu, hn⟩ := exists_kernel_triple (f.comp (turn.prod scale))
    refine ⟨(turn.prod scale) u, hu, ?_, rfl⟩
    exact fun he => hn (congrArg (fun v : OppositeVelocity => (v.1, v.2.1)) he)
  · obtain ⟨u, hu, hn⟩ := exists_kernel_triple (f.comp (scale.prod turn))
    refine ⟨(scale.prod turn) u, hu, ?_, rfl⟩
    exact fun he => hn (congrArg (fun v : OppositeVelocity => (v.2, v.1.1)) he)

variable {n N : ℕ} {C : DiskChain n} {j : Fin n} {B : MaximalChainContract}
  {v : OppositeVelocity}

theorem norm_oppositeDisplacement_affine (hy : (oppositeDisplacementVelocity C j v).im = 0) :
    (fun t => ‖oppositeDisplacement C j (affineMultipliers v t)‖) =ᶠ[𝓝 0]
      fun t => C.L + t * (oppositeDisplacementVelocity C j v).re := by
  let x := (oppositeDisplacementVelocity C j v).re
  have he : (x : ℂ) = oppositeDisplacementVelocity C j v := Complex.ext rfl hy.symm
  have hc : ContinuousAt (fun t : ℝ => C.L + t * x) 0 :=
    continuousAt_const.add ((continuousAt_id' _).mul continuousAt_const)
  have hp : 0 < C.L + 0 * x := by simpa using C.L_pos
  filter_upwards [hc.tendsto.eventually_const_lt hp] with t ht
  change _ = C.L + t * x
  rw [oppositeDisplacement_affine, ← he, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.norm_of_nonneg ht.le]

theorem opposite_scaling_ne_zero (hv : v ≠ 0)
    (hy : (oppositeDisplacementVelocity C j v).im = 0)
    (hk₁ : v.1.2 = 0) (hk₂ : v.2.2 = 0) : v.1.1 ≠ 0 ∧ v.2.1 ≠ 0 := by
  obtain ⟨hy₁, hy₂⟩ := opposite_vectors_im_pos C j
  rw [oppositeDisplacementVelocity_im, hk₁, hk₂, zero_mul, zero_mul, sub_zero, sub_zero] at hy
  have hn (ha : v.1.1 = 0) (hb : v.2.1 = 0) : False :=
    hv (Prod.ext (Prod.ext ha hk₁) (Prod.ext hb hk₂))
  constructor
  · intro ha
    rw [ha, zero_mul, zero_add] at hy
    exact hn ha ((mul_eq_zero.mp hy).resolve_right hy₂.ne')
  · intro hb
    rw [hb, zero_mul, add_zero] at hy
    exact hn ((mul_eq_zero.mp hy).resolve_right hy₁.ne') hb

private theorem affine_sum_second_pos {k₁ k₂ p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 ≤ r) (hs : k₁ = 0 → k₂ = 0 → 0 < r) :
    0 < k₁ ^ 2 * p + r + k₂ ^ 2 * q := by
  by_cases h₁ : k₁ = 0
  · rw [h₁, zero_pow (by decide), zero_mul, zero_add]
    by_cases h₂ : k₂ = 0
    · exact add_pos_of_pos_of_nonneg (hs h₁ h₂) (mul_nonneg (sq_nonneg _) hq.le)
    · exact add_pos_of_nonneg_of_pos hr (mul_pos (sq_pos_of_ne_zero h₂) hq)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero h₁) hp) hr)
      (mul_nonneg (sq_nonneg _) hq.le)

theorem MaximalSlackWedge.oppositeCost_second_pos (h : MaximalSlackWedge B N C j)
    (hv : v ≠ 0) (hy : (oppositeDisplacementVelocity C j v).im = 0)
    (hl : |arcLogDeriv h.left.leftTriangle.ω * Real.cot h.left.leftTriangle.p| < 1 ∨ v.1.2 = 0)
    (hr : |arcLogDeriv h.right.rightTriangle.ω * Real.cot h.right.rightTriangle.p| < 1 ∨ v.2.2 = 0)
    (s : Side) : 0 < deriv (deriv (oppositeCost C j s ∘ affineMultipliers v)) 0 := by
  rw [(oppositeCost_derivatives h.left h.right s v).2.2.deriv]
  obtain ⟨hp, hq⟩ := h.outer_lengths_pos s
  refine affine_sum_second_pos hp hq ?_ ?_
  · cases s with
    | upper => exact h.right.rightTriangle.affineArc_second_nonneg _ _ hr
    | lower => exact h.left.leftTriangle.affineArc_second_nonneg _ _ hl
  · intro hk₁ hk₂
    obtain ⟨ha₁, ha₂⟩ := opposite_scaling_ne_zero hv hy hk₁ hk₂
    cases s with
    | upper => exact h.right.rightTriangle.affineArc_second_pos _ _ hr (.inl ha₂)
    | lower => exact h.left.leftTriangle.affineArc_second_pos _ _ hl (.inl ha₁)

end DelaunayChains.SaturatedGates
