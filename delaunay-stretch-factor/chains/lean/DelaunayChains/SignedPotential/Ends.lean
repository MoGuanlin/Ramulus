import DelaunayChains.SignedPotential.SlideUpper

namespace DelaunayChains.SignedPotential

open ODEModel Interfaces Set Filter Real
open scoped Topology

variable {σ : Bool} {γ ψ θ u : ℝ}

theorem arcPosition_in_zero (side σ : Bool) (γ : ℝ) :
    arcPosition side σ γ γ 0 = 0 := by
  simp [arcPosition, normalAngle]

theorem arcPosition_out_pi (side σ : Bool) (γ : ℝ) :
    arcPosition side σ γ (-γ) π = π + signVal side * 2 * γ := by
  simp only [arcPosition, normalAngle, sin_pi, mul_zero, sub_zero]
  ring

theorem signedDomain_in (h : SignedDomain σ γ γ θ) (hu : u ∈ Ioc 0 θ) :
    SignedDomain σ γ γ u := by
  have hθ := Ioo_subset_Icc_self (signedDomain_angles h).2.2
  have hu' : u ∈ Icc 0 π := ⟨hu.1.le, hu.2.trans hθ.2⟩
  refine signedDomain_iff_arcPosition.mpr fun side => ?_
  have hm := strictMonoOn_arcPosition side σ γ γ
  have hpos := hm (left_mem_Icc.mpr pi_pos.le) hu' hu.1
  rw [arcPosition_in_zero] at hpos
  exact ⟨hpos, (hm.monotoneOn hu' hθ hu.2).trans_lt (signedDomain_iff_arcPosition.mp h side).2⟩

theorem signedDomain_out (h : SignedDomain σ γ (-γ) θ) (hu : u ∈ Ico θ π) :
    SignedDomain σ γ (-γ) u := by
  have hθ := Ioo_subset_Icc_self (signedDomain_angles h).2.2
  have hu' : u ∈ Icc 0 π := ⟨hθ.1.trans hu.1, hu.2.le⟩
  refine signedDomain_iff_arcPosition.mpr fun side => ?_
  have hm := strictMonoOn_arcPosition side σ γ (-γ)
  have hlt := hm hu' (right_mem_Icc.mpr pi_pos.le) hu.2
  rw [arcPosition_out_pi] at hlt
  exact ⟨(signedDomain_iff_arcPosition.mp h side).1.trans_le (hm.monotoneOn hθ hu' hu.1), hlt⟩

variable {a : ℝ} {s : Set ℝ}

private theorem tendsto_sin_mul_of_bound {g : ℝ → ℝ} {K : ℝ}
    (ha : sin a = 0) (hg : ∀ᶠ u in 𝓝[s] a, |g u| ≤ K) :
    Tendsto (fun u => sin u * g u) (𝓝[s] a) (𝓝 0) := by
  have ht : Tendsto sin (𝓝[s] a) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_sin.tendsto' a 0 ha)
  refine ht.zero_mul_isBoundedUnder_le ⟨K, eventually_map.mpr ?_⟩
  simpa only [Function.comp_apply, Real.norm_eq_abs] using hg

theorem tendsto_crossingOffset_of_sin_eq_zero (ha : sin a = 0)
    (h : ∀ᶠ u in 𝓝[s] a, SignedDomain σ γ ψ u) :
    Tendsto (crossingOffset σ γ ψ) (𝓝[s] a) (𝓝 (-cos a * cos ψ)) := by
  have hz : Tendsto (fun u => sin u * crossingHeight σ γ ψ u) (𝓝[s] a) (𝓝 0) :=
    tendsto_sin_mul_of_bound ha (h.mono fun _ hu => (crossingHeight_abs_lt_one hu).le)
  have hp : Tendsto (signedAngle σ ψ) (𝓝[s] a) (𝓝 (signedAngle σ ψ a)) :=
    (hasDerivAt_signedAngle σ ψ a).continuousAt.continuousWithinAt
  have hcp : cos (signedAngle σ ψ a) = cos ψ := by
    cases σ <;> simp [signedAngle, normalAngle, signVal, ha]
  have hc : Tendsto cos (𝓝[s] a) (𝓝 (cos a)) := continuous_cos.continuousWithinAt
  have hx := (hc.neg.mul ((continuous_cos.tendsto _).comp hp)).add
    (hz.mul ((continuous_sin.tendsto _).comp hp))
  rw [hcp, zero_mul, add_zero] at hx
  exact hx

variable {S : ShootingBounds} (B : BoxBounds S)

theorem tendsto_H_of_sin_eq_zero (ha : sin a = 0)
    (h : ∀ᶠ u in 𝓝[s] a, SignedDomain σ γ ψ u) :
    Tendsto (H B σ γ ψ) (𝓝[s] a) (𝓝 (L_pi2 - a + S.C * (-cos a * cos ψ))) := by
  obtain ⟨K, hK⟩ := bounded_f B
  have hf : Tendsto (fun u => sin u * f B (cos u) (crossingHeight σ γ ψ u))
      (𝓝[s] a) (𝓝 0) := by
    refine tendsto_sin_mul_of_bound (K := K) ha ?_
    filter_upwards [h] with u hu
    exact hK _ (cos_mem_Icc u) _ (abs_le.mp (crossingHeight_abs_lt_one hu).le)
  have ht : Tendsto id (𝓝[s] a) (𝓝 a) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hx := tendsto_crossingOffset_of_sin_eq_zero ha h
  have hlim := ((ht.const_sub L_pi2).add (hx.const_mul S.C)).sub hf
  rw [sub_zero] at hlim
  exact hlim

theorem tendsto_H_in (h : SignedDomain σ γ γ θ) :
    Tendsto (H B σ γ γ) (𝓝[>] 0) (𝓝 (L_pi2 - S.C * cos γ)) := by
  have hadm : ∀ᶠ u in 𝓝[>] (0 : ℝ), SignedDomain σ γ γ u := by
    filter_upwards [Ioc_mem_nhdsGT (signedDomain_angles h).2.2.1] with u hu
    exact signedDomain_in h hu
  have hlim := tendsto_H_of_sin_eq_zero B sin_zero hadm
  rw [sub_zero, cos_zero, neg_one_mul, mul_neg, ← sub_eq_add_neg] at hlim
  exact hlim

theorem tendsto_H_out (h : SignedDomain σ γ (-γ) θ) :
    Tendsto (H B σ γ (-γ)) (𝓝[<] π) (𝓝 (S.C * cos γ - L_pi2)) := by
  have hadm : ∀ᶠ u in 𝓝[<] π, SignedDomain σ γ (-γ) u := by
    filter_upwards [Ico_mem_nhdsLT (signedDomain_angles h).2.2.2] with u hu
    exact signedDomain_out h hu
  have hlim := tendsto_H_of_sin_eq_zero B sin_pi hadm
  have hL : L_pi2 - π = -L_pi2 := by
    unfold L_pi2
    ring
  rw [cos_pi, neg_neg, one_mul, cos_neg, hL, neg_add_eq_sub] at hlim
  exact hlim

theorem ends_in (σ : Bool) (γ θ : ℝ) (h : SignedDomain σ γ γ θ) :
    L_pi2 - S.C * cos γ ≤ H B σ γ γ θ := by
  refine le_of_tendsto (tendsto_H_in B h) ?_
  filter_upwards [Ioc_mem_nhdsGT (signedDomain_angles h).2.2.1] with u hu
  exact one_sign B σ γ γ u θ (signedDomain_in h hu) h hu.2

theorem ends_out (σ : Bool) (γ θ : ℝ) (h : SignedDomain σ γ (-γ) θ) :
    H B σ γ (-γ) θ ≤ S.C * cos γ - L_pi2 := by
  refine ge_of_tendsto (tendsto_H_out B h) ?_
  filter_upwards [Ico_mem_nhdsLT (signedDomain_angles h).2.2.2] with u hu
  exact one_sign B σ γ (-γ) θ u h (signedDomain_out h hu) hu.1

end DelaunayChains.SignedPotential
