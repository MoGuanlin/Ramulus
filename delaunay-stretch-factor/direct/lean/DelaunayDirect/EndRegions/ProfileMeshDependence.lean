import DelaunayDirect.EndRegions.ProfileDependence

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Filter Metric Real Set Topology

variable {a t m ρ l u B c d r v : ℝ} {x Z : ℝ → ℝ} {V : ℝ → ℝ → ℝ}

lemma profileHc_le_three {p : ℝ} (r : ℝ) (hp : p ∈ Ioo (0.05 : ℝ) 0.8) :
    |profileHc r p| ≤ 3 := by
  have hp₀ : 0 ≤ p := le_trans (by norm_num) hp.1.le
  have hs := pow_le_pow_left₀ hp₀ hp.2.le 2
  have hden : 0 < 1 - p ^ 2 := by linarith only [hs]
  have h₁ : |-p * cos r / 2| ≤ 1 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hp₀, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hp.2, mul_le_mul_of_nonneg_left (abs_cos_le_one r) hp₀]
  have h₂ : |p ^ 2 * sin r / (1 - p ^ 2)| ≤ 2 := by
    rw [abs_div, abs_mul, abs_sq, abs_of_pos hden, div_le_iff₀ hden]
    linarith only [hs, mul_le_mul_of_nonneg_left (abs_sin_le_one r) (sq_nonneg p)]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))

namespace IsProfileMeshBox

variable (h : IsProfileMeshBox t m ρ l u B) (ha : IsCosineRoot a) (ht : t ∈ domExt a)

include h ha ht

lemma level_bound (hc : c ∈ boxI) (hr : r ∈ profileCell t)
    (hv : v ∈ closedBall m (ρ + 0.0009)) : |profileHc r (odeP c r v)| ≤ 3 :=
  profileHc_le_three r (Ioo_subset_Ioo h.lo.le h.hi.le (h.bracket ha ht hc hr hv))

variable (hx : dist (x profileRef) m ≤ ρ)
    (hdx : ∀ e ∈ boxI, HasDerivWithinAt x (Z e) boxI e) (hz : ∀ e ∈ boxI, |Z e| ≤ 40)
    (he : ∀ e ∈ boxI, V e t = x e)
    (hV : ∀ e ∈ boxI, IsIntegralCurveOn (V e) (odeRHS e) (profileCell t))

include hx hdx hz he hV

theorem solution_dist_le (hc : c ∈ boxI) (hd : d ∈ boxI) (hr : r ∈ profileCell t) :
    dist (V c r) (V d r) ≤ 41 * |c - d| := by
  have hs := profile_level_dist_le (convex_Icc _ _) hdx hz hc hd
  rw [Real.dist_eq] at hs
  have hdist := profile_solution_dist_le (fun _ h' => h.tube ha ht h')
    (fun _ h' => h.entry_margin hx hdx hz h') he hV (convex_Icc _ _) h.pos
    (fun _ h' _ hr' => regular ha ht h' hr') (fun _ h' _ hr' _ hv => h.level_bound ha ht h' hr' hv)
    hc hd hr
  refine hdist.trans ?_
  rw [add_sub_cancel_left, div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 11 * (1 / 1024))]
  linarith only [hs, abs_nonneg (c - d)]

theorem solution_uniformContinuousOn :
    UniformContinuousOn (Function.uncurry V) (boxI ×ˢ profileCell t) := by
  have hk : IsCompact (boxI ×ˢ profileCell t) := isCompact_Icc.prod isCompact_Icc
  apply hk.uniformContinuousOn_of_continuous
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ 41
    (fun e h' => (hV e h').continuousOn) ?_
  intro r hr
  refine LipschitzOnWith.of_dist_le_mul fun c hc d hd => ?_
  rw [NNReal.coe_ofNat, Real.dist_eq c d]
  exact h.solution_dist_le ha ht hx hdx hz he hV hc hd hr

theorem solution_tendstoUniformlyOn (hc : c ∈ boxI) :
    TendstoUniformlyOn V (V c) (𝓝[boxI] c) (profileCell t) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hl : ContinuousWithinAt (fun d : ℝ => 41 * |c - d|) boxI c := by fun_prop
  have hnear : ∀ᶠ d in 𝓝[boxI] c, 41 * |c - d| < ε :=
    hl (Iio_mem_nhds (by simpa using hε))
  filter_upwards [self_mem_nhdsWithin, hnear] with d hd hδ r hr
  exact (h.solution_dist_le ha ht hx hdx hz he hV hc hd hr).trans_lt hδ

theorem abs_profileQuotient_le (hc : c ∈ boxI) (hd : d ∈ boxI) (hne : d ≠ c)
    (hr : r ∈ profileCell t) : |profileQuotient V c d r| ≤ 41 := by
  rw [profileQuotient_apply, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne)),
    ← Real.dist_eq]
  exact h.solution_dist_le ha ht hx hdx hz he hV hd hc hr

end IsProfileMeshBox

end DelaunayDirect.EndRegions
