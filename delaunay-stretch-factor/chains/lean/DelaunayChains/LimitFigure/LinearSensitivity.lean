import DelaunayChains.LimitFigure.LinearVariation

namespace DelaunayChains.LimitFigure

open ODEModel Set Filter
open scoped Topology

noncomputable section

def levelSlope (Y : ℝ → ℝ → ℝ) (C c t : ℝ) : ℝ :=
  slope (fun u => Y u t) C c

def levelDeriv (Y : ℝ → ℝ → ℝ) (C t : ℝ) : ℝ :=
  derivWithin (fun c => Y c t) boxI C

structure HasContinuousLevelDeriv (F dF : ℝ → ℝ → ℝ) (J : Set ℝ) : Prop where
  continuousOn : ContinuousOn (Function.uncurry F) (boxI ×ˢ J)
  deriv : ∀ C ∈ boxI, ∀ t ∈ J, HasDerivWithinAt (fun c => F c t) (dF C t) boxI C
  continuousOn_deriv : ContinuousOn (Function.uncurry dF) (boxI ×ˢ J)

variable {A B Y dA dB : ℝ → ℝ → ℝ} {J : Set ℝ} {C c t a b : ℝ} {z : ℝ → ℝ}

theorem continuousOn_levelSlope (hY : ContinuousOn (Function.uncurry Y) (boxI ×ˢ J))
    (hC : C ∈ boxI) (hc : c ∈ boxI) : ContinuousOn (levelSlope Y C c) J := by
  unfold levelSlope
  simp only [slope_def_field]
  exact ((hY.uncurry_left c hc).sub (hY.uncurry_left C hC)).div_const _

namespace HasContinuousLevelDeriv

theorem exists_eq_levelSlope (hA : HasContinuousLevelDeriv A dA J)
    (hC : C ∈ boxI) (hc : c ∈ boxI) (hne : c ≠ C) (ht : t ∈ J) :
    ∃ u ∈ uIcc C c, dA u t = levelSlope A C c t := by
  have step {l r : ℝ} (hl : l ∈ boxI) (hr : r ∈ boxI) (hlt : l < r) :
      ∃ u ∈ uIcc l r, dA u t = levelSlope A l r t := by
    have hi : Icc l r ⊆ boxI := Icc_subset_Icc hl.1 hr.2
    obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope (fun v => A v t) (fun v => dA v t)
      hlt ((hA.continuousOn.uncurry_right t ht).mono hi) (fun v hv =>
        ((hA.deriv v (hi (mem_Icc_of_Ioo hv)) t ht).mono hi).hasDerivAt
          (Icc_mem_nhds hv.1 hv.2))
    exact ⟨u, Icc_subset_uIcc (mem_Icc_of_Ioo hu), by rwa [levelSlope, slope_def_field]⟩
  rcases lt_or_gt_of_ne hne with h | h
  · rw [uIcc_comm, levelSlope, slope_comm]
    exact step hc hC h
  · exact step hC hc h

theorem tendstoUniformlyOn_mul_levelSlope (hA : HasContinuousLevelDeriv A dA J)
    (hJ : IsCompact J) (hY : ContinuousOn (Function.uncurry Y) (boxI ×ˢ J)) (hC : C ∈ boxI) :
    TendstoUniformlyOn (fun c t => Y c t * levelSlope A C c t) (fun t => Y C t * dA C t)
      (𝓝[boxI \ {C}] C) J := by
  let F := fun p : ℝ × ℝ × ℝ => Y p.1 p.2.2 * dA p.2.1 p.2.2
  have hF : ContinuousOn F (boxI ×ˢ boxI ×ˢ J) :=
    (hY.comp' (s := boxI ×ˢ boxI ×ˢ J) (continuousOn_fst.prodMk continuousOn_snd.snd)
      (fun _ h => ⟨h.1, h.2.2⟩)).mul
      (hA.continuousOn_deriv.comp' continuousOn_snd (fun _ h => h.2))
  have hu := (isCompact_Icc.prod (isCompact_Icc.prod hJ)).uniformContinuousOn_of_continuous hF
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds C hδ)]
    with c hc hd
  intro t ht
  obtain ⟨u, hu, he⟩ := hA.exists_eq_levelSlope hC hc.1 hc.2 ht
  rw [← he]
  refine h (C, C, t) ⟨hC, hC, ht⟩ (c, u, t) ⟨hc.1, uIcc_subset_Icc hC hc.1 hu, ht⟩ ?_
  have hdist : dist C c < δ := (dist_comm _ _).trans_lt hd
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
    max_eq_left (Real.dist_left_le_of_mem_uIcc hu)]
  exact hdist

theorem tendstoUniformlyOn_levelSlope (hA : HasContinuousLevelDeriv A dA J)
    (hJ : IsCompact J) (hC : C ∈ boxI) :
    TendstoUniformlyOn (levelSlope A C) (dA C) (𝓝[boxI \ {C}] C) J := by
  simpa only [one_mul] using hA.tendstoUniformlyOn_mul_levelSlope hJ
    (Y := fun _ _ => 1) continuousOn_const hC

end HasContinuousLevelDeriv

theorem isLinearVariation_levelSlope
    (hC : IsLinearVariation (A C) (B C) a b (z C) (Y C))
    (hc : IsLinearVariation (A c) (B c) a b (z c) (Y c)) :
    IsLinearVariation (fun t => levelSlope A C c t + Y c t * levelSlope B C c t)
      (B C) a b (slope z C c) (levelSlope Y C c) := by
  constructor
  · simp only [levelSlope, slope_def_field, hc.initial, hC.initial]
  · intro t ht
    unfold levelSlope
    simp only [slope_def_field]
    convert ((hc.deriv t ht).fun_sub (hC.deriv t ht)).div_const (c - C) using 1
    ring

theorem IsLinearVariation.tendstoUniformlyOn_of_forcing
    {P Q y : ℝ → ℝ} {y₀ : ℝ} {l : Filter ℝ}
    (hy : IsLinearVariation P Q a b y₀ y)
    (hP : ContinuousOn P (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hA : TendstoUniformlyOn A P l (Icc a b)) (hz : Tendsto z l (𝓝 y₀))
    (hs : ∀ᶠ c in l, ContinuousOn (A c) (Icc a b) ∧ IsLinearVariation (A c) Q a b (z c) (Y c)) :
    TendstoUniformlyOn Y y l (Icc a b) := by
  obtain ⟨L, _, hstab⟩ := hy.stability hP hQ
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hL⟩ := exists_pos_mul_lt hε L
  filter_upwards [hs, Metric.tendsto_nhds.mp hz δ hδ, Metric.tendstoUniformlyOn_iff.mp hA δ hδ]
    with c ⟨ha, hc⟩ hi he
  have herr (u : ℝ) (hu : u ∈ Icc a b) :
      |A c u + Y c u * Q u - (P u + Y c u * Q u)| ≤ δ := by
    rw [add_sub_add_right_eq_sub, ← Real.dist_eq, dist_comm]
    exact (he u hu).le
  intro t ht
  have h := hstab hc.continuousOn (ha.add (hc.continuousOn.mul hQ))
    (fun _ hx _ hu => hc.integral ha hQ hx hu) herr t ht
  rw [Real.dist_eq] at hi
  rw [hc.initial, max_eq_left hi.le] at h
  rw [dist_comm, Real.dist_eq]
  exact h.trans_lt hL

theorem tendstoUniformlyOn_linearVariation
    (hA : ContinuousOn (Function.uncurry A) (boxI ×ˢ Icc a b))
    (hB : ContinuousOn (Function.uncurry B) (boxI ×ˢ Icc a b))
    (hs : ∀ c ∈ boxI, IsLinearVariation (A c) (B c) a b (z c) (Y c))
    (hC : C ∈ boxI) (hz : ContinuousWithinAt z boxI C) :
    TendstoUniformlyOn Y (Y C) (𝓝[boxI] C) (Icc a b) := by
  let P := fun c t => A c t + Y C t * B c t
  have hP : ContinuousOn (Function.uncurry P) (boxI ×ˢ Icc a b) :=
    hA.add (((hs C hC).continuousOn.comp' (s := boxI ×ˢ Icc a b)
      continuousOn_snd (fun _ h => h.2)).mul hB)
  have hu := UniformContinuousOn.tendstoUniformlyOn (F := P)
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hP) hC
  obtain ⟨k, hk⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hB
  let K := max k 0
  have hK : 0 ≤ K := le_max_right _ _
  obtain ⟨L, _, hstab⟩ := exists_integral_error_bound a b (K + 1) (by positivity)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hL⟩ := exists_pos_mul_lt hε L
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hz.tendsto δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with c hc hi he
  let w := fun t => Y c t - Y C t
  let f := fun t => P c t - P C t
  have hw : IsLinearVariation f (B c) a b (z c - z C) w := by
    refine ⟨by simp only [w, (hs c hc).initial, (hs C hC).initial], ?_⟩
    intro t ht
    convert ((hs c hc).deriv t ht).fun_sub ((hs C hC).deriv t ht) using 1
    unfold f P w
    ring
  have hf : ContinuousOn f (Icc a b) := (hP.uncurry_left c hc).sub (hP.uncurry_left C hC)
  have herr (t : ℝ) (ht : t ∈ Icc a b) :
      |f t + w t * B c t| ≤ (K + 1) * max δ |w t| := by
    have hb : |B c t| ≤ K := by
      rw [← Real.norm_eq_abs]
      exact (hk (c, t) ⟨hc, ht⟩).trans (le_max_left _ _)
    have hd : |f t| ≤ δ := by
      unfold f
      rw [← Real.dist_eq, dist_comm]
      exact (he t ht).le
    rw [add_mul, one_mul, add_comm (K * _)]
    refine (abs_add_le _ _).trans (add_le_add (hd.trans (le_max_left _ _)) ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul hb (le_max_right _ _) (abs_nonneg _) hK
  intro t ht
  have h := hstab hw.continuousOn
    (fun _ hx _ hu => hw.integral hf (hB.uncurry_left c hc) hx hu) herr t ht
  rw [Real.dist_eq] at hi
  rw [hw.initial, max_eq_left hi.le] at h
  rw [dist_comm, Real.dist_eq]
  exact h.trans_lt hL

theorem continuousOn_linearVariation
    (hA : ContinuousOn (Function.uncurry A) (boxI ×ˢ Icc a b))
    (hB : ContinuousOn (Function.uncurry B) (boxI ×ˢ Icc a b))
    (hs : ∀ c ∈ boxI, IsLinearVariation (A c) (B c) a b (z c) (Y c))
    (hz : ContinuousOn z boxI) : ContinuousOn (Function.uncurry Y) (boxI ×ˢ Icc a b) := by
  rintro ⟨C, t⟩ ⟨hC, ht⟩
  rw [ContinuousWithinAt, nhdsWithin_prod_eq]
  have hu := tendstoUniformlyOn_linearVariation hA hB hs hC (hz C hC)
  have hv : TendstoUniformlyOn (fun p : ℝ × ℝ => Y p.1) (Y C)
      (𝓝[boxI] C ×ˢ 𝓝[Icc a b] t) (Icc a b) := fun _ h => tendsto_fst.eventually (hu _ h)
  exact hv.tendsto_comp ((hs C hC).continuousOn t ht) tendsto_snd

section Differentiation

variable (hA : HasContinuousLevelDeriv A dA (Icc a b))
  (hB : HasContinuousLevelDeriv B dB (Icc a b))
  (hY : ContinuousOn (Function.uncurry Y) (boxI ×ˢ Icc a b))
  (hs : ∀ c ∈ boxI, IsLinearVariation (A c) (B c) a b (z c) (Y c))
  {dz : ℝ}

include hA hB hY in
theorem continuousOn_levelForcing :
    ContinuousOn (Function.uncurry fun c t => dA c t + Y c t * dB c t) (boxI ×ˢ Icc a b) :=
  hA.continuousOn_deriv.add (hY.mul hB.continuousOn_deriv)

include hA hB hY hs

theorem IsLinearVariation.tendstoUniformlyOn_levelSlope (hC : C ∈ boxI)
    (hz : HasDerivWithinAt z dz boxI C) {v : ℝ → ℝ}
    (hv : IsLinearVariation (fun t => dA C t + Y C t * dB C t) (B C) a b dz v) :
    TendstoUniformlyOn (levelSlope Y C) v (𝓝[boxI \ {C}] C) (Icc a b) := by
  have hf := (hA.tendstoUniformlyOn_levelSlope isCompact_Icc hC).add
    (hB.tendstoUniformlyOn_mul_levelSlope isCompact_Icc hY hC)
  refine hv.tendstoUniformlyOn_of_forcing
    ((continuousOn_levelForcing hA hB hY).uncurry_left C hC)
    (hB.continuousOn.uncurry_left C hC) hf (hasDerivWithinAt_iff_tendsto_slope.mp hz) ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact ⟨(continuousOn_levelSlope hA.continuousOn hC hc.1).add
    ((hY.uncurry_left c hc.1).mul (continuousOn_levelSlope hB.continuousOn hC hc.1)),
    isLinearVariation_levelSlope (hs C hC) (hs c hc.1)⟩

theorem isLinearVariation_levelDeriv (hab : a ≤ b) (hC : C ∈ boxI)
    (hz : HasDerivWithinAt z dz boxI C) :
    IsLinearVariation (fun t => dA C t + Y C t * dB C t) (B C) a b dz (levelDeriv Y C) := by
  obtain ⟨v, hv⟩ := IsLinearVariation.exists_solution dz hab
    ((continuousOn_levelForcing hA hB hY).uncurry_left C hC)
    (hB.continuousOn.uncurry_left C hC)
  have hu := hv.tendstoUniformlyOn_levelSlope hA hB hY hs hC hz
  have he : EqOn (levelDeriv Y C) v (Icc a b) := by
    intro t ht
    have hd : HasDerivWithinAt (fun c => Y c t) (v t) boxI C :=
      hasDerivWithinAt_iff_tendsto_slope.mpr (hu.tendsto_at ht)
    exact hd.derivWithin (uniqueDiffOn_boxI C hC)
  refine ⟨(he (left_mem_Icc.mpr hab)).trans hv.initial, fun t ht => ?_⟩
  rw [he ht]
  exact (hv.deriv t ht).congr_of_mem (fun _ hu => he hu) ht

theorem hasDerivWithinAt_linearVariation (hab : a ≤ b) (hC : C ∈ boxI)
    (hz : HasDerivWithinAt z dz boxI C) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun c => Y c t) (levelDeriv Y C t) boxI C := by
  have hv := isLinearVariation_levelDeriv hA hB hY hs hab hC hz
  exact hasDerivWithinAt_iff_tendsto_slope.mpr
    ((hv.tendstoUniformlyOn_levelSlope hA hB hY hs hC hz).tendsto_at ht)

theorem hasDerivWithinAt_linearVariation_velocity (hab : a ≤ b) (hC : C ∈ boxI)
    (hz : HasDerivWithinAt z dz boxI C) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun c => A c t + Y c t * B c t)
      (dA C t + Y C t * dB C t + levelDeriv Y C t * B C t) boxI C := by
  have hd := hasDerivWithinAt_linearVariation hA hB hY hs hab hC hz ht
  convert (hA.deriv C hC t ht).add (hd.mul (hB.deriv C hC t ht)) using 1
  ring

theorem hasContinuousLevelDeriv_linearVariation (hab : a ≤ b) {z' : ℝ → ℝ}
    (hz : ∀ c ∈ boxI, HasDerivWithinAt z (z' c) boxI c) (hz' : ContinuousOn z' boxI) :
    HasContinuousLevelDeriv Y (levelDeriv Y) (Icc a b) := by
  refine ⟨hY, fun _ hc _ ht => hasDerivWithinAt_linearVariation hA hB hY hs hab hc (hz _ hc) ht,
    continuousOn_linearVariation (continuousOn_levelForcing hA hB hY) hB.continuousOn ?_ hz'⟩
  exact fun _ hc => isLinearVariation_levelDeriv hA hB hY hs hab hc (hz _ hc)

end Differentiation

end

end DelaunayChains.LimitFigure
