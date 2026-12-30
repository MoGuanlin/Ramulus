import DelaunayChains.LimitFigure.ProfileVariation
import DelaunayChains.LimitFigure.LinearSensitivity

namespace DelaunayChains.LimitFigure

open ODEModel Set Filter
open scoped Topology NNReal ContDiff

variable (fig : LimitFigureBounds) {C c x t : ℝ} {K : ℝ≥0}

theorem abs_tFamSlope_le (hC : C ∈ boxI) (hc : c ∈ boxI)
    (hK : LipschitzOnWith K (fun a => fig.tFam a x) boxI) :
    |tFamSlope fig C c x| ≤ K := by
  rw [tFamSlope, slope_def_field, abs_div]
  by_cases he : c = C
  · simp [he]
  rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))]
  simpa only [Real.dist_eq] using hK.dist_le_mul c hc C hC

private theorem tendstoUniformlyOn_variation_of_integral (hC : C ∈ boxI)
    {l : Filter ℝ} {A B Y : ℝ → ℝ → ℝ}
    (hA : TendstoUniformlyOn A (fun u => profilePartial (1, 0, 0) (C, u, fig.tFam C u))
      l (J_anchor fig.H))
    (hB : TendstoUniformlyOn B (fun u => profilePartial (0, 0, 1) (C, u, fig.tFam C u))
      l (J_anchor fig.H))
    (h₀ : Tendsto (fun c => Y c (-fig.H)) l (𝓝 (dotT fig C (-fig.H))))
    (hsol : ∀ᶠ c in l, ContinuousOn (Y c) (J_anchor fig.H) ∧
      ContinuousOn (A c) (J_anchor fig.H) ∧ ContinuousOn (B c) (J_anchor fig.H) ∧
      (∀ u ∈ J_anchor fig.H, |Y c u| ≤ K) ∧
      ∀ x ∈ J_anchor fig.H, ∀ t ∈ J_anchor fig.H, x ≤ t →
        Y c t - Y c x = ∫ u in x..t, A c u + Y c u * B c u) :
    TendstoUniformlyOn Y (profileVariation fig C) l (J_anchor fig.H) := by
  obtain ⟨L, _, hstab⟩ := profileVariation_stability fig hC
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hL⟩ := exists_pos_mul_lt hε L
  obtain ⟨η, hη, hK⟩ := exists_pos_mul_lt hδ (1 + (K : ℝ))
  rw [add_mul, one_mul] at hK
  filter_upwards [hsol, Metric.tendsto_nhds.mp h₀ δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hA η hη,
    Metric.tendstoUniformlyOn_iff.mp hB η hη] with c hc hi ha hb
  obtain ⟨hy, hca, hcb, hbound, hint⟩ := hc
  have herr (u : ℝ) (hu : u ∈ J_anchor fig.H) :
      |A c u + Y c u * B c u - profileVariationRHS fig C u (Y c u)| ≤ δ := by
    have h₁ := ha u hu
    have h₂ := hb u hu
    rw [dist_comm, Real.dist_eq] at h₁ h₂
    rw [profileVariationRHS, add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans ((add_le_add h₁.le ?_).trans hK.le)
    rw [abs_mul]
    exact mul_le_mul (hbound u hu) h₂.le (abs_nonneg _) K.coe_nonneg
  intro t ht
  have h := hstab hy (hca.add (hy.mul hcb)) hint herr t ht
  rw [Real.dist_eq] at hi
  rw [max_eq_left hi.le] at h
  rw [dist_comm, Real.dist_eq]
  exact h.trans_lt hL

theorem tendstoUniformlyOn_tFamSlope (hC : C ∈ boxI) :
    TendstoUniformlyOn (tFamSlope fig C) (profileVariation fig C)
      (𝓝[boxI \ {C}] C) (J_anchor fig.H) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_tFam_level fig
  have hn : 𝓝[boxI \ {C}] C ≤ 𝓝[boxI] C := nhdsWithin_mono _ sdiff_subset
  have hu (v : ℝ × ℝ × ℝ) : TendstoUniformlyOn (profileAverage fig v C)
      (fun u => profilePartial v (C, u, fig.tFam C u)) (𝓝[boxI \ {C}] C) (J_anchor fig.H) :=
    fun s hs => hn (tendstoUniformlyOn_profileAverage fig v hC s hs)
  refine tendstoUniformlyOn_variation_of_integral fig hC (K := K)
    (hu (1, 0, 0)) (hu (0, 0, 1)) (tendsto_tFamSlope_anchor fig hC) ?_
  obtain ⟨U, hU, hcomp, hI, hseg⟩ := exists_profileSegment_nhds fig hC
  filter_upwards [hn hU, eventually_tFamSlope_integral fig hC] with c hc hi
  have hcont (v : ℝ × ℝ × ℝ) :=
    (continuousOn_profileAverage fig v hC hcomp hI hseg).uncurry_left c hc
  exact ⟨continuousOn_tFamSlope_time fig hC (hI hc), hcont _, hcont _,
    fun u hu => abs_tFamSlope_le fig hC (hI hc) (hK u hu), hi⟩

theorem dotT_eq_profileVariation (hC : C ∈ boxI) :
    EqOn (dotT fig C) (profileVariation fig C) (J_anchor fig.H) := by
  intro x hx
  have hd : HasDerivWithinAt (fun c => fig.tFam c x) (profileVariation fig C x) boxI C :=
    hasDerivWithinAt_iff_tendsto_slope.mpr ((tendstoUniformlyOn_tFamSlope fig hC).tendsto_at hx)
  exact hd.derivWithin (uniqueDiffOn_boxI C hC)

theorem tendstoUniformlyOn_tFamSlope_dotT (hC : C ∈ boxI) :
    TendstoUniformlyOn (tFamSlope fig C) (dotT fig C)
      (𝓝[boxI \ {C}] C) (J_anchor fig.H) :=
  (tendstoUniformlyOn_tFamSlope fig hC).congr_right (dotT_eq_profileVariation fig hC).symm

theorem hasDerivWithinAt_tFam_level (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (fun c => fig.tFam c x) (dotT fig C x) boxI C :=
  hasDerivWithinAt_iff_tendsto_slope.mpr ((tendstoUniformlyOn_tFamSlope_dotT fig hC).tendsto_at hx)

theorem hasDerivWithinAt_dotT_time (hC : C ∈ boxI) (ht : t ∈ J_anchor fig.H) :
    HasDerivWithinAt (dotT fig C) (profileVariationRHS fig C t (dotT fig C t))
      (J_anchor fig.H) t := by
  have he := dotT_eq_profileVariation fig hC
  rw [he ht]
  exact (hasDerivWithinAt_profileVariation fig hC ht).congr_of_mem (fun _ hu => he hu) ht

theorem continuousOn_dotT_time (hC : C ∈ boxI) :
    ContinuousOn (dotT fig C) (J_anchor fig.H) :=
  fun _ ht => (hasDerivWithinAt_dotT_time fig hC ht).continuousWithinAt

theorem isLinearVariation_dotT (hC : C ∈ boxI) :
    IsLinearVariation
      (fun u => profilePartial (1, 0, 0) (C, u, fig.tFam C u))
      (fun u => profilePartial (0, 0, 1) (C, u, fig.tFam C u))
      (-fig.H) (g0_center + 1 / 10 ^ 6) (dotT fig C (-fig.H)) (dotT fig C) :=
  ⟨rfl, fun _ ht => hasDerivWithinAt_dotT_time fig hC ht⟩

theorem dotT_integral (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H)
    (ht : t ∈ J_anchor fig.H) (hxt : x ≤ t) :
    dotT fig C t - dotT fig C x = ∫ u in x..t, profileVariationRHS fig C u (dotT fig C u) :=
  (isLinearVariation_dotT fig hC).integral (continuousOn_profilePartial_time fig _ hC)
    (continuousOn_profilePartial_time fig _ hC) hx ht hxt

theorem hasDerivWithinAt_profileRHS_level (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (fun c => odeRHS c x (fig.tFam c x))
      (profileVariationRHS fig C x (dotT fig C x)) boxI C := by
  have hQ := ((fig.htFam_anchor C hC).1 x hx).2.2.1.ne
  have hd := (contDiffAt_profileRHS (n := 1) (p := (C, x, fig.tFam C x)) hQ).differentiableAt_one
  have hp : HasDerivWithinAt (fun c => (c, x, fig.tFam c x)) (1, 0, dotT fig C x) boxI C :=
    (hasDerivWithinAt_id C boxI).prodMk ((hasDerivWithinAt_const C boxI x).prodMk
      (hasDerivWithinAt_tFam_level fig hC hx))
  have he : ((1, 0, dotT fig C x) : ℝ × ℝ × ℝ) =
      (1, 0, 0) + dotT fig C x • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  have h := hd.hasFDerivAt.comp_hasDerivWithinAt_of_eq C hp rfl
  rw [he, map_add, map_smul, smul_eq_mul] at h
  exact h

theorem abs_dotT_le (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H)
    (hK : LipschitzOnWith K (fun a => fig.tFam a x) boxI) :
    |dotT fig C x| ≤ K := by
  have : (𝓝[boxI \ {C}] C).NeBot :=
    accPt_principal_iff_nhdsWithin.mp (uniqueDiffOn_boxI C hC).accPt
  apply le_of_tendsto ((tendstoUniformlyOn_tFamSlope_dotT fig hC).tendsto_at hx).abs
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact abs_tFamSlope_le fig hC hc.1 hK

theorem tendstoUniformlyOn_dotT (hC : C ∈ boxI) :
    TendstoUniformlyOn (dotT fig) (dotT fig C) (𝓝[boxI] C) (J_anchor fig.H) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_tFam_level fig
  have h₀ : ContinuousOn (fun c => dotT fig c (-fig.H)) boxI :=
    (contDiffOn_anchorControl fig).continuousOn_derivWithin uniqueDiffOn_boxI (by simp)
  have hu (v : ℝ × ℝ × ℝ) :=
    tendstoUniformlyOn_profileEval fig (continuousOn_profilePartial fig.H v) hC
  refine (tendstoUniformlyOn_variation_of_integral fig hC (K := K) (Y := dotT fig)
    (hu (1, 0, 0)) (hu (0, 0, 1)) (h₀ C hC) ?_).congr_right
      (dotT_eq_profileVariation fig hC).symm
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact ⟨continuousOn_dotT_time fig hc, continuousOn_profilePartial_time fig _ hc,
    continuousOn_profilePartial_time fig _ hc, fun u hu => abs_dotT_le fig hc hu (hK u hu),
    fun _ hx _ ht => dotT_integral fig hc hx ht⟩

theorem continuousOn_dotT :
    ContinuousOn (Function.uncurry (dotT fig)) (boxI ×ˢ J_anchor fig.H) := by
  rintro ⟨C, x⟩ ⟨hC, hx⟩
  rw [ContinuousWithinAt, nhdsWithin_prod_eq]
  have hu : TendstoUniformlyOn (fun p : ℝ × ℝ => dotT fig p.1) (dotT fig C)
      (𝓝[boxI] C ×ˢ 𝓝[J_anchor fig.H] x) (J_anchor fig.H) :=
    fun _ hs => tendsto_fst.eventually (tendstoUniformlyOn_dotT fig hC _ hs)
  exact hu.tendsto_comp (continuousOn_dotT_time fig hC x hx) tendsto_snd

theorem contDiffOn_tFam_level (hx : x ∈ J_anchor fig.H) :
    ContDiffOn ℝ 1 (fun c => fig.tFam c x) boxI :=
  (contDiffOn_one_iff_derivWithin uniqueDiffOn_boxI).mpr
    ⟨fun _ hc => (hasDerivWithinAt_tFam_level fig hc hx).differentiableWithinAt,
      (continuousOn_dotT fig).uncurry_right x hx⟩

theorem hasContinuousLevelDeriv_tFam :
    HasContinuousLevelDeriv fig.tFam (dotT fig) (J_anchor fig.H) :=
  ⟨continuousOn_tFam fig, fun _ hc _ ht => hasDerivWithinAt_tFam_level fig hc ht,
    continuousOn_dotT fig⟩

theorem contDiffOn_dotT_anchor : ContDiffOn ℝ ∞ (fun c => dotT fig c (-fig.H)) boxI :=
  (contDiffOn_anchorControl fig).derivWithin uniqueDiffOn_boxI (by simp)

theorem anchor_time_lt : -fig.H < g0_center + 1 / 10 ^ 6 := by
  unfold g0_center
  linarith [fig.hH_bounds]

theorem contDiffAt_profilePartial (v : ℝ × ℝ × ℝ) {n : ℕ∞ω} {p : ℝ × ℝ × ℝ}
    (hQ : Q_poly p.1 p.2.1 p.2.2 ≠ 0) : ContDiffAt ℝ n (profilePartial v) p :=
  (contDiffAt_profileRHS (n := n + 1) hQ).fderiv_right_succ.clm_apply contDiffAt_const

theorem hasContinuousLevelDeriv_profileEval {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ profileStrip fig.H, ContDiffAt ℝ 1 f p) :
    HasContinuousLevelDeriv (fun c x => f (c, x, fig.tFam c x))
      (fun c x => fderiv ℝ f (c, x, fig.tFam c x) (1, 0, dotT fig c x)) (J_anchor fig.H) := by
  let P := fun p : ℝ × ℝ => (p.1, p.2, fig.tFam p.1 p.2)
  have hp : ContinuousOn P (boxI ×ˢ J_anchor fig.H) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk (continuousOn_tFam fig))
  have hm : MapsTo P (boxI ×ˢ J_anchor fig.H) (profileStrip fig.H) :=
    fun _ h => mem_profileStrip fig h.1 h.2
  have h₀ : ContinuousOn f (profileStrip fig.H) :=
    fun p h => (hf p h).continuousAt.continuousWithinAt
  have h₁ : ContinuousOn (fderiv ℝ f) (profileStrip fig.H) :=
    fun p h => ((hf p h).continuousAt_fderiv one_ne_zero).continuousWithinAt
  refine ⟨h₀.comp' hp hm, ?_, (h₁.comp' hp hm).clm_apply
    (continuousOn_const.prodMk (continuousOn_const.prodMk (continuousOn_dotT fig)))⟩
  intro c hc u hu
  have hd : HasDerivWithinAt (fun a => (a, u, fig.tFam a u)) (1, 0, dotT fig c u) boxI c :=
    (hasDerivWithinAt_id c boxI).prodMk ((hasDerivWithinAt_const c boxI u).prodMk
      (hasDerivWithinAt_tFam_level fig hc hu))
  exact (hf _ (mem_profileStrip fig hc hu)).differentiableAt_one.hasFDerivAt
    |>.comp_hasDerivWithinAt_of_eq c hd rfl

end DelaunayChains.LimitFigure
