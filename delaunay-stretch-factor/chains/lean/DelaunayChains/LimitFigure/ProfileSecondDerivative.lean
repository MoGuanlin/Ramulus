import DelaunayChains.LimitFigure.ProfileDerivative

namespace DelaunayChains.LimitFigure

open ODEModel Set Filter
open scoped Topology ContDiff

noncomputable section

variable (fig : LimitFigureBounds) {C x t : ℝ}

def dotProfilePartial (v : ℝ × ℝ × ℝ) (C x : ℝ) : ℝ :=
  fderiv ℝ (profilePartial v) (C, x, fig.tFam C x) (1, 0, dotT fig C x)

theorem hasContinuousLevelDeriv_profilePartial (v : ℝ × ℝ × ℝ) :
    HasContinuousLevelDeriv (fun c x => profilePartial v (c, x, fig.tFam c x))
      (dotProfilePartial fig v) (J_anchor fig.H) := by
  apply hasContinuousLevelDeriv_profileEval
  intro p hp
  have hQ : Q_poly p.1 p.2.1 p.2.2 < 0 := hp.2.trans_lt (by norm_num)
  exact contDiffAt_profilePartial v hQ.ne

def profileSecondForcing (C x : ℝ) : ℝ :=
  dotProfilePartial fig (1, 0, 0) C x + dotT fig C x * dotProfilePartial fig (0, 0, 1) C x

theorem continuousOn_profileSecondForcing :
    ContinuousOn (Function.uncurry (profileSecondForcing fig)) (boxI ×ˢ J_anchor fig.H) :=
  continuousOn_levelForcing (hasContinuousLevelDeriv_profilePartial fig (1, 0, 0))
    (hasContinuousLevelDeriv_profilePartial fig (0, 0, 1)) (continuousOn_dotT fig)

theorem profileSecondForcing_eq (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    profileSecondForcing fig C x = fderiv ℝ (fderiv ℝ profileRHS) (C, x, fig.tFam C x)
      (1, 0, dotT fig C x) (1, 0, dotT fig C x) := by
  let p := (C, x, fig.tFam C x)
  let d : ℝ × ℝ × ℝ := (1, 0, dotT fig C x)
  have hQ := ((fig.htFam_anchor C hC).1 x hx).2.2.1.ne
  have hd := (contDiffAt_profileRHS (n := 1 + 1) (p := p) hQ).fderiv_right_succ.differentiableAt_one
  have he (v : ℝ × ℝ × ℝ) :
      dotProfilePartial fig v C x = fderiv ℝ (fderiv ℝ profileRHS) p d v := by
    unfold dotProfilePartial profilePartial
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp [d, p]
  have hv : (1, 0, 0) + dotT fig C x • ((0, 0, 1) : ℝ × ℝ × ℝ) = d := by
    ext <;> simp [d]
  rw [profileSecondForcing, he, he, ← smul_eq_mul, ← map_smul, ← map_add, hv]

def ddotT : ℝ → ℝ → ℝ := levelDeriv (dotT fig)

theorem hasDerivWithinAt_dotT_anchor (hC : C ∈ boxI) :
    HasDerivWithinAt (fun c => dotT fig c (-fig.H)) (ddotT fig C (-fig.H)) boxI C :=
  ((contDiffOn_dotT_anchor fig).differentiableOn (by simp) C hC).hasDerivWithinAt

theorem isLinearVariation_ddotT (hC : C ∈ boxI) :
    IsLinearVariation (profileSecondForcing fig C)
      (fun u => profilePartial (0, 0, 1) (C, u, fig.tFam C u))
      (-fig.H) (g0_center + 1 / 10 ^ 6) (ddotT fig C (-fig.H)) (ddotT fig C) :=
  isLinearVariation_levelDeriv (hasContinuousLevelDeriv_profilePartial fig (1, 0, 0))
    (hasContinuousLevelDeriv_profilePartial fig (0, 0, 1)) (continuousOn_dotT fig)
    (fun _ hc => isLinearVariation_dotT fig hc) (anchor_time_lt fig).le hC
    (hasDerivWithinAt_dotT_anchor fig hC)

theorem tendstoUniformlyOn_dotTSlope (hC : C ∈ boxI) :
    TendstoUniformlyOn (levelSlope (dotT fig) C) (ddotT fig C)
      (𝓝[boxI \ {C}] C) (J_anchor fig.H) :=
  (isLinearVariation_ddotT fig hC).tendstoUniformlyOn_levelSlope
    (hasContinuousLevelDeriv_profilePartial fig (1, 0, 0))
    (hasContinuousLevelDeriv_profilePartial fig (0, 0, 1)) (continuousOn_dotT fig)
    (fun _ hc => isLinearVariation_dotT fig hc) hC (hasDerivWithinAt_dotT_anchor fig hC)

theorem hasContinuousLevelDeriv_dotT :
    HasContinuousLevelDeriv (dotT fig) (ddotT fig) (J_anchor fig.H) :=
  hasContinuousLevelDeriv_linearVariation (hasContinuousLevelDeriv_profilePartial fig (1, 0, 0))
    (hasContinuousLevelDeriv_profilePartial fig (0, 0, 1)) (continuousOn_dotT fig)
    (fun _ hc => isLinearVariation_dotT fig hc) (anchor_time_lt fig).le
    (z' := fun c => ddotT fig c (-fig.H)) (fun _ hc => hasDerivWithinAt_dotT_anchor fig hc)
    ((contDiffOn_dotT_anchor fig).continuousOn_derivWithin uniqueDiffOn_boxI (by simp))

theorem hasDerivWithinAt_dotT_level (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (fun c => dotT fig c x) (ddotT fig C x) boxI C :=
  (hasContinuousLevelDeriv_dotT fig).deriv C hC x hx

theorem continuousOn_ddotT :
    ContinuousOn (Function.uncurry (ddotT fig)) (boxI ×ˢ J_anchor fig.H) :=
  (hasContinuousLevelDeriv_dotT fig).continuousOn_deriv

theorem tendstoUniformlyOn_ddotT (hC : C ∈ boxI) :
    TendstoUniformlyOn (ddotT fig) (ddotT fig C) (𝓝[boxI] C) (J_anchor fig.H) :=
  UniformContinuousOn.tendstoUniformlyOn
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuousOn_ddotT fig)) hC

def profileSecondVariationRHS (C x z : ℝ) : ℝ :=
  profileSecondForcing fig C x + z * profilePartial (0, 0, 1) (C, x, fig.tFam C x)

theorem hasDerivWithinAt_ddotT_time (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (ddotT fig C) (profileSecondVariationRHS fig C x (ddotT fig C x))
      (J_anchor fig.H) x :=
  (isLinearVariation_ddotT fig hC).deriv x hx

theorem ddotT_integral (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H)
    (ht : t ∈ J_anchor fig.H) (hxt : x ≤ t) :
    ddotT fig C t - ddotT fig C x =
      ∫ u in x..t, profileSecondVariationRHS fig C u (ddotT fig C u) :=
  (isLinearVariation_ddotT fig hC).integral
    ((continuousOn_profileSecondForcing fig).uncurry_left C hC)
    (continuousOn_profilePartial_time fig _ hC) hx ht hxt

theorem ddotT_unique (hC : C ∈ boxI) {y : ℝ → ℝ} (h₀ : y (-fig.H) = ddotT fig C (-fig.H))
    (hd : ∀ u ∈ J_anchor fig.H,
      HasDerivWithinAt y (profileSecondVariationRHS fig C u (y u)) (J_anchor fig.H) u) :
    EqOn y (ddotT fig C) (J_anchor fig.H) :=
  (isLinearVariation_ddotT fig hC).unique
    ((continuousOn_profileSecondForcing fig).uncurry_left C hC)
    (continuousOn_profilePartial_time fig _ hC) ⟨h₀, hd⟩

theorem hasContinuousLevelDeriv_profileVariationRHS :
    HasContinuousLevelDeriv (fun c x => profileVariationRHS fig c x (dotT fig c x))
      (fun c x => profileSecondVariationRHS fig c x (ddotT fig c x)) (J_anchor fig.H) := by
  have hA := hasContinuousLevelDeriv_profilePartial fig (1, 0, 0)
  have hB := hasContinuousLevelDeriv_profilePartial fig (0, 0, 1)
  refine ⟨hA.continuousOn.add ((continuousOn_dotT fig).mul hB.continuousOn), ?_,
    (continuousOn_profileSecondForcing fig).add ((continuousOn_ddotT fig).mul hB.continuousOn)⟩
  intro c hc u hu
  exact hasDerivWithinAt_linearVariation_velocity hA hB (continuousOn_dotT fig)
    (fun _ ha => isLinearVariation_dotT fig ha) (anchor_time_lt fig).le hc
    (hasDerivWithinAt_dotT_anchor fig hc) hu

theorem HasContinuousLevelDeriv.contDiffOn_level {A dA : ℝ → ℝ → ℝ} {J : Set ℝ}
    (hA : HasContinuousLevelDeriv A dA J) (hx : x ∈ J) :
    ContDiffOn ℝ 1 (fun c => A c x) boxI :=
  (contDiffOn_one_iff_derivWithin uniqueDiffOn_boxI).mpr
    ⟨fun c hc => (hA.deriv c hc x hx).differentiableWithinAt,
      (hA.continuousOn_deriv.uncurry_right x hx).congr fun c hc =>
        (hA.deriv c hc x hx).derivWithin (uniqueDiffOn_boxI c hc)⟩

theorem contDiffOn_tFam_level_two (hx : x ∈ J_anchor fig.H) :
    ContDiffOn ℝ 2 (fun c => fig.tFam c x) boxI :=
  (contDiffOn_succ_iff_derivWithin (n := 1) uniqueDiffOn_boxI).mpr
    ⟨(contDiffOn_tFam_level fig hx).differentiableOn one_ne_zero, by simp,
      (hasContinuousLevelDeriv_dotT fig).contDiffOn_level hx⟩

theorem contDiffOn_profileRHS_level_two (hx : x ∈ J_anchor fig.H) :
    ContDiffOn ℝ 2 (fun c => odeRHS c x (fig.tFam c x)) boxI := by
  have hd (c) (hc : c ∈ boxI) := hasDerivWithinAt_profileRHS_level fig hc hx
  exact (contDiffOn_succ_iff_derivWithin (n := 1) uniqueDiffOn_boxI).mpr
    ⟨fun c hc => (hd c hc).differentiableWithinAt, by simp,
      ((hasContinuousLevelDeriv_profileVariationRHS fig).contDiffOn_level hx).congr
        fun c hc => (hd c hc).derivWithin (uniqueDiffOn_boxI c hc)⟩

end

end DelaunayChains.LimitFigure
