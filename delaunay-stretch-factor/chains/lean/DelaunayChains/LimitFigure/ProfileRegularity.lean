import DelaunayChains.LimitFigure.LevelRegularity
import DelaunayChains.LimitFigure.ProfileDerivative

namespace DelaunayChains.LimitFigure

open ODEModel Set
open scoped ContDiff Topology

noncomputable section

variable (fig : LimitFigureBounds) {n : ℕ} {C x : ℝ}

theorem levelRegular_profileEval_of_tFam (ht : LevelRegular n fig.tFam (J_anchor fig.H))
    {f : ℝ × ℝ × ℝ → ℝ} (hf : ∀ p ∈ profileStrip fig.H, ContDiffAt ℝ n f p) :
    LevelRegular n (fun c u => f (c, u, fig.tFam c u)) (J_anchor fig.H) := by
  induction n generalizing f with
  | zero =>
    have hc : ContinuousOn f (profileStrip fig.H) :=
      fun p hp => (hf p hp).continuousAt.continuousWithinAt
    exact hc.comp' (continuousOn_fst.prodMk (continuousOn_snd.prodMk ht.continuousOn))
      (fun _ h => mem_profileStrip fig h.1 h.2)
  | succ n ih =>
    simp only [Nat.cast_succ] at hf
    have hp (v : ℝ × ℝ × ℝ) :
        LevelRegular n (fun c u => fderiv ℝ f (c, u, fig.tFam c u) v) (J_anchor fig.H) :=
      ih ht.of_succ (f := fun p => fderiv ℝ f p v) fun p h =>
        (hf p h).fderiv_right_succ.clm_apply contDiffAt_const
    have hd : LevelRegular n (dotT fig) (J_anchor fig.H) :=
      (LevelRegular.succ_iff_levelDeriv.mp ht).2
    refine ⟨_, hasContinuousLevelDeriv_profileEval fig (fun p h => (hf p h).of_le le_add_self),
      ((hp (1, 0, 0)).add (hd.mul (hp (0, 0, 1)))).congr ?_⟩
    intro c _ u _
    have he : ((1, 0, dotT fig c u) : ℝ × ℝ × ℝ) =
        (1, 0, 0) + dotT fig c u • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
      ext <;> simp
    rw [he, map_add, map_smul, smul_eq_mul]

theorem levelRegular_profilePartial_of_tFam (ht : LevelRegular n fig.tFam (J_anchor fig.H))
    (v : ℝ × ℝ × ℝ) :
    LevelRegular n (fun c u => profilePartial v (c, u, fig.tFam c u)) (J_anchor fig.H) := by
  apply levelRegular_profileEval_of_tFam fig ht
  intro p hp
  have hQ : Q_poly p.1 p.2.1 p.2.2 < 0 := hp.2.trans_lt (by norm_num)
  exact contDiffAt_profilePartial v hQ.ne

theorem levelRegular_dotT_of_tFam (ht : LevelRegular n fig.tFam (J_anchor fig.H)) :
    LevelRegular n (dotT fig) (J_anchor fig.H) :=
  levelRegular_linearVariation (anchor_time_lt fig).le
    (levelRegular_profilePartial_of_tFam fig ht (1, 0, 0))
    (levelRegular_profilePartial_of_tFam fig ht (0, 0, 1))
    (fun _ hc => isLinearVariation_dotT fig hc) (contDiffOn_infty.mp (contDiffOn_dotT_anchor fig) n)

theorem levelRegular_tFam (n : ℕ) : LevelRegular n fig.tFam (J_anchor fig.H) := by
  induction n with
  | zero => exact continuousOn_tFam fig
  | succ n ih =>
    exact ⟨_, hasContinuousLevelDeriv_tFam fig, levelRegular_dotT_of_tFam fig ih⟩

theorem levelRegular_profileEval (n : ℕ) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ profileStrip fig.H, ContDiffAt ℝ ∞ f p) :
    LevelRegular n (fun c u => f (c, u, fig.tFam c u)) (J_anchor fig.H) :=
  levelRegular_profileEval_of_tFam fig (levelRegular_tFam fig n)
    (fun p hp => contDiffAt_infty.mp (hf p hp) n)

theorem levelRegular_profileRHS (n : ℕ) :
    LevelRegular n (fun c u => odeRHS c u (fig.tFam c u)) (J_anchor fig.H) := by
  apply levelRegular_profileEval fig n (f := profileRHS)
  intro p hp
  have hQ : Q_poly p.1 p.2.1 p.2.2 < 0 := hp.2.trans_lt (by norm_num)
  exact contDiffAt_profileRHS hQ.ne

theorem contDiffOn_tFam_level_infty (hx : x ∈ J_anchor fig.H) :
    ContDiffOn ℝ ∞ (fun c => fig.tFam c x) boxI :=
  contDiffOn_infty.mpr fun n => (levelRegular_tFam fig n).contDiffOn_level hx

theorem contDiffOn_profileRHS_level_infty (hx : x ∈ J_anchor fig.H) :
    ContDiffOn ℝ ∞ (fun c => odeRHS c x (fig.tFam c x)) boxI :=
  contDiffOn_infty.mpr fun n => (levelRegular_profileRHS fig n).contDiffOn_level hx

theorem continuousOn_iteratedDerivWithin_tFam (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin n (fun c => fig.tFam c p.2) boxI p.1)
      (boxI ×ˢ J_anchor fig.H) :=
  (levelRegular_tFam fig n).continuousOn_iteratedDerivWithin

theorem continuousOn_iteratedDerivWithin_profileRHS (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ =>
      iteratedDerivWithin n (fun c => odeRHS c p.2 (fig.tFam c p.2)) boxI p.1)
      (boxI ×ˢ J_anchor fig.H) :=
  (levelRegular_profileRHS fig n).continuousOn_iteratedDerivWithin

theorem isLinearVariation_iteratedDerivWithin_tFam (n : ℕ) (hC : C ∈ boxI) :
    IsLinearVariation
      (iteratedLevelForcing n
        (fun c u => profilePartial (1, 0, 0) (c, u, fig.tFam c u))
        (fun c u => profilePartial (0, 0, 1) (c, u, fig.tFam c u)) (dotT fig) C)
      (fun u => profilePartial (0, 0, 1) (C, u, fig.tFam C u))
      (-fig.H) (g0_center + 1 / 10 ^ 6)
      (iteratedDerivWithin (n + 1) (fun c => fig.tFam c (-fig.H)) boxI C)
      (fun u => iteratedDerivWithin (n + 1) (fun c => fig.tFam c u) boxI C) := by
  have ht := levelRegular_tFam fig n
  simp only [iteratedDerivWithin_succ']
  exact (linearVariation_level_induction (anchor_time_lt fig).le
    (levelRegular_profilePartial_of_tFam fig ht (1, 0, 0))
    (levelRegular_profilePartial_of_tFam fig ht (0, 0, 1))
    (fun _ hc => isLinearVariation_dotT fig hc)
    (contDiffOn_infty.mp (contDiffOn_dotT_anchor fig) n)).2.2 C hC

namespace LevelRegular

variable {F V : ℝ → ℝ → ℝ} {J : Set ℝ} {a b : ℝ}

theorem hasContinuousLevelDeriv_iteratedDerivWithin (hF : LevelRegular (n + 1) F J) :
    HasContinuousLevelDeriv
      (fun c u => iteratedDerivWithin n (fun v => F v u) boxI c)
      (fun c u => iteratedDerivWithin (n + 1) (fun v => F v u) boxI c) J := by
  refine ⟨hF.of_succ.continuousOn_iteratedDerivWithin, ?_, hF.continuousOn_iteratedDerivWithin⟩
  intro c hc u hu
  rw [iteratedDerivWithin_succ]
  have hd := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv uniqueDiffOn_boxI).mp
    (hF.contDiffOn_level hu)
  exact (hd.2 n (Nat.lt_succ_self n) c hc).hasDerivWithinAt

theorem hasDerivWithinAt_iteratedDerivWithin_time
    (hF : LevelRegular n F (Icc a b)) (hV : LevelRegular n V (Icc a b))
    (hv : ∀ c ∈ boxI, ∀ u ∈ Icc a b, HasDerivWithinAt (F c) (V c u) (Icc a b) u)
    (hC : C ∈ boxI) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun u => iteratedDerivWithin n (fun c => F c u) boxI C)
      (iteratedDerivWithin n (fun c => V c x) boxI C) (Icc a b) x := by
  induction n generalizing F V with
  | zero => simpa only [iteratedDerivWithin_zero] using hv C hC x hx
  | succ n ih =>
    obtain ⟨hdF, hrF⟩ := succ_iff_levelDeriv.mp hF
    obtain ⟨hdV, hrV⟩ := succ_iff_levelDeriv.mp hV
    simp only [iteratedDerivWithin_succ']
    apply ih hrF hrV
    have h₀ : HasContinuousLevelDeriv (fun _ _ => 0) (fun _ _ => 0) (Icc a b) :=
      ⟨continuousOn_const, fun c _ _ _ => hasDerivWithinAt_const c boxI 0, continuousOn_const⟩
    have hs (c) (hc : c ∈ boxI) :
        IsLinearVariation (V c) (fun _ => 0) a b (F c a) (F c) := by
      refine ⟨rfl, fun u hu => ?_⟩
      simpa only [mul_zero, add_zero] using hv c hc u hu
    intro c hc u hu
    have hab := hx.1.trans hx.2
    have hd := isLinearVariation_levelDeriv hdV h₀ hdF.continuousOn hs hab hc
      (hdF.deriv c hc a (left_mem_Icc.mpr hab))
    simpa only [mul_zero, add_zero] using hd.deriv u hu

end LevelRegular

theorem tendstoUniformlyOn_iteratedDerivWithin_tFamSlope (n : ℕ) (hC : C ∈ boxI) :
    TendstoUniformlyOn (levelSlope (fun c u => iteratedDerivWithin n (fun v => fig.tFam v u)
      boxI c) C) (fun u => iteratedDerivWithin (n + 1) (fun c => fig.tFam c u) boxI C)
      (𝓝[boxI \ {C}] C) (J_anchor fig.H) :=
  (levelRegular_tFam fig (n + 1)).hasContinuousLevelDeriv_iteratedDerivWithin
    |>.tendstoUniformlyOn_levelSlope isCompact_Icc hC

theorem hasDerivWithinAt_iteratedDerivWithin_tFam_time (n : ℕ)
    (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (fun u => iteratedDerivWithin n (fun c => fig.tFam c u) boxI C)
      (iteratedDerivWithin n (fun c => odeRHS c x (fig.tFam c x)) boxI C) (J_anchor fig.H) x :=
  (levelRegular_tFam fig n).hasDerivWithinAt_iteratedDerivWithin_time
    (levelRegular_profileRHS fig n) (fun c hc u hu => ((fig.htFam_anchor c hc).1 u hu).2.2.2) hC hx

end

end DelaunayChains.LimitFigure
