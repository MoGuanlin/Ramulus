import DelaunayChains.LimitFigure.AnchorRun
import DelaunayChains.LimitFigure.ProfileRegularity

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped ContDiff

noncomputable section

namespace LevelRegular

theorem const (n : ℕ) (z : ℝ) (J : Set ℝ) : LevelRegular n (fun _ _ => z) J := by
  induction n generalizing z with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact ⟨fun _ _ => 0, ⟨continuousOn_const, fun c _ _ _ =>
      hasDerivWithinAt_const c boxI z, continuousOn_const⟩, ih 0⟩

theorem of_velocity {n : ℕ} {F V : ℝ → ℝ → ℝ} {a b z : ℝ}
    (hV : LevelRegular n V (Icc a b)) (hab : a ≤ b)
    (h₀ : ∀ c ∈ boxI, F c a = z)
    (hv : ∀ c ∈ boxI, ∀ u ∈ Icc a b, HasDerivWithinAt (F c) (V c u) (Icc a b) u) :
    LevelRegular n F (Icc a b) := by
  refine levelRegular_linearVariation (z := fun _ => z) hab hV (const n 0 _) ?_ contDiffOn_const
  intro c hc
  refine ⟨h₀ c hc, fun u hu => ?_⟩
  simpa only [mul_zero, add_zero] using hv c hc u hu

end LevelRegular

theorem IsPlanarRun.short_im {C a b x : ℝ} {R : PlanarRun} (S : IsPlanarRun C a b R)
    (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun u => (R.A u).im) (R.v x * -cos (R.alpha x)) (Icc a b) x := by
  have hd : HasDerivWithinAt (fun u => (R.A u).im) (R.velA x).im (Icc a b) x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x (S.short x hx)
  exact hd.congr_deriv (by simp [PlanarRun.velA])

variable (fig : LimitFigureBounds) {C x : ℝ}

theorem levelRegular_neg_reciprocal (n : ℕ) :
    LevelRegular n (fun c u => -1 / fig.tFam c u) (J_anchor fig.H) := by
  apply levelRegular_profileEval fig n (f := fun p => -1 / p.2.2)
  intro p hp
  exact contDiffAt_const.div contDiffAt_snd.snd (profileStrip_control hp).1.ne'

theorem isLinearVariation_anchorRun_h (hC : C ∈ boxI) :
    IsLinearVariation (fun _ => 0) (fun u => -1 / fig.tFam C u)
      (-fig.H) (g0_center + 1 / 10 ^ 6) fig.H (anchorRun fig C).h := by
  refine ⟨(anchorRun_initial fig C).1, fun u hu =>
    ((isPlanarRun_anchorRun fig hC).height hu).congr_deriv ?_⟩
  rw [PlanarRun.radius, zero_add, ← mul_div_assoc, mul_neg_one, neg_div]
  rfl

theorem levelRegular_anchorRun_h (n : ℕ) :
    LevelRegular n (fun c => (anchorRun fig c).h) (J_anchor fig.H) :=
  levelRegular_linearVariation (z := fun _ => fig.H) (anchor_time_lt fig).le
    (LevelRegular.const n 0 _) (levelRegular_neg_reciprocal fig n)
    (fun _ hc => isLinearVariation_anchorRun_h fig hc) contDiffOn_const

theorem levelRegular_anchorRun_radius (n : ℕ) :
    LevelRegular n (fun c => (anchorRun fig c).radius) (J_anchor fig.H) := by
  have hr := levelRegular_profileEval fig n (f := fun p => 1 / p.2.2)
    fun _ hp => contDiffAt_const.div contDiffAt_snd.snd (profileStrip_control hp).1.ne'
  refine ((levelRegular_anchorRun_h fig n).mul hr).congr fun c _ u _ => ?_
  rw [PlanarRun.radius, ← mul_div_assoc, mul_one]
  rfl

theorem contDiffAt_runSpeed_one {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (runSpeed 1) s := by
  have he : ContDiffAt ℝ ∞ ell s :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (one_sub_sq_pos hs).ne'
  exact (contDiffAt_const.div contDiffAt_id hs.1.ne').mul
    ((contDiffAt_const.div he (ell_pos hs).ne').sub contDiffAt_const)

theorem levelRegular_anchorRun_v (n : ℕ) :
    LevelRegular n (fun c => (anchorRun fig c).v) (J_anchor fig.H) := by
  have hv := levelRegular_profileEval fig n (f := fun p => runSpeed 1 p.2.2)
    fun p hp => (contDiffAt_runSpeed_one (profileStrip_control hp)).fun_comp p contDiffAt_snd.snd
  refine ((levelRegular_anchorRun_h fig n).mul hv).congr fun c _ u _ => ?_
  rw [PlanarRun.v, runSpeed, runSpeed, ← mul_assoc, ← mul_div_assoc, mul_one]
  rfl

theorem contDiffAt_profileAlpha {H : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ profileStrip H) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => y.2.1 + arcsin y.2.2) p := by
  have hs := profileStrip_control hp
  have ha := contDiffAt_arcsin (n := ∞) (neg_one_lt_zero.trans hs.1).ne' hs.2.ne
  exact contDiffAt_snd.fst.add (ha.fun_comp p contDiffAt_snd.snd)

theorem levelRegular_anchorRun_horizontal (n : ℕ) :
    LevelRegular n (fun c u => (anchorRun fig c).v u * sin ((anchorRun fig c).alpha u))
      (J_anchor fig.H) :=
  (levelRegular_anchorRun_v fig n).mul
    (levelRegular_profileEval fig n (f := fun p => sin (p.2.1 + arcsin p.2.2))
      fun _ hp => (contDiffAt_profileAlpha hp).sin)

theorem levelRegular_anchorRun_vertical (n : ℕ) :
    LevelRegular n (fun c u => (anchorRun fig c).v u * -cos ((anchorRun fig c).alpha u))
      (J_anchor fig.H) :=
  (levelRegular_anchorRun_v fig n).mul
    (levelRegular_profileEval fig n (f := fun p => -cos (p.2.1 + arcsin p.2.2))
      fun _ hp => (contDiffAt_profileAlpha hp).cos.neg)

structure RunLevelRegular (n : ℕ) (R : ℝ → PlanarRun) (J : Set ℝ) : Prop where
  height : LevelRegular n (fun c => (R c).h) J
  re : LevelRegular n (fun c u => ((R c).A u).re) J
  im : LevelRegular n (fun c u => ((R c).A u).im) J
  label : LevelRegular n (fun c => (R c).FA) J

theorem levelRegular_anchorRun (n : ℕ) :
    RunLevelRegular n (anchorRun fig) (J_anchor fig.H) where
  height := levelRegular_anchorRun_h fig n
  re := (levelRegular_anchorRun_horizontal fig n).of_velocity (anchor_time_lt fig).le
    (fun c _ => congrArg Complex.re (anchorRun_initial fig c).2.1)
    (fun _ hc u hu => ((isPlanarRun_anchorRun fig hc).scalar.flow u hu).horizontal)
  im := (levelRegular_anchorRun_vertical fig n).of_velocity (anchor_time_lt fig).le
    (fun c _ => congrArg Complex.im (anchorRun_initial fig c).2.1)
    (fun _ hc _ hu => (isPlanarRun_anchorRun fig hc).short_im hu)
  label := (levelRegular_anchorRun_v fig n).of_velocity (anchor_time_lt fig).le
    (fun c _ => (anchorRun_initial fig c).2.2)
    (fun _ hc _ hu => (isPlanarRun_anchorRun fig hc).short_label hu)

namespace RunLevelRegular

variable {n : ℕ} {R : ℝ → PlanarRun} {J K : Set ℝ} (hR : RunLevelRegular n R J)

include hR

theorem mono (hK : K ⊆ J) : RunLevelRegular n R K :=
  ⟨hR.height.mono hK, hR.re.mono hK, hR.im.mono hK, hR.label.mono hK⟩

theorem contDiffOn_A_level (hx : x ∈ J) :
    ContDiffOn ℝ n (fun c => (R c).A x) boxI :=
  Complex.equivRealProdCLM.comp_contDiffOn_iff.mp
    ((hR.re.contDiffOn_level hx).prodMk (hR.im.contDiffOn_level hx))

theorem iteratedDerivWithin_A_apply (L : ℂ →L[ℝ] ℝ) (hC : C ∈ boxI) (hx : x ∈ J) :
    L (iteratedDerivWithin n (fun c => (R c).A x) boxI C) =
      iteratedDerivWithin n (L ∘ fun c => (R c).A x) boxI C := by
  rw [iteratedDerivWithin, iteratedDerivWithin,
    L.iteratedFDerivWithin_comp_left (hR.contDiffOn_A_level hx C hC) uniqueDiffOn_boxI hC le_rfl]
  rfl

theorem continuousOn_iteratedDerivWithin_A :
    ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin n (fun c => (R c).A p.2) boxI p.1)
      (boxI ×ˢ J) := by
  apply Complex.equivRealProdCLM.comp_continuousOn_iff.mp
  refine (hR.re.continuousOn_iteratedDerivWithin.prodMk
    hR.im.continuousOn_iteratedDerivWithin).congr fun p hp => ?_
  exact Prod.ext (hR.iteratedDerivWithin_A_apply Complex.reCLM hp.1 hp.2)
    (hR.iteratedDerivWithin_A_apply Complex.imCLM hp.1 hp.2)

end RunLevelRegular

theorem contDiffOn_anchorRun_level_infty (hx : x ∈ J_anchor fig.H) :
    ContDiffOn ℝ ∞ (fun c => (anchorRun fig c).h x) boxI ∧
    ContDiffOn ℝ ∞ (fun c => (anchorRun fig c).A x) boxI ∧
    ContDiffOn ℝ ∞ (fun c => (anchorRun fig c).FA x) boxI :=
  ⟨contDiffOn_infty.mpr fun n => (levelRegular_anchorRun fig n).height.contDiffOn_level hx,
   contDiffOn_infty.mpr fun n => (levelRegular_anchorRun fig n).contDiffOn_A_level hx,
   contDiffOn_infty.mpr fun n => (levelRegular_anchorRun fig n).label.contDiffOn_level hx⟩

theorem continuousOn_iteratedDerivWithin_anchorRun (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ =>
      iteratedDerivWithin n (fun c => (anchorRun fig c).h p.2) boxI p.1)
      (boxI ×ˢ J_anchor fig.H) ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      iteratedDerivWithin n (fun c => (anchorRun fig c).A p.2) boxI p.1)
      (boxI ×ˢ J_anchor fig.H) ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      iteratedDerivWithin n (fun c => (anchorRun fig c).FA p.2) boxI p.1)
      (boxI ×ˢ J_anchor fig.H) :=
  let h := levelRegular_anchorRun fig n
  ⟨h.height.continuousOn_iteratedDerivWithin, h.continuousOn_iteratedDerivWithin_A,
    h.label.continuousOn_iteratedDerivWithin⟩

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem levelRegular_M (n : ℕ) :
    RunLevelRegular n (anchorRun fig) (Icc (-fig.H) p.g) :=
  (levelRegular_anchorRun fig n).mono p.M_subset_anchor

end RunTemplates

end

end DelaunayChains.LimitFigure
