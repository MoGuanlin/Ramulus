import DelaunayChains.LimitFigure.ProfileContinuity
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace DelaunayChains.LimitFigure

open ODEModel Set Filter MeasureTheory
open scoped Topology

noncomputable section

variable (fig : LimitFigureBounds) {C c x : ℝ}

def profileSegment (C c x : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  AffineMap.lineMap (C, x, fig.tFam C x) (c, x, fig.tFam c x)

theorem continuousOn_profileSegment (hC : C ∈ boxI) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => profileSegment fig C p.1 p.2.1 p.2.2)
      (boxI ×ˢ J_anchor fig.H ×ˢ Icc 0 1) := by
  have h₀ := (continuousOn_tFam_time fig hC).comp'
    (s := boxI ×ˢ J_anchor fig.H ×ˢ Icc (0 : ℝ) 1) continuousOn_snd.fst (fun _ h => h.2.1)
  have h₁ := (continuousOn_tFam fig).comp'
    (s := boxI ×ˢ J_anchor fig.H ×ˢ Icc (0 : ℝ) 1)
    (continuousOn_fst.prodMk continuousOn_snd.fst) (fun _ h => ⟨h.1, h.2.1⟩)
  exact (continuousOn_const.prodMk (continuousOn_snd.fst.prodMk h₀)).lineMap
    (continuousOn_fst.prodMk (continuousOn_snd.fst.prodMk h₁)) continuousOn_snd.snd

theorem exists_profileSegment_nhds (hC : C ∈ boxI) :
    ∃ U ∈ 𝓝[boxI] C, IsCompact U ∧ U ⊆ boxI ∧
      ∀ c ∈ U, ∀ x ∈ J_anchor fig.H,
        MapsTo (profileSegment fig C c x) (Icc 0 1) (profileStrip fig.H) := by
  let V := J_anchor fig.H ×ˢ Icc (0 : ℝ) 1
  let q := fun p : ℝ × ℝ × ℝ => Q_poly p.1 p.2.1 p.2.2
  let f := fun p : ℝ × ℝ × ℝ => profileSegment fig C p.1 p.2.1 p.2.2
  have hq : Continuous q := by
    unfold q Q_poly A_coef B_coef
    fun_prop
  have ht : {p | q (f p) < -2 / 10} ∈ 𝓝ˢ[boxI ×ˢ V] ({C} ×ˢ V) := by
    apply mem_nhdsSetWithin_iff_forall.mpr
    rintro ⟨a, t, s⟩ ⟨ha, hv⟩
    change a = C at ha
    subst a
    obtain ⟨_, _, _, _, hd⟩ := fig.hstrip_t C hC t hv.1
    apply (hq.comp_continuousOn (continuousOn_profileSegment fig hC)
      (C, t, s) ⟨hC, hv⟩).tendsto.eventually_lt_const
    simpa only [Function.comp_apply, profileSegment, AffineMap.lineMap_same_apply, q] using hd
  obtain ⟨W, hW, hsub⟩ := generalized_tube_lemma_left isCompact_singleton
    (isCompact_Icc.prod isCompact_Icc) ht
  rw [nhdsSetWithin_singleton] at hW
  obtain ⟨K, ⟨hK, hcl⟩, hKW⟩ := (nhdsWithin_hasBasis (closed_nhds_basis C) boxI).mem_iff.mp hW
  refine ⟨K ∩ boxI, inter_mem (mem_nhdsWithin_of_mem_nhds hK) self_mem_nhdsWithin,
    isCompact_Icc.inter_left hcl, inter_subset_right, ?_⟩
  intro c hc t ht s hs
  have hb : Convex ℝ (boxI ×ˢ J_anchor fig.H ×ˢ Icc (56 / 100 : ℝ) (88 / 100)) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  exact ⟨hb.lineMap_mem (mem_profileStrip fig hC ht).1 (mem_profileStrip fig hc.2 ht).1 hs,
    (show q (f (c, t, s)) < -2 / 10 from hsub ⟨hKW hc, ht, hs⟩).le⟩

def profilePartial (v p : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ profileRHS p v

theorem hasDerivAt_odeRHS_level {t : ℝ} (hQ : Q_poly C x t ≠ 0) :
    HasDerivAt (fun a => odeRHS a x t) (profilePartial (1, 0, 0) (C, x, t)) C := by
  have hd := (contDiffAt_profileRHS (p := (C, x, t)) (n := 1) hQ).differentiableAt_one
  have hl : HasDerivAt (fun a => (a, x, t)) (1, 0, 0) C :=
    (hasDerivAt_id' C).prodMk ((hasDerivAt_const C x).prodMk (hasDerivAt_const C t))
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq C hl rfl
  simpa only [Function.comp_def, profileRHS, profilePartial] using h

theorem hasDerivAt_odeRHS_control {t : ℝ} (hQ : Q_poly C x t ≠ 0) :
    HasDerivAt (odeRHS C x) (profilePartial (0, 0, 1) (C, x, t)) t := by
  have hd := (contDiffAt_profileRHS (p := (C, x, t)) (n := 1) hQ).differentiableAt_one
  have ht : HasDerivAt (fun u => (C, x, u)) (0, 0, 1) t :=
    (hasDerivAt_const t C).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq t ht rfl
  simpa only [Function.comp_def, profileRHS, profilePartial] using h

theorem continuousOn_profilePartial (H : ℝ) (v : ℝ × ℝ × ℝ) :
    ContinuousOn (profilePartial v) (profileStrip H) := by
  intro p hp
  have hQ : Q_poly p.1 p.2.1 p.2.2 < 0 := hp.2.trans_lt (by norm_num)
  exact (((contDiffAt_profileRHS (n := 1) hQ.ne).continuousAt_fderiv one_ne_zero).clm_apply
    continuousAt_const).continuousWithinAt

theorem continuousOn_profilePartial_eval (v : ℝ × ℝ × ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => profilePartial v (p.1, p.2, fig.tFam p.1 p.2))
      (boxI ×ˢ J_anchor fig.H) :=
  (continuousOn_profilePartial fig.H v).comp'
    (continuousOn_fst.prodMk (continuousOn_snd.prodMk (continuousOn_tFam fig)))
    (fun _ h => mem_profileStrip fig h.1 h.2)

def profileAverage (v : ℝ × ℝ × ℝ) (C c x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, profilePartial v (profileSegment fig C c x s)

theorem profileAverage_self (v : ℝ × ℝ × ℝ) (C x : ℝ) :
    profileAverage fig v C C x = profilePartial v (C, x, fig.tFam C x) := by
  simp [profileAverage, profileSegment]

theorem continuousOn_profileAverage (v : ℝ × ℝ × ℝ) (hC : C ∈ boxI) {U : Set ℝ}
    (hU : IsCompact U) (hI : U ⊆ boxI)
    (hseg : ∀ c ∈ U, ∀ x ∈ J_anchor fig.H,
      MapsTo (profileSegment fig C c x) (Icc 0 1) (profileStrip fig.H)) :
    ContinuousOn (Function.uncurry (profileAverage fig v C)) (U ×ˢ J_anchor fig.H) := by
  let F := fun p : ℝ × ℝ => fun s => profilePartial v (profileSegment fig C p.1 p.2 s)
  have hf : ContinuousOn F.uncurry ((U ×ˢ J_anchor fig.H) ×ˢ Icc 0 1) := by
    have he : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2))
        ((U ×ˢ J_anchor fig.H) ×ˢ Icc 0 1) := by fun_prop
    have hp := (continuousOn_profileSegment fig hC).comp' he
      (fun _ h => ⟨hI h.1.1, h.1.2, h.2⟩)
    exact (continuousOn_profilePartial fig.H v).comp' hp
      (fun _ h => hseg _ h.1.1 _ h.1.2 h.2)
  intro p hp
  have hu := UniformContinuousOn.tendstoUniformlyOn (F := F)
    (((hU.prod isCompact_Icc).prod isCompact_Icc).uniformContinuousOn_of_continuous hf) hp
  rw [← uIcc_of_le zero_le_one] at hu hf
  refine hu.tendsto_intervalIntegral_of_continuousOn ?_
  filter_upwards [self_mem_nhdsWithin] with a ha using hf.uncurry_left a ha

theorem tendstoUniformlyOn_profileAverage (v : ℝ × ℝ × ℝ) (hC : C ∈ boxI) :
    TendstoUniformlyOn (profileAverage fig v C)
      (fun x => profilePartial v (C, x, fig.tFam C x)) (𝓝[boxI] C) (J_anchor fig.H) := by
  obtain ⟨U, hu, hU, hI, hseg⟩ := exists_profileSegment_nhds fig hC
  have hf := continuousOn_profileAverage fig v hC hU hI hseg
  have ht := UniformContinuousOn.tendstoUniformlyOn (F := profileAverage fig v C)
    ((hU.prod isCompact_Icc).uniformContinuousOn_of_continuous hf) (mem_of_mem_nhdsWithin hC hu)
  have he : profileAverage fig v C C = fun x => profilePartial v (C, x, fig.tFam C x) :=
    funext (profileAverage_self fig v C)
  rw [he] at ht
  exact fun _ h => nhdsWithin_le_of_mem hu (ht _ h)

theorem tendstoUniformlyOn_profileAverage_level (hC : C ∈ boxI) :
    TendstoUniformlyOn (profileAverage fig (1, 0, 0) C)
      (fun x => deriv (fun a => odeRHS a x (fig.tFam C x)) C)
      (𝓝[boxI] C) (J_anchor fig.H) := by
  apply (tendstoUniformlyOn_profileAverage fig _ hC).congr_right
  intro x hx
  exact (hasDerivAt_odeRHS_level ((fig.htFam_anchor C hC).1 x hx).2.2.1.ne).deriv.symm

theorem tendstoUniformlyOn_profileAverage_control (hC : C ∈ boxI) :
    TendstoUniformlyOn (profileAverage fig (0, 0, 1) C)
      (fun x => deriv (odeRHS C x) (fig.tFam C x))
      (𝓝[boxI] C) (J_anchor fig.H) := by
  apply (tendstoUniformlyOn_profileAverage fig _ hC).congr_right
  intro x hx
  exact (hasDerivAt_odeRHS_control ((fig.htFam_anchor C hC).1 x hx).2.2.1.ne).deriv.symm

theorem hasDerivAt_profileRHS_segment {s : ℝ}
    (hs : profileSegment fig C c x s ∈ profileStrip fig.H) :
    HasDerivAt (profileRHS ∘ profileSegment fig C c x)
      ((c - C) * profilePartial (1, 0, 0) (profileSegment fig C c x s) +
        (fig.tFam c x - fig.tFam C x) * profilePartial (0, 0, 1) (profileSegment fig C c x s)) s := by
  let p := profileSegment fig C c x s
  have hQ : Q_poly p.1 p.2.1 p.2.2 < 0 := hs.2.trans_lt (by norm_num)
  have hp : HasDerivAt (profileSegment fig C c x)
      ((c, x, fig.tFam c x) - (C, x, fig.tFam C x)) s := AffineMap.hasDerivAt_lineMap
  have he : (c, x, fig.tFam c x) - (C, x, fig.tFam C x) =
      (c - C) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
        (fig.tFam c x - fig.tFam C x) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  rw [he] at hp
  have hd := (contDiffAt_profileRHS (p := p) (n := 1) hQ.ne).differentiableAt_one
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq s hp rfl
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact h

theorem profileRHS_sub_eq (hseg : MapsTo (profileSegment fig C c x) (Icc 0 1)
    (profileStrip fig.H)) :
    odeRHS c x (fig.tFam c x) - odeRHS C x (fig.tFam C x) =
      (c - C) * profileAverage fig (1, 0, 0) C c x +
      (fig.tFam c x - fig.tFam C x) * profileAverage fig (0, 0, 1) C c x := by
  have hp : ContinuousOn (profileSegment fig C c x) (Icc 0 1) :=
    continuousOn_const.lineMap continuousOn_const continuousOn_id
  have hi (v : ℝ × ℝ × ℝ) : IntervalIntegrable
      (fun s => profilePartial v (profileSegment fig C c x s)) volume 0 1 :=
    ((continuousOn_profilePartial fig.H v).comp' hp hseg).intervalIntegrable_of_Icc zero_le_one
  have hA := (hi (1, 0, 0)).const_mul (c - C)
  have hB := (hi (0, 0, 1)).const_mul (fig.tFam c x - fig.tFam C x)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := profileRHS ∘ profileSegment fig C c x)
    (fun _ hs => hasDerivAt_profileRHS_segment fig (hseg (by
      rwa [uIcc_of_le zero_le_one] at hs))) (hA.add hB)
  rw [intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simpa only [Function.comp_apply, profileSegment, AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_zero, profileRHS, profileAverage] using h.symm

theorem eventually_profileRHS_sub_eq (hC : C ∈ boxI) :
    ∀ᶠ c in 𝓝[boxI] C, ∀ x ∈ J_anchor fig.H,
      odeRHS c x (fig.tFam c x) - odeRHS C x (fig.tFam C x) =
        (c - C) * profileAverage fig (1, 0, 0) C c x +
        (fig.tFam c x - fig.tFam C x) * profileAverage fig (0, 0, 1) C c x := by
  obtain ⟨U, hu, _, _, hseg⟩ := exists_profileSegment_nhds fig hC
  filter_upwards [hu] with c hc
  exact fun x hx => profileRHS_sub_eq fig (hseg c hc x hx)

def tFamSlope (C c x : ℝ) : ℝ := slope (fun a => fig.tFam a x) C c

theorem continuousOn_tFamSlope_time (hC : C ∈ boxI) (hc : c ∈ boxI) :
    ContinuousOn (tFamSlope fig C c) (J_anchor fig.H) := by
  unfold tFamSlope
  simp only [slope_def_field]
  exact ((continuousOn_tFam_time fig hc).sub (continuousOn_tFam_time fig hC)).div_const _

theorem tendsto_tFamSlope_anchor (hC : C ∈ boxI) :
    Tendsto (fun c => tFamSlope fig C c (-fig.H)) (𝓝[boxI \ {C}] C)
      (𝓝 (dotT fig C (-fig.H))) := by
  rw [dotT_anchor fig hC]
  exact hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_anchorControl fig hC)

theorem eventually_tFamSlope_integral (hC : C ∈ boxI) :
    ∀ᶠ c in 𝓝[boxI \ {C}] C, ∀ x ∈ J_anchor fig.H, ∀ y ∈ J_anchor fig.H, x ≤ y →
      tFamSlope fig C c y - tFamSlope fig C c x =
        ∫ t in x..y, profileAverage fig (1, 0, 0) C c t +
          tFamSlope fig C c t * profileAverage fig (0, 0, 1) C c t := by
  have hn : 𝓝[boxI \ {C}] C ≤ 𝓝[boxI] C := nhdsWithin_mono _ sdiff_subset
  filter_upwards [self_mem_nhdsWithin, (eventually_profileRHS_sub_eq fig hC).filter_mono hn]
    with c hc hv
  intro x hx y hy hxy
  simp only [tFamSlope, slope_def_field]
  rw [← sub_div, tFam_sub_integral fig hc.1 hC hx hy hxy, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hxy] at ht
  simp only [hv t (Icc_subset_Icc hx.1 hy.2 ht)]
  have hne : c - C ≠ 0 := sub_ne_zero.mpr hc.2
  field_simp

end

end DelaunayChains.LimitFigure
