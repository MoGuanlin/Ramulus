import DelaunayChains.LimitFigure.AnchorSensitivity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformApproximation

namespace DelaunayChains.LimitFigure

open ODEModel Set Filter
open scoped Topology ContDiff NNReal

noncomputable section

def profileStrip (H : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (boxI ×ˢ J_anchor H ×ˢ Icc (56 / 100) (88 / 100)) ∩
    {p | Q_poly p.1 p.2.1 p.2.2 ≤ -2 / 10}

theorem isCompact_profileStrip (H : ℝ) : IsCompact (profileStrip H) := by
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
  refine isClosed_le ?_ continuous_const
  unfold Q_poly A_coef B_coef
  fun_prop

def profileRHS (p : ℝ × ℝ × ℝ) : ℝ := odeRHS p.1 p.2.1 p.2.2

theorem contDiffAt_profileRHS {n : ℕ∞ω} {p : ℝ × ℝ × ℝ}
    (hQ : Q_poly p.1 p.2.1 p.2.2 ≠ 0) : ContDiffAt ℝ n profileRHS p := by
  unfold profileRHS odeRHS
  refine ContDiffAt.fun_div ?_ ?_ hQ
  · unfold A_coef B_coef
    fun_prop
  · unfold Q_poly A_coef B_coef
    fun_prop

theorem exists_lipschitzOnWith_profileRHS (H : ℝ) :
    ∃ K, LipschitzOnWith K profileRHS (profileStrip H) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_profileStrip H)
  intro p hp
  have hQ : Q_poly p.1 p.2.1 p.2.2 < 0 := hp.2.trans_lt (by norm_num)
  obtain ⟨K, s, hs, hK⟩ := (contDiffAt_profileRHS (n := 1) hQ.ne).exists_lipschitzOnWith
  exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hK⟩

section Stability

variable {a b K ε : ℝ} {d v : ℝ → ℝ}

private theorem integral_error_short (hab : a ≤ b) (hK : 0 ≤ K) (hlen : K * (b - a) ≤ 1 / 2)
    (hd : ContinuousOn d (Icc a b))
    (hi : ∀ y ∈ Icc a b, d y - d a = ∫ t in a..y, v t)
    (hv : ∀ t ∈ Icc a b, |v t| ≤ K * max ε |d t|) :
    max ε |d b| ≤ 2 * max ε |d a| := by
  have hc : ContinuousOn (fun t => max ε |d t|) (Icc a b) := continuousOn_const.sup hd.abs
  obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  have hM : 0 ≤ max ε |d z| := (abs_nonneg _).trans (le_max_right _ _)
  have hsub : |d z - d a| ≤ 1 / 2 * max ε |d z| := by
    rw [hi z hz, ← Real.norm_eq_abs]
    calc
      _ ≤ K * max ε |d z| * |z - a| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [uIoc_of_le hz.1] at ht
        have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hz.2⟩
        rw [Real.norm_eq_abs]
        exact (hv t ht').trans (mul_le_mul_of_nonneg_left (hm ht') hK)
      _ = K * (z - a) * max ε |d z| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1), mul_right_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 a) hK).trans hlen) hM
  have h : max ε |d z| ≤ max ε |d a| + 1 / 2 * max ε |d z| := by
    refine max_le (le_add_of_le_of_nonneg (le_max_left _ _) (by positivity)) ?_
    linarith only [abs_sub_abs_le_abs_sub (d z) (d a), hsub, le_max_right ε |d a|]
  exact (hm (right_mem_Icc.mpr hab)).trans (by linarith only [h])

theorem exists_integral_error_bound (a b K : ℝ) (hK : 0 ≤ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {d v : ℝ → ℝ} {ε : ℝ}, ContinuousOn d (Icc a b) →
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → d y - d x = ∫ t in x..y, v t) →
      (∀ t ∈ Icc a b, |v t| ≤ K * max ε |d t|) →
      ∀ y ∈ Icc a b, |d y| ≤ L * max ε |d a| := by
  obtain ⟨δ, hδ, hKδ⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / 2 by norm_num) K
  obtain ⟨n, hn⟩ := exists_lt_nsmul hδ (b - a)
  rw [nsmul_eq_mul] at hn
  refine ⟨2 ^ n, by positivity, ?_⟩
  intro d v ε hd hi hv
  have step (m : ℕ) : ∀ y ∈ Icc a b, y - a ≤ m * δ →
      max ε |d y| ≤ 2 ^ m * max ε |d a| := by
    induction m with
    | zero =>
      intro y hy h
      rw [Nat.cast_zero, zero_mul] at h
      rw [le_antisymm (sub_nonpos.mp h) hy.1, pow_zero, one_mul]
    | succ m ih =>
      intro y hy h
      rw [Nat.cast_succ, add_mul, one_mul] at h
      let x := max a (y - δ)
      have hxy : x ≤ y := max_le hy.1 (sub_le_self _ hδ.le)
      have hx : x ∈ Icc a b := ⟨le_max_left _ _, hxy.trans hy.2⟩
      have hxa : x - a ≤ m * δ := sub_le_iff_le_add.mpr
        (max_le (le_add_of_nonneg_left (by positivity)) (by linarith only [h]))
      have hyx : y - x ≤ δ := by linarith only [show y - δ ≤ x from le_max_right _ _]
      have hI : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
      calc
        _ ≤ 2 * max ε |d x| := integral_error_short hxy hK
          ((mul_le_mul_of_nonneg_left hyx hK).trans hKδ.le) (hd.mono hI)
          (fun z hz => hi x hx z (hI hz) hz.1) (fun z hz => hv z (hI hz))
        _ ≤ 2 * (2 ^ m * max ε |d a|) := mul_le_mul_of_nonneg_left (ih x hx hxa) (by norm_num)
        _ = _ := by rw [pow_succ', mul_assoc]
  intro y hy
  exact (le_max_right _ _).trans (step n y hy (by linarith only [hy.2, hn]))

end Stability

variable (fig : LimitFigureBounds) {c C x y : ℝ}

theorem mem_profileStrip (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    (C, x, fig.tFam C x) ∈ profileStrip fig.H := by
  obtain ⟨hl, hu, _, _, hQ⟩ := fig.hstrip_t C hC x hx
  exact ⟨⟨hC, hx, hl.le, hu.le⟩, hQ.le⟩

theorem continuousOn_tFam_time (hC : C ∈ boxI) :
    ContinuousOn (fig.tFam C) (J_anchor fig.H) :=
  fun x hx => ((fig.htFam_anchor C hC).1 x hx).2.2.2.continuousWithinAt

theorem continuousOn_profileRHS_time (hC : C ∈ boxI) :
    ContinuousOn (fun t => odeRHS C t (fig.tFam C t)) (J_anchor fig.H) := by
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_profileRHS fig.H
  have hp : ContinuousOn (fun t => (C, t, fig.tFam C t)) (J_anchor fig.H) :=
    continuousOn_const.prodMk (continuousOn_id.prodMk (continuousOn_tFam_time fig hC))
  simpa only [profileRHS] using
    hK.continuousOn.comp' hp (fun _ hx => mem_profileStrip fig hC hx)

theorem tFam_integral (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H)
    (hy : y ∈ J_anchor fig.H) (hxy : x ≤ y) :
    fig.tFam C y - fig.tFam C x = ∫ t in x..y, odeRHS C t (fig.tFam C t) := by
  have hI : Icc x y ⊆ J_anchor fig.H := Icc_subset_Icc hx.1 hy.2
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    ((continuousOn_tFam_time fig hC).mono hI) ?_
    (((continuousOn_profileRHS_time fig hC).mono hI).intervalIntegrable_of_Icc hxy)).symm
  intro t ht
  have hd := ((fig.htFam_anchor C hC).1 t (hI (mem_Icc_of_Ioo ht))).2.2.2
  exact (hd.mono hI).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem tFam_sub_integral (hc : c ∈ boxI) (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H)
    (hy : y ∈ J_anchor fig.H) (hxy : x ≤ y) :
    (fig.tFam c y - fig.tFam C y) - (fig.tFam c x - fig.tFam C x) =
      ∫ t in x..y, odeRHS c t (fig.tFam c t) - odeRHS C t (fig.tFam C t) := by
  have hI : Icc x y ⊆ J_anchor fig.H := Icc_subset_Icc hx.1 hy.2
  rw [intervalIntegral.integral_sub
    (((continuousOn_profileRHS_time fig hc).mono hI).intervalIntegrable_of_Icc hxy)
    (((continuousOn_profileRHS_time fig hC).mono hI).intervalIntegrable_of_Icc hxy),
    ← tFam_integral fig hc hx hy hxy, ← tFam_integral fig hC hx hy hxy]
  ring

theorem tFam_stability :
    ∃ L : ℝ, 0 < L ∧ ∀ c ∈ boxI, ∀ C ∈ boxI, ∀ x ∈ J_anchor fig.H,
      dist (fig.tFam c x) (fig.tFam C x) ≤
        L * max (dist c C) (dist (anchorControl fig c) (anchorControl fig C)) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_profileRHS fig.H
  obtain ⟨L, hL, h⟩ := exists_integral_error_bound (-fig.H) (g0_center + 1 / 10 ^ 6) K K.coe_nonneg
  refine ⟨L, hL, ?_⟩
  intro c hc C hC x hx
  rw [Real.dist_eq, Real.dist_eq (anchorControl fig c)]
  refine h (d := fun t => fig.tFam c t - fig.tFam C t)
    (v := fun t => odeRHS c t (fig.tFam c t) - odeRHS C t (fig.tFam C t))
    ((continuousOn_tFam_time fig hc).sub (continuousOn_tFam_time fig hC))
    (fun _ hu _ hw => tFam_sub_integral fig hc hC hu hw) ?_ x hx
  intro t ht
  have hd := hK.dist_le_mul _ (mem_profileStrip fig hc ht) _ (mem_profileStrip fig hC ht)
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hd
  simpa only [profileRHS, Real.dist_eq] using hd

theorem tendstoUniformlyOn_tFam (hC : C ∈ boxI) :
    TendstoUniformlyOn fig.tFam (fig.tFam C) (𝓝[boxI] C) (J_anchor fig.H) := by
  obtain ⟨L, _, h⟩ := tFam_stability fig
  have ha := (continuousOn_anchorControl fig C hC).tendsto
  have ht : Tendsto (fun c => L * max (dist C c)
      (dist (anchorControl fig C) (anchorControl fig c))) (𝓝[boxI] C) (𝓝 0) := by
    have hid : Tendsto (fun c => c) (𝓝[boxI] C) (𝓝 C) := nhdsWithin_le_nhds
    simpa only [dist_self, max_self, mul_zero] using
      (((tendsto_const_nhds (x := C)).dist hid).max
        ((tendsto_const_nhds (x := anchorControl fig C)).dist ha)).const_mul L
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const hε] with c hc hl
  exact fun x hx => (h C hC c hc x hx).trans_lt hl

theorem continuousOn_tFam_level (hx : x ∈ J_anchor fig.H) :
    ContinuousOn (fun c => fig.tFam c x) boxI :=
  fun _ hc => (tendstoUniformlyOn_tFam fig hc).tendsto_at hx

theorem continuousOn_tFam :
    ContinuousOn (fun p : ℝ × ℝ => fig.tFam p.1 p.2) (boxI ×ˢ J_anchor fig.H) := by
  rintro ⟨C, x⟩ ⟨hC, hx⟩
  rw [ContinuousWithinAt, nhdsWithin_prod_eq]
  have hu : TendstoUniformlyOn (fun p : ℝ × ℝ => fig.tFam p.1) (fig.tFam C)
      (𝓝[boxI] C ×ˢ 𝓝[J_anchor fig.H] x) (J_anchor fig.H) :=
    fun _ hs => tendsto_fst.eventually (tendstoUniformlyOn_tFam fig hC _ hs)
  exact hu.tendsto_comp (continuousOn_tFam_time fig hC x hx) tendsto_snd

theorem exists_lipschitzOnWith_tFam_level :
    ∃ K, ∀ x ∈ J_anchor fig.H, LipschitzOnWith K (fun c => fig.tFam c x) boxI := by
  obtain ⟨A, hA⟩ := (contDiffOn_anchorControl fig).exists_lipschitzOnWith
    (by simp) (convex_Icc _ _) isCompact_Icc
  obtain ⟨L, hL, h⟩ := tFam_stability fig
  refine ⟨⟨L * max 1 (A : ℝ), by positivity⟩, fun x hx => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro c hc C hC
  refine (h c hc C hC x hx).trans ?_
  change _ ≤ L * max 1 (A : ℝ) * dist c C
  rw [mul_assoc, max_mul_of_nonneg _ _ dist_nonneg, one_mul]
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (hA.dist_le_mul c hc C hC)) hL.le

theorem tendstoUniformlyOn_profileEval {E : Type*} [UniformSpace E] {f : ℝ × ℝ × ℝ → E}
    (hf : ContinuousOn f (profileStrip fig.H)) (hC : C ∈ boxI) :
    TendstoUniformlyOn (fun c t => f (c, t, fig.tFam c t))
      (fun t => f (C, t, fig.tFam C t)) (𝓝[boxI] C) (J_anchor fig.H) := by
  have hp : ContinuousOn (fun p : ℝ × ℝ => (p.1, p.2, fig.tFam p.1 p.2))
      (boxI ×ˢ J_anchor fig.H) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk (continuousOn_tFam fig))
  have hc := hf.comp' hp (fun _ h => mem_profileStrip fig h.1 h.2)
  exact UniformContinuousOn.tendstoUniformlyOn (F := fun c t => f (c, t, fig.tFam c t))
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) hC

theorem tendstoUniformlyOn_profileRHS (hC : C ∈ boxI) :
    TendstoUniformlyOn (fun c t => odeRHS c t (fig.tFam c t))
      (fun t => odeRHS C t (fig.tFam C t)) (𝓝[boxI] C) (J_anchor fig.H) := by
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_profileRHS fig.H
  simpa only [profileRHS] using tendstoUniformlyOn_profileEval fig hK.continuousOn hC

end

end DelaunayChains.LimitFigure
