import DelaunayChains.LimitFigure.RunKernel
import DelaunayChains.NumericInterface
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace DelaunayChains.LimitFigure

open ODEModel Real Set Filter
open scoped Topology ContDiff

noncomputable section

def W_fixed (C x s : ℝ) : ℝ := V0_fun C x s + 1 + B_coef C x

def W_C_fixed (x s : ℝ) : ℝ :=
  cos x * s ^ 3 / ell s ^ 3 + sin x * (1 + 1 / ell s)

theorem W_fixed_sub (c C x s : ℝ) :
    W_fixed c x s - W_fixed C x s = (c - C) * W_C_fixed x s := by
  unfold W_fixed W_C_fixed V0_fun A_coef B_coef
  ring

theorem hasDerivAt_W_level (C x s : ℝ) :
    HasDerivAt (fun c => W_fixed c x s) (W_C_fixed x s) C := by
  have hd := (((hasDerivAt_id' C).sub_const C).mul_const (W_C_fixed x s)).add_const
    (W_fixed C x s)
  rw [one_mul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards with c using (sub_eq_iff_eq_add.mp (W_fixed_sub c C x s))

def anchorBracket : Set ℝ := Icc (8768 / 10000) (8769 / 10000)

theorem anchorBracket_subset : anchorBracket ⊆ Ioo (0 : ℝ) 1 :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

variable (fig : LimitFigureBounds) {C s : ℝ}

theorem Q_anchor_neg (hC : C ∈ boxI) (hs : s ∈ anchorBracket) :
    Q_poly C (-fig.H) s < 0 := by
  have hc : 159 / 100 < C ∧ C < 2 := by
    unfold boxI c0_center at hC
    constructor <;> linarith [hC.1, hC.2]
  have hC₀ : 0 ≤ C := by linarith
  have ha : 1 < C * fig.H * s := by
    have hH := fig.hH_root.1
    calc
      _ < (159 / 100 : ℝ) * (73 / 100) * (8768 / 10000) := by norm_num
      _ ≤ _ := by gcongr <;> linarith [fig.hH_bounds, hs.1]
  have hb : 0 < 2 + B_coef C (-fig.H) := by
    unfold B_coef
    linarith [mul_le_mul_of_nonneg_left (neg_one_le_sin (-fig.H)) hC₀]
  rw [Q_poly, A_coef, cos_neg, fig.hH_root.2.2]
  linarith only [ha, mul_pos hb (one_sub_sq_pos (anchorBracket_subset hs))]

theorem W_C_fixed_anchor_pos (hs : s ∈ anchorBracket) :
    0 < W_C_fixed (-fig.H) s := by
  have ht := anchorBracket_subset hs
  have he := ell_pos ht
  have hu : ell s < 1 / 2 := by nlinarith [ell_sq ht, hs.1]
  have h₁ : sin fig.H * (ell s + 1) * ell s ^ 2 ≤ 1 * (1 / 2 + 1) * (1 / 2) ^ 2 := by
    gcongr
    exact sin_le_one _
  have h₂ : 73 / 100 * (8768 / 10000) ^ 3 ≤ fig.H * s ^ 3 := by
    gcongr <;> linarith [fig.hH_bounds, hs.1]
  rw [W_C_fixed, cos_neg, sin_neg, fig.hH_root.2.2]
  field_simp
  linarith only [h₁, h₂]

theorem W_control_anchor_pos (hC : C ∈ boxI) (hs : s ∈ anchorBracket) :
    0 < -s * k_ss (-fig.H) s C := by
  have ht := anchorBracket_subset hs
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos ht.1)
    (div_neg_of_neg_of_pos (Q_anchor_neg fig hC hs) (pow_pos (ell_pos ht) _))

theorem strictMonoOn_W_anchor (hC : C ∈ boxI) :
    StrictMonoOn (W_fixed C (-fig.H)) anchorBracket := by
  intro u hu v hv huv
  exact strictMonoOn_W_control hC (-fig.H) ⟨anchorBracket_subset hu, Q_anchor_neg fig hC hu⟩
    ⟨anchorBracket_subset hv, Q_anchor_neg fig hC hv⟩ huv

def anchorControl (C : ℝ) : ℝ := fig.tFam C (-fig.H)

theorem anchorControl_mem (hC : C ∈ boxI) : anchorControl fig C ∈ anchorBracket :=
  Ioo_subset_Icc_self (fig.htFam_anchor C hC).2.2

theorem W_anchor_eq_zero (hC : C ∈ boxI) :
    W_fixed C (-fig.H) (anchorControl fig C) = 0 := by
  simpa only [W_of, V_of, add_zero, W_fixed, anchorControl] using (fig.htFam_anchor C hC).2.1

theorem W_anchor_signs (hC : C ∈ boxI) :
    W_fixed C (-fig.H) (8768 / 10000) < 0 ∧ 0 < W_fixed C (-fig.H) (8769 / 10000) := by
  have hm := strictMonoOn_W_anchor fig hC
  have ht := anchorControl_mem fig hC
  obtain ⟨hl, hr⟩ := (fig.htFam_anchor C hC).2.2
  rw [← W_anchor_eq_zero fig hC]
  exact ⟨hm (left_mem_Icc.mpr (by norm_num)) ht hl, hm ht (right_mem_Icc.mpr (by norm_num)) hr⟩

theorem strictAntiOn_anchorControl : StrictAntiOn (anchorControl fig) boxI := by
  intro c hc d hd hcd
  have ht := anchorControl_mem fig hc
  apply ((strictMonoOn_W_anchor fig hd).lt_iff_lt (anchorControl_mem fig hd) ht).mp
  rw [W_anchor_eq_zero fig hd]
  have h := W_fixed_sub d c (-fig.H) (anchorControl fig c)
  rw [W_anchor_eq_zero fig hc, sub_zero] at h
  rw [h]
  exact mul_pos (sub_pos.mpr hcd) (W_C_fixed_anchor_pos fig ht)

theorem continuousOn_anchorControl : ContinuousOn (anchorControl fig) boxI := by
  intro C hC
  have ht : anchorControl fig C ∈ Ioo (8768 / 10000) (8769 / 10000) :=
    (fig.htFam_anchor C hC).2.2
  have hW (u : ℝ) := (hasDerivAt_W_level C (-fig.H) u).continuousAt.continuousWithinAt
    (s := boxI)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨u, hu, hlt⟩ := exists_between (max_lt ha ht.1)
    have hm : u ∈ anchorBracket := ⟨(max_lt_iff.mp hu).2.le, (hlt.trans ht.2).le⟩
    have hneg := strictMonoOn_W_anchor fig hC hm (anchorControl_mem fig hC) hlt
    rw [W_anchor_eq_zero fig hC] at hneg
    filter_upwards [self_mem_nhdsWithin, (hW u).tendsto.eventually_lt_const hneg] with c hc h
    apply (max_lt_iff.mp hu).1.trans
    apply ((strictMonoOn_W_anchor fig hc).lt_iff_lt hm (anchorControl_mem fig hc)).mp
    rwa [W_anchor_eq_zero fig hc]
  · obtain ⟨u, hlt, hu⟩ := exists_between (lt_min hb ht.2)
    have hm : u ∈ anchorBracket := ⟨(ht.1.trans hlt).le, (lt_min_iff.mp hu).2.le⟩
    have hpos := strictMonoOn_W_anchor fig hC (anchorControl_mem fig hC) hm hlt
    rw [W_anchor_eq_zero fig hC] at hpos
    filter_upwards [self_mem_nhdsWithin, (hW u).tendsto.eventually_const_lt hpos] with c hc h
    apply lt_trans _ (lt_min_iff.mp hu).1
    apply ((strictMonoOn_W_anchor fig hc).lt_iff_lt (anchorControl_mem fig hc) hm).mp
    rwa [W_anchor_eq_zero fig hc]

theorem anchorControl_image :
    anchorControl fig '' boxI = Icc (anchorControl fig (c0_center + 1 / 10 ^ 8))
      (anchorControl fig (c0_center - 1 / 10 ^ 8)) :=
  (continuousOn_anchorControl fig).image_Icc_of_antitoneOn (by linarith)
    (strictAntiOn_anchorControl fig).antitoneOn

theorem contDiffAt_W_C_fixed {n : ℕ∞ω} (x : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ n (W_C_fixed x) s := by
  have he : ContDiffAt ℝ n ell s :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (one_sub_sq_pos hs).ne'
  have hn := (ell_pos hs).ne'
  exact ((contDiffAt_const.mul (contDiffAt_id.pow 3)).div (he.pow 3) (pow_ne_zero 3 hn)).add
    (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.div he hn)))

theorem hasDerivWithinAt_anchorControl (hC : C ∈ boxI) :
    HasDerivWithinAt (anchorControl fig)
      (-W_C_fixed (-fig.H) (anchorControl fig C) /
        (-anchorControl fig C * k_ss (-fig.H) (anchorControl fig C) C)) boxI C := by
  let t := anchorControl fig
  let x := -fig.H
  have hm := anchorControl_mem fig hC
  have hs := anchorBracket_subset hm
  have hpos := W_control_anchor_pos fig hC hm
  have hd : HasDerivAt (W_fixed C x) (-t C * k_ss x (t C) C) (t C) :=
    hasDerivAt_W_control hs x C
  have ht : Tendsto t (𝓝[boxI \ {C}] C) (𝓝 (t C)) :=
    ((continuousOn_anchorControl fig C hC).mono sdiff_subset).tendsto
  have ht' : Tendsto t (𝓝[boxI \ {C}] C) (𝓝[≠] (t C)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact fun he => hc.2 ((strictAntiOn_anchorControl fig).injOn hc.1 hC he)
  have hden := hd.tendsto_slope.comp ht'
  have hnum := (contDiffAt_W_C_fixed (n := 0) x hs).continuousAt.tendsto.comp ht
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine (hnum.neg.div hden hpos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin, hden.eventually_ne hpos.ne'] with c hc hn
  have hsub := sub_smul_slope (W_fixed C x) (t C) (t c)
  rw [smul_eq_mul, vsub_eq_sub, W_anchor_eq_zero fig hC, sub_zero] at hsub
  have ha := W_fixed_sub c C x (t c)
  rw [W_anchor_eq_zero fig hc.1] at ha
  change -W_C_fixed x (t c) / slope (W_fixed C x) (t C) (t c) = slope t C c
  rw [Function.comp_apply] at hn
  rw [div_eq_iff hn, slope_def_field t, div_mul_eq_mul_div, hsub,
    eq_div_iff (sub_ne_zero.mpr hc.2)]
  linarith only [ha]

theorem uniqueDiffOn_boxI : UniqueDiffOn ℝ boxI :=
  uniqueDiffOn_Icc (by linarith)

def dotT (C x : ℝ) : ℝ := derivWithin (fun c => fig.tFam c x) boxI C

theorem dotT_anchor (hC : C ∈ boxI) :
    dotT fig C (-fig.H) = -W_C_fixed (-fig.H) (anchorControl fig C) /
      (-anchorControl fig C * k_ss (-fig.H) (anchorControl fig C) C) :=
  (hasDerivWithinAt_anchorControl fig hC).derivWithin (uniqueDiffOn_boxI C hC)

theorem dotT_anchor_neg (hC : C ∈ boxI) : dotT fig C (-fig.H) < 0 := by
  rw [dotT_anchor fig hC]
  have ht := anchorControl_mem fig hC
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (W_C_fixed_anchor_pos fig ht))
    (W_control_anchor_pos fig hC ht)

theorem contDiffOn_anchorControl : ContDiffOn ℝ ∞ (anchorControl fig) boxI := by
  have hs (c : ℝ) (hc : c ∈ boxI) := anchorBracket_subset (anchorControl_mem fig hc)
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using continuousOn_anchorControl fig
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin uniqueDiffOn_boxI]
    refine ⟨fun c hc => (hasDerivWithinAt_anchorControl fig hc).differentiableWithinAt,
      by simp, ?_⟩
    have he : ContDiffOn ℝ n (fun c => ell (anchorControl fig c)) boxI :=
      (contDiffOn_const.sub (ih.pow 2)).sqrt fun c hc => (one_sub_sq_pos (hs c hc)).ne'
    have hw : ContDiffOn ℝ n (fun c => W_C_fixed (-fig.H) (anchorControl fig c)) boxI :=
      fun c hc => (contDiffAt_W_C_fixed _ (hs c hc)).comp_contDiffWithinAt c (ih c hc)
    have hq : ContDiffOn ℝ n (fun c => Q_poly c (-fig.H) (anchorControl fig c)) boxI := by
      unfold Q_poly A_coef B_coef
      fun_prop
    have hd := ih.neg.mul (hq.div (he.pow 5) fun c hc => pow_ne_zero 5 (ell_pos (hs c hc)).ne')
    exact (hw.neg.div hd fun c hc =>
      (W_control_anchor_pos fig hc (anchorControl_mem fig hc)).ne').congr fun _ hc =>
        dotT_anchor fig hc

def dotZ (C x : ℝ) : ℝ :=
  derivWithin (fun c => Z_of c (fig.tFam c) (fun _ => 0) x) boxI C

def ddotZ (C x : ℝ) : ℝ := derivWithin (fun c => dotZ fig c x) boxI C

theorem Z_anchor (hC : C ∈ boxI) :
    Z_of C (fig.tFam C) (fun _ => 0) (-fig.H) = -2 * (1 - C * sin fig.H) := by
  have hw := (fig.htFam_anchor C hC).2.1
  unfold W_of B_coef at hw
  unfold Z_of B_coef
  rw [sin_neg] at hw ⊢
  linear_combination hw

theorem hasDerivWithinAt_Z_anchor (hC : C ∈ boxI) :
    HasDerivWithinAt (fun c => Z_of c (fig.tFam c) (fun _ => 0) (-fig.H))
      (2 * sin fig.H) boxI C := by
  have hd := (((hasDerivAt_id' C).mul_const (sin fig.H)).const_sub 1).const_mul (-2)
  rw [one_mul, neg_mul_neg] at hd
  exact hd.hasDerivWithinAt.congr_of_mem (fun _ hc => Z_anchor fig hc) hC

theorem dotZ_anchor (hC : C ∈ boxI) : dotZ fig C (-fig.H) = 2 * sin fig.H :=
  (hasDerivWithinAt_Z_anchor fig hC).derivWithin (uniqueDiffOn_boxI C hC)

theorem hasDerivWithinAt_dotZ_anchor (hC : C ∈ boxI) :
    HasDerivWithinAt (fun c => dotZ fig c (-fig.H)) 0 boxI C :=
  (hasDerivWithinAt_const C boxI (2 * sin fig.H)).congr_of_mem (fun _ hc => dotZ_anchor fig hc) hC

theorem ddotZ_anchor (hC : C ∈ boxI) : ddotZ fig C (-fig.H) = 0 :=
  (hasDerivWithinAt_dotZ_anchor fig hC).derivWithin (uniqueDiffOn_boxI C hC)

end

end DelaunayChains.LimitFigure
