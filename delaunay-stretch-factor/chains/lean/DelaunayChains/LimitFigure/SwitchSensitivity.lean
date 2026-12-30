import DelaunayChains.LimitFigure.AnchoredAngles

namespace DelaunayChains.LimitFigure

open ODEModel Real Set Filter
open scoped Topology ContDiff

noncomputable section

variable (fig : LimitFigureBounds) {q : ℝ} {y : ℝ × ℝ}

private theorem switch_spec (hq : q ∈ Ioo 0 (π / 2)) : IsSwitchAngle q (fig.wfun q) :=
  fig.hwfun_spec q hq.1 (hq.2.trans (half_lt_self pi_pos))

theorem wfun_mem_quadrant (hq : q ∈ Ioo 0 (π / 2)) :
    fig.wfun q ∈ Ioo 0 (π / 2) := by
  obtain ⟨hw, hwq, _⟩ := switch_spec fig hq
  exact ⟨hw, hwq.trans hq.2⟩

theorem switch_denominators_pos (hq : q ∈ Ioo 0 (π / 2)) :
    0 < 1 + cos (fig.wfun q) ∧ 0 < sin q := by
  have hw := wfun_mem_quadrant fig hq
  exact ⟨add_pos zero_lt_one (cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hw.1, hw.2⟩),
    sin_pos_of_pos_of_lt_pi hq.1 (hq.2.trans (half_lt_self pi_pos))⟩

private theorem strictMonoOn_add_sin :
    StrictMonoOn (fun x => x + sin x) (Icc 0 (π / 2)) := by
  have hs : Icc 0 (π / 2) ⊆ Icc (-(π / 2)) (π / 2) :=
    Icc_subset_Icc_left (neg_nonpos.mpr pi_div_two_pos.le)
  intro x hx z hz hxz
  exact add_lt_add_of_lt_of_le hxz (monotoneOn_sin (hs hx) (hs hz) hxz.le)

theorem isSwitchAngle_iff_eq_wfun (hq : q ∈ Ioo 0 (π / 2)) {w : ℝ} :
    IsSwitchAngle q w ↔ w = fig.wfun q := by
  have hw := switch_spec fig hq
  refine ⟨fun h => strictMonoOn_add_sin.injOn ⟨h.1.le, (h.2.1.trans hq.2).le⟩
    (Ioo_subset_Icc_self (wfun_mem_quadrant fig hq)) (h.2.2.trans hw.2.2.symm), ?_⟩
  rintro rfl
  exact hw

include fig in
theorem switch_bracket_signs (hy : y ∈ boxB) :
    293 / 10000 + sin (293 / 10000) < y.2 - sin y.2 ∧
      y.2 - sin y.2 < 294 / 10000 + sin (294 / 10000) := by
  have hq := q_mem_quadrant hy
  have hw := Ioo_subset_Icc_self (wfun_mem_quadrant fig hq)
  obtain ⟨hl, hu⟩ := fig.hstrip_w y hy
  rw [← (switch_spec fig hq).2.2]
  exact ⟨strictMonoOn_add_sin ⟨by norm_num, by linarith [one_le_pi_div_two]⟩ hw hl,
    strictMonoOn_add_sin hw ⟨by norm_num, by linarith [one_le_pi_div_two]⟩ hu⟩

theorem contDiffOn_wfun : ContDiffOn ℝ ∞ fig.wfun (Ioo 0 (π / 2)) := by
  have hd : DifferentiableOn ℝ fig.wfun (Ioo 0 (π / 2)) :=
    fun _ hq => (hasDerivAt_wfun fig hq).differentiableAt.differentiableWithinAt
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hd, by simp, ?_⟩
    have hn : ContDiffOn ℝ n (fun r => 1 - cos r) (Ioo 0 (π / 2)) :=
      contDiffOn_const.sub contDiffOn_id.cos
    have hv : ContDiffOn ℝ n (fun r => 1 + cos (fig.wfun r)) (Ioo 0 (π / 2)) :=
      contDiffOn_const.add ih.cos
    exact (hn.div hv fun _ hr => (switch_denominators_pos fig hr).1.ne').congr
      fun _ hr => (hasDerivAt_wfun fig hr).deriv

theorem contDiffOn_rho_ratio :
    ContDiffOn ℝ ∞ (rho_ratio fig.wfun) (Ioo 0 (π / 2)) :=
  (contDiffOn_wfun fig).sin.div contDiffOn_id.sin
    fun _ hq => (switch_denominators_pos fig hq).2.ne'

theorem contDiffAt_switch (hy : y ∈ boxB) :
    ContDiffAt ℝ ∞ fig.wfun y.2 ∧ ContDiffAt ℝ ∞ (rho_ratio fig.wfun) y.2 ∧
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => j_arg fig.wfun p.1 p.2) y := by
  have hq := isOpen_Ioo.mem_nhds (q_mem_quadrant hy)
  have hw := (contDiffOn_wfun fig).contDiffAt hq
  exact ⟨hw, (contDiffOn_rho_ratio fig).contDiffAt hq,
    (contDiffAt_fst.neg.sub contDiffAt_snd).add (hw.comp y contDiffAt_snd)⟩

private theorem one_sub_cos_pos (hq : q ∈ Ioo 0 (π / 2)) : 0 < 1 - cos q := by
  have h := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hq.2.le hq.1
  rw [cos_zero] at h
  exact sub_pos.mpr h

theorem deriv_wfun_pos (hq : q ∈ Ioo 0 (π / 2)) : 0 < deriv fig.wfun q := by
  rw [(hasDerivAt_wfun fig hq).deriv]
  exact div_pos (one_sub_cos_pos hq) (switch_denominators_pos fig hq).1

private theorem strictMonoOn_sub_sin :
    StrictMonoOn (fun x => x - sin x) (Ioo 0 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (by fun_prop) ?_
  intro x hx
  rw [((hasDerivAt_id' x).fun_sub (hasDerivAt_sin x)).deriv]
  exact one_sub_cos_pos (interior_subset hx)

theorem strictMonoOn_wfun : StrictMonoOn fig.wfun (Ioo 0 (π / 2)) := by
  intro a ha b hb hab
  apply (strictMonoOn_add_sin.lt_iff_lt (Ioo_subset_Icc_self (wfun_mem_quadrant fig ha))
    (Ioo_subset_Icc_self (wfun_mem_quadrant fig hb))).mp
  rw [(switch_spec fig ha).2.2, (switch_spec fig hb).2.2]
  exact strictMonoOn_sub_sin ha hb hab

theorem wfun_image :
    fig.wfun '' Icc (q0_center - 1 / 10 ^ 6) (q0_center + 1 / 10 ^ 6) =
      Icc (fig.wfun (q0_center - 1 / 10 ^ 6)) (fig.wfun (q0_center + 1 / 10 ^ 6)) := by
  have hs : Icc (q0_center - 1 / 10 ^ 6) (q0_center + 1 / 10 ^ 6) ⊆ Ioo 0 (π / 2) := by
    intro r hr
    apply q_mem_quadrant (p := (g0_center, r))
    exact ⟨by norm_num, abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  exact ((contDiffOn_wfun fig).continuousOn.mono hs).image_Icc_of_monotoneOn (by linarith)
    ((strictMonoOn_wfun fig).monotoneOn.mono hs)

def w_q (q : ℝ) : ℝ := (1 - cos q) / (1 + cos (fig.wfun q))

def w_qq (q : ℝ) : ℝ :=
  (sin q + sin (fig.wfun q) * w_q fig q ^ 2) / (1 + cos (fig.wfun q))

def j_q (q : ℝ) : ℝ := w_q fig q - 1

def rho_q (q : ℝ) : ℝ :=
  (cos (fig.wfun q) * w_q fig q - rho_ratio fig.wfun q * cos q) / sin q

def rho_qq (q : ℝ) : ℝ :=
  (cos (fig.wfun q) * w_qq fig q - sin (fig.wfun q) * w_q fig q ^ 2 -
    2 * rho_q fig q * cos q + rho_ratio fig.wfun q * sin q) / sin q

private theorem hasDerivAt_ratio {a b : ℝ → ℝ} {a' b' : ℝ}
    (ha : HasDerivAt a a' q) (hb : HasDerivAt b b' q) (h : 0 < b q) :
    HasDerivAt (fun r => a r / b r) ((a' - a q / b q * b') / b q) q := by
  refine (ha.fun_div hb h.ne').congr_deriv ?_
  field_simp

theorem hasDerivAt_w_q (hq : q ∈ Ioo 0 (π / 2)) :
    HasDerivAt (w_q fig) (w_qq fig q) q := by
  have hw : HasDerivAt fig.wfun (w_q fig q) q := hasDerivAt_wfun fig hq
  refine (hasDerivAt_ratio ((hasDerivAt_cos q).const_sub 1) (hw.cos.const_add 1)
    (switch_denominators_pos fig hq).1).congr_deriv ?_
  unfold w_qq w_q
  ring

theorem hasDerivAt_j_arg_g (g q : ℝ) :
    HasDerivAt (fun s => j_arg fig.wfun s q) (-1) g :=
  ((hasDerivAt_id' g).neg.sub_const q).add_const (fig.wfun q)

theorem hasDerivAt_j_arg_q (g : ℝ) (hq : q ∈ Ioo 0 (π / 2)) :
    HasDerivAt (j_arg fig.wfun g) (j_q fig q) q := by
  refine (((hasDerivAt_id' q).const_sub (-g)).add (hasDerivAt_wfun fig hq)).congr_deriv ?_
  rw [j_q, sub_eq_add_neg (w_q fig q)]
  exact add_comm _ _

theorem hasDerivAt_j_q (hq : q ∈ Ioo 0 (π / 2)) :
    HasDerivAt (j_q fig) (w_qq fig q) q :=
  (hasDerivAt_w_q fig hq).sub_const 1

theorem hasDerivAt_rho_ratio (hq : q ∈ Ioo 0 (π / 2)) :
    HasDerivAt (rho_ratio fig.wfun) (rho_q fig q) q :=
  hasDerivAt_ratio (hasDerivAt_wfun fig hq).sin (hasDerivAt_sin q)
    (switch_denominators_pos fig hq).2

theorem hasDerivAt_rho_q (hq : q ∈ Ioo 0 (π / 2)) :
    HasDerivAt (rho_q fig) (rho_qq fig q) q := by
  have hw : HasDerivAt fig.wfun (w_q fig q) q := hasDerivAt_wfun fig hq
  have hn := (hw.cos.fun_mul (hasDerivAt_w_q fig hq)).fun_sub
    ((hasDerivAt_rho_ratio fig hq).fun_mul (hasDerivAt_cos q))
  refine (hasDerivAt_ratio hn (hasDerivAt_sin q)
    (switch_denominators_pos fig hq).2).congr_deriv ?_
  unfold rho_qq rho_q
  ring

private theorem derivatives_of_quadrant {f f₁ : ℝ → ℝ} {d : ℝ}
    (hq : q ∈ Ioo 0 (π / 2)) (h₁ : ∀ r ∈ Ioo 0 (π / 2), HasDerivAt f (f₁ r) r)
    (h₂ : HasDerivAt f₁ d q) :
    deriv f q = f₁ q ∧ deriv (deriv f) q = d := by
  have he : deriv f =ᶠ[𝓝 q] f₁ := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr using (h₁ r hr).deriv
  exact ⟨he.self_of_nhds, he.deriv_eq.trans h₂.deriv⟩

theorem wfun_derivatives (hy : y ∈ boxB) :
    deriv fig.wfun y.2 = w_q fig y.2 ∧ deriv (deriv fig.wfun) y.2 = w_qq fig y.2 :=
  derivatives_of_quadrant (q_mem_quadrant hy) (fun _ hr => hasDerivAt_wfun fig hr)
    (hasDerivAt_w_q fig (q_mem_quadrant hy))

theorem j_arg_derivatives (hy : y ∈ boxB) :
    deriv (fun s => j_arg fig.wfun s y.2) y.1 = -1 ∧
      deriv (j_arg fig.wfun y.1) y.2 = j_q fig y.2 ∧
      deriv (deriv (j_arg fig.wfun y.1)) y.2 = w_qq fig y.2 :=
  ⟨(hasDerivAt_j_arg_g fig y.1 y.2).deriv,
    derivatives_of_quadrant (q_mem_quadrant hy) (fun _ hr => hasDerivAt_j_arg_q fig y.1 hr)
      (hasDerivAt_j_q fig (q_mem_quadrant hy))⟩

theorem rho_ratio_derivatives (hy : y ∈ boxB) :
    deriv (rho_ratio fig.wfun) y.2 = rho_q fig y.2 ∧
      deriv (deriv (rho_ratio fig.wfun)) y.2 = rho_qq fig y.2 :=
  derivatives_of_quadrant (q_mem_quadrant hy) (fun _ hr => hasDerivAt_rho_ratio fig hr)
    (hasDerivAt_rho_q fig (q_mem_quadrant hy))

end

end DelaunayChains.LimitFigure
