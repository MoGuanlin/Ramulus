import DelaunayChains.LimitFigure.RunLoss
import DelaunayChains.LimitFigure.AnchoredOpt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

def controlLoss (a g : ℝ) (h s t : ℝ → ℝ) : ℝ :=
  ∫ x in a..g, h x / s x * (s x - t x) ^ 2

variable {C a g : ℝ} {s h X F : ℝ → ℝ}

private theorem controlLoss_spec {t : ℝ → ℝ} (hag : a < g)
    (hc : ContinuousOn (fun x => h x / s x * (s x - t x) ^ 2) (Icc a g))
    (hw : ∀ x ∈ Icc a g, 0 < h x / s x) :
    0 ≤ controlLoss a g h s t ∧ (controlLoss a g h s t = 0 ↔ EqOn s t (Icc a g)) := by
  have hn (x : ℝ) (hx : x ∈ Icc a g) :=
    mul_nonneg (hw x hx).le (sq_nonneg (s x - t x))
  refine ⟨intervalIntegral.integral_nonneg hag.le hn, ?_, ?_⟩
  · intro hz x hx
    by_contra hne
    have hpos := intervalIntegral.integral_pos hag hc
      (fun y hy => hn y (Ioc_subset_Icc_self hy))
      ⟨x, hx, mul_pos (hw x hx) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩
    exact hpos.ne' hz
  · intro he
    unfold controlLoss
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hag.le]
    intro x hx
    simp [he hx]

theorem IsRun.loss (R : IsRun C a g s h X F) (fig : LimitFigureBounds)
    (hC : C ∈ boxI) (hag : a < g) (hI : Icc a g ⊆ J_anchor fig.H)
    (hh : ∀ x ∈ Icc a g, 0 < h x) :
    let t := fig.tFam C
    let P := fun x => runPotential C t x (h x) (X x) (F x)
    0 ≤ controlLoss a g h s t ∧
      P g - P a ≤ -(1 / 10) * controlLoss a g h s t ∧
      (controlLoss a g h s t = 0 ↔ EqOn s t (Icc a g)) ∧
      (P g = P a ↔ EqOn s t (Icc a g)) := by
  intro t P
  have ht := (fig.htFam_anchor C hC).1
  have hs (x) (hx : x ∈ Icc a g) := (R.control x hx).mem_Ioo.1
  have ch : ContinuousOn h (Icc a g) := fun x hx => (R.flow x hx).height.continuousWithinAt
  have ct : ContinuousOn t (Icc a g) :=
    fun x hx => ((ht x (hI hx)).2.2.2.mono hI).continuousWithinAt
  let w := fun x => h x / s x * (s x - t x) ^ 2
  have cw : ContinuousOn w (Icc a g) :=
    (ch.div R.continuous (fun x hx => (hs x hx).ne')).mul ((R.continuous.sub ct).pow 2)
  obtain ⟨hn, hz⟩ := controlLoss_spec hag cw (fun x hx => div_pos (hh x hx) (hs x hx))
  let d := fun x => runRate C x (h x) (s x) (t x)
  have hd (x) (hx : x ∈ Icc a g) : HasDerivWithinAt P (d x) (Icc a g) x :=
    hasDerivWithinAt_runPotential ht hI hx (hs x hx) (R.flow x hx)
  have cp : ContinuousOn P (Icc a g) := fun x hx => (hd x hx).continuousWithinAt
  have di (x) (hx : x ∈ Ioo a g) : HasDerivAt P (d x) x :=
    (hd x (mem_Icc_of_Ioo hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hb (x) (hx : x ∈ Icc a g) :=
    runRate_loss hC (hh x hx) (R.control x hx) (matched_control fig hC (hI hx))
  have hl : P g - P a ≤ -(1 / 10) * controlLoss a g h s t := by
    change P g - P a ≤ -(1 / 10) * ∫ x in a..g, w x
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := d) hag.le cp
      (fun x hx => (di x hx).hasDerivWithinAt) (cw.const_mul _).integrableOn_Icc
      (fun x hx => (hb x (mem_Icc_of_Ioo hx)).1)
  refine ⟨hn, hl, hz, ?_, ?_⟩
  · intro he
    exact hz.mp (by linarith)
  · intro he
    have hzero (x) (hx : x ∈ Ioo a g) : HasDerivAt P 0 x :=
      (di x hx).congr_deriv ((hb x (mem_Icc_of_Ioo hx)).2.mpr (he (mem_Icc_of_Ioo hx)))
    have hfg := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun _ => 0) hag.le cp hzero intervalIntegrable_const
    exact sub_eq_zero.mp (hfg.symm.trans intervalIntegral.integral_zero)

variable (fig : LimitFigureBounds)

theorem runPotential_initial (hC : C ∈ boxI) :
    runPotential C (fig.tFam C) (-fig.H) fig.H
      (2 * fig.H * sin fig.H) (2 * fig.H) = 0 := by
  have hw := (fig.htFam_anchor C hC).2.1
  unfold W_of B_coef at hw
  unfold runPotential Z_of B_coef
  rw [sin_neg] at hw ⊢
  linear_combination fig.H * hw

def postSwitchPotential (C : ℝ) (y : ℝ × ℝ) (b X F : ℝ) : ℝ :=
  let u := y.1 + y.2 - fig.wfun y.2
  let h := rho_ratio fig.wfun y.2 * b
  runPotential C (fig.tFam C) (j_arg fig.wfun y.1 y.2) h (X + 2 * h * sin u) (F + 2 * h)

def switchJump (C : ℝ) (y : ℝ × ℝ) (b X F : ℝ) : ℝ :=
  postSwitchPotential fig C y b X F - runPotential C (fig.tFam C) y.1 b X F

theorem switchJump_eq (C : ℝ) (y : ℝ × ℝ) (b X F : ℝ) :
    switchJump fig C y b X F = -b * D fig C y := by
  have hj : j_arg fig.wfun y.1 y.2 = -(y.1 + y.2 - fig.wfun y.2) := by
    unfold j_arg
    ring
  simp only [switchJump, postSwitchPotential, runPotential, D, Phi_of, Z_of, W_of, B_coef, hj, sin_neg]
  ring

theorem switch_loss {y : ℝ × ℝ} (hy : y ∈ boxB) {b : ℝ} (hb : 0 < b) (X F : ℝ) :
    switchJump fig fig.C_star y b X F ≤
      -(3 / 2000) * (b * ((y.1 - fig.g_star) ^ 2 + (y.2 - fig.q_star) ^ 2)) ∧
    (switchJump fig fig.C_star y b X F = 0 ↔ y = starAngles fig) := by
  rw [switchJump_eq]
  have hl := angular_loss fig hy
  refine ⟨?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hl hb.le]
  · intro he
    have hd := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hb.ne')
    have hz : (y.1 - fig.g_star) ^ 2 + (y.2 - fig.q_star) ^ 2 = 0 :=
      le_antisymm (by linarith only [hl, hd]) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    obtain ⟨hg, hq⟩ := sq_add_sq_eq_zero.mp hz
    exact Prod.ext (sub_eq_zero.mp hg) (sub_eq_zero.mp hq)
  · rintro rfl
    rw [D_star, mul_zero]

theorem IsRun.step_loss {y : ℝ × ℝ} (R : IsRun fig.C_star a y.1 s h X F)
    (hy : y ∈ boxB) (ha : a ∈ J_anchor fig.H) (hag : a < y.1)
    (hh : ∀ x ∈ Icc a y.1, 0 < h x) :
    let t := fig.tFam fig.C_star
    let b := h y.1
    let P₀ := runPotential fig.C_star t a (h a) (X a) (F a)
    let P₁ := postSwitchPotential fig fig.C_star y b (X y.1) (F y.1)
    1 / 10 * controlLoss a y.1 h s t +
      3 / 2000 * (b * ((y.1 - fig.g_star) ^ 2 + (y.2 - fig.q_star) ^ 2)) ≤ P₀ - P₁ ∧
    (P₁ = P₀ ↔ EqOn s t (Icc a y.1) ∧ y = starAngles fig) := by
  intro t b P₀ P₁
  let P := runPotential fig.C_star t y.1 b (X y.1) (F y.1)
  have hI : Icc a y.1 ⊆ J_anchor fig.H := Icc_subset_Icc ha.1 (g_mem_anchor fig hy).2
  have hb : 0 < b := hh y.1 (right_mem_Icc.mpr hag.le)
  obtain ⟨hn, hl, _, he⟩ := R.loss fig fig.hrootA.1 hag hI hh
  obtain ⟨hs, hj⟩ := switch_loss fig hy hb (X y.1) (F y.1)
  change P - P₀ ≤ -(1 / 10) * controlLoss a y.1 h s t at hl
  change P₁ - P ≤ -(3 / 2000) * (b * _) at hs
  change P = P₀ ↔ EqOn s t (Icc a y.1) at he
  change P₁ - P = 0 ↔ y = starAngles fig at hj
  refine ⟨by linarith only [hl, hs], ?_⟩
  rw [← he, ← hj, sub_eq_zero]
  constructor
  · intro h0
    have hrun : P ≤ P₀ := by linarith only [hl, hn]
    have hswitch : P₁ ≤ P := by
      have hnn := mul_nonneg hb.le
        (add_nonneg (sq_nonneg (y.1 - fig.g_star)) (sq_nonneg (y.2 - fig.q_star)))
      linarith only [hs, hnn]
    exact ⟨hrun.antisymm (h0 ▸ hswitch), hswitch.antisymm (h0.symm ▸ hrun)⟩
  · exact fun ⟨hrun, hswitch⟩ => hswitch.trans hrun

end

end DelaunayChains.LimitFigure
