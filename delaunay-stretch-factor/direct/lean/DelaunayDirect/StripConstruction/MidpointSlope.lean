import DelaunayDirect.StripConstruction.PairSchedule

noncomputable section
namespace DelaunayDirect.StripConstruction.GroupProfile

open Real Set DirectModel

variable (p : GroupProfile) (C : ℝ) (V : ℝ → ℝ)

def Minimizes : Prop :=
  ∀ r ∈ domR, IsMinOn (odeObj C r (V r)) (Ioo 0 P_pi2) (p.β r)

theorem ofMatch_minimizes (M : MatchingRootBounds) :
    (ofMatch M).Minimizes M.C_circ (M.V_fam M.C_circ) :=
  fun r hr => isMinOn_iff.mpr (M.hbeta_min _ M.hmatch.1.1 r hr)

def odeSlope (r : ℝ) : ℝ := odeObj C r (V r) (p.β r)

def odeSlopeRate (r : ℝ) : ℝ :=
  p.odeSlope C V r / sin (p.β r) +
    tan (p.β r / 2) / (2 * cos (p.β r)) * (C * sin (r + p.β r))

variable {C V} {a r : ℝ}

theorem hasDerivWithinAt_of_min (hV : IsRegularODE a C domR V)
    (hm : p.Minimizes C V) (hr : r ∈ domR) :
    HasDerivWithinAt V (p.odeSlope C V r) domR r := by
  refine (hV.2 r hr).2.congr_deriv ?_
  unfold odeRHS
  refine IsLeast.csInf_eq ⟨⟨p.β r, p.beta_mem _ hr, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact isMinOn_iff.mp (hm r hr) t ht

theorem hasDerivAt_of_min (hV : IsRegularODE a C domR V)
    (hm : p.Minimizes C V) (hr : r ∈ interior domR) :
    HasDerivAt V (p.odeSlope C V r) r :=
  (p.hasDerivWithinAt_of_min hV hm (interior_subset hr)).hasDerivAt
    (mem_interior_iff_mem_nhds.mp hr)

private theorem denominators (hr : r ∈ domR) :
    sin (p.β r) ≠ 0 ∧ 2 * cos (p.β r) ≠ 0 ∧ cos (p.β r / 2) ≠ 0 := by
  obtain ⟨hl, hu⟩ := p.beta_mem r hr
  refine ⟨(sin_pos_of_pos_of_lt_pi hl (hu.trans (half_lt_self pi_pos))).ne',
    mul_ne_zero two_ne_zero (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hu⟩).ne',
    (cos_pos_of_mem_Ioo ?_).ne'⟩
  constructor <;> linarith [pi_pos]

private theorem odeObj_mul_inv (C x w v : ℝ) :
    odeObj C x w v = w * (sin v)⁻¹ - tan (v / 2) / (2 * cos v) * (1 + C * cos (x + v)) := by
  rw [odeObj, div_eq_mul_inv w]

theorem hasDerivAt_odeSlope (hV : IsRegularODE a C domR V)
    (hm : p.Minimizes C V) (hr : r ∈ interior domR) :
    HasDerivAt (p.odeSlope C V) (p.odeSlopeRate C V r) r := by
  have hj := interior_subset hr
  obtain ⟨hs, hc, ht⟩ := p.denominators hj
  have hb := (differentiableAt_of_deriv_ne_zero (p.beta_deriv_neg r hr).ne).hasDerivAt
  have hv := p.hasDerivAt_of_min hV hm hr
  have hi := hb.sin.fun_inv hs
  have hq := (((hasDerivAt_tan ht).comp r (hb.div_const 2)).fun_div
    (hb.cos.const_mul 2) hc).differentiableAt.hasDerivAt
  have hfix := ((hb.const_add r).cos.const_mul C).const_add 1
  have hmove := (((hasDerivAt_id' r).fun_add hb).cos.const_mul C).const_add 1
  have hlocal := ((hm r hj).isLocalMin (isOpen_Ioo.mem_nhds (p.beta_mem r hj))).comp_continuous
    hb.continuousAt
  simp only [Function.comp_def, odeObj_mul_inv] at hlocal
  have hstat := hlocal.hasDerivAt_eq_zero ((hi.const_mul (V r)).fun_sub (hq.fun_mul hfix))
  change HasDerivAt (fun x => odeObj C x (V x) (p.β x)) _ r
  simp only [odeObj_mul_inv]
  refine ((hv.fun_mul hi).fun_sub (hq.fun_mul hmove)).congr_deriv ?_
  simp only [Function.comp_apply, odeSlopeRate] at hstat ⊢
  linear_combination hstat

private theorem continuousOn_factor :
    ContinuousOn (fun x => tan (p.β x / 2) / (2 * cos (p.β x))) domR := by
  have hb := p.beta_continuousOn
  have ht : ContinuousOn (fun x => tan (p.β x / 2)) domR := by
    simp only [tan_eq_sin_div_cos]
    exact (continuous_sin.comp_continuousOn' (hb.div_const 2)).div
      (continuous_cos.comp_continuousOn' (hb.div_const 2)) fun _ hx => (p.denominators hx).2.2
  exact ht.div (continuousOn_const.mul (continuous_cos.comp_continuousOn' hb))
    fun _ hx => (p.denominators hx).2.1

theorem continuousOn_odeSlope (hV : ContinuousOn V domR) (C : ℝ) :
    ContinuousOn (p.odeSlope C V) domR := by
  have hb := p.beta_continuousOn
  have hs := hV.div (continuous_sin.comp_continuousOn' hb) fun _ hx => (p.denominators hx).1
  exact hs.sub (p.continuousOn_factor.mul (continuousOn_const.add
    (continuousOn_const.mul (continuous_cos.comp_continuousOn' (continuousOn_id.add hb)))))

theorem continuousOn_odeSlopeRate (hV : ContinuousOn V domR) (C : ℝ) :
    ContinuousOn (p.odeSlopeRate C V) domR := by
  have hb := p.beta_continuousOn
  have hs := (p.continuousOn_odeSlope hV C).div (continuous_sin.comp_continuousOn' hb)
    fun _ hx => (p.denominators hx).1
  exact hs.add (p.continuousOn_factor.mul (continuousOn_const.mul
    (continuous_sin.comp_continuousOn' (continuousOn_id.add hb))))

end DelaunayDirect.StripConstruction.GroupProfile
