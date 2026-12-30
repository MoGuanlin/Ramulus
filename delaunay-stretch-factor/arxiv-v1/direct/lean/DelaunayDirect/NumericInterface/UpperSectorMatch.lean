module

public import DelaunayDirect.NumericInterface.UpperSectorSpan
public import DelaunayDirect.NumericInterface.UpperSectorTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set Filter ContactSide SectorSpan
open scoped Topology

namespace ODERootData

variable (R : ODERootData)

theorem L_star_mem : R.L_star ∈ Ioc 0 0.684 :=
  ⟨R.L_star_bounds.1, R.L_star_bounds.2.1.le⟩

theorem neg_p_sub_L_star : -R.p - R.L_star = R.q := by
  linarith only [R.neg_q_sub_L_star]

def capSpan (C : ℝ) : ℝ := R.capB incoming C - R.capB outgoing C

theorem capSpan_star : R.capSpan R.C_star = R.L_star := by
  rw [capSpan, R.capB_star, R.capB_star, R.L_star_eq]
  rfl

theorem hasDerivAt_capSpan :
    HasDerivAt R.capSpan ((cos R.A_0 + cos R.E_0) /
      ((1 - cos R.A_0) * (1 + cos R.E_0))) R.C_star := by
  refine ((R.hasDerivAt_capB incoming).fun_sub (R.hasDerivAt_capB outgoing)).congr_deriv ?_
  simp only [w, capAngle, sign, one_mul, neg_one_mul, sub_neg_eq_add]
  field_simp [(slope_denoms R.A_0_mem).2.ne', (slope_denoms R.E_0_mem).1.ne']
  ring

theorem deriv_capSpan_pos : 0 < deriv R.capSpan R.C_star := by
  rw [R.hasDerivAt_capSpan.deriv]
  exact div_pos (by linarith [R.cos_A_0_gt, R.cos_E_0_gt])
    (mul_pos (slope_denoms R.A_0_mem).2 (slope_denoms R.E_0_mem).1)

theorem eventually_capSpan_ratio :
    ∀ᶠ C in 𝓝 R.C_star, SectorSpan.R (R.capSpan C) =
      sin (R.capB outgoing C) / sin (R.capB incoming C) := by
  have hL : Ioo 0 0.684 ∈ 𝓝 (R.capSpan R.C_star) := by
    rw [R.capSpan_star]
    exact Ioo_mem_nhds R.L_star_bounds.1 R.L_star_bounds.2.1
  have hb : Ioo 0 (π / 2) ∈ 𝓝 (R.capB incoming R.C_star) := by
    rw [R.capB_star]
    exact Ioo_mem_nhds R.A_0_mem.1 R.A_0_mem.2
  have he : Ioo 0 (π / 2) ∈ 𝓝 (R.capB outgoing R.C_star) := by
    rw [R.capB_star]
    exact Ioo_mem_nhds R.E_0_mem.1 R.E_0_mem.2
  filter_upwards [R.eventually_capB incoming, R.eventually_capB outgoing,
    R.hasDerivAt_capSpan.continuousAt.eventually_mem hL,
    (R.hasDerivAt_capB incoming).continuousAt.eventually_mem hb,
    (R.hasDerivAt_capB outgoing).continuousAt.eventually_mem he] with C hi ho hL' hb' he'
  have hs : sin (R.capB incoming C) + sin (R.capB outgoing C) = R.capSpan C := by
    simp only [coord, sign, one_mul, neg_one_mul] at hi ho
    unfold capSpan
    linarith only [hi, ho]
  have hm : 0 < cos ((R.capB incoming C + R.capB outgoing C) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hb'.1, he'.1, pi_pos], by linarith [hb'.2, he'.2]⟩
  exact (angle_identities ⟨hL'.1, hL'.2.le⟩ rfl hs hm.le).2.2

theorem spanRatio_star : SectorSpan.R R.L_star = R.t_star / R.s := by
  simpa only [R.capSpan_star, R.capB_star, capAngle, R.sin_A_0, R.sin_E_0] using
    R.eventually_capSpan_ratio.self_of_nhds

theorem j_p_eq_span : R.j R.p = SectorSpan.R R.L_star * R.g R.q := by
  rw [R.spanRatio_star, div_mul_eq_mul_div, ← R.V_star_eq, V_star,
    mul_div_cancel_left₀ _ (R.control_order.1.trans R.control_order.2.1).ne']

theorem jSlope_p_eq_span : R.jSlope R.p = -SectorSpan.R R.L_star * R.gSlope R.q := by
  rw [R.spanRatio_star, ← neg_div, div_mul_eq_mul_div, ← R.VT_star_eq, VT_star,
    mul_div_cancel_left₀ _ (R.control_order.1.trans R.control_order.2.1).ne']

def capGap (z L : ℝ) : ℝ := R.j z - SectorSpan.R L * R.g (-z - L)

theorem sin_capB_incoming_ne : sin (R.capB incoming R.C_star) ≠ 0 := by
  rw [R.capB_star, capAngle, R.sin_A_0]
  exact (R.control_order.1.trans R.control_order.2.1).ne'

theorem eventually_capGap (z : ℝ) :
    (R.capGap z ∘ R.capSpan) =ᶠ[𝓝 R.C_star] fun C =>
      (R.contactV incoming C (R.capB incoming C + z) -
       R.contactV outgoing C (R.capB incoming C + z)) / sin (R.capB incoming C) := by
  filter_upwards [R.eventually_capSpan_ratio,
    (R.hasDerivAt_capB incoming).sin.continuousAt.eventually_ne R.sin_capB_incoming_ne] with C hr hn
  have hq : -z - R.capSpan C = -(R.capB incoming C + z - R.capB outgoing C) := by
    rw [capSpan]
    ring
  simp only [Function.comp_apply, capGap, hr, contactV, capU, capPhase, sign, one_mul,
    neg_one_mul, add_sub_cancel_left, sub_div, mul_div_cancel_left₀ _ hn, div_mul_eq_mul_div, hq]

theorem hasDerivAt_capGap_comp : HasDerivAt (R.capGap R.p ∘ R.capSpan) 0 R.C_star := by
  have hb := R.hasDerivAt_capB incoming
  have hT := hb.add_const R.p
  have ht : R.capB incoming R.C_star + R.p = R.T_star := by rw [R.capB_star]; rfl
  have hv (v : ContactSide) :=
    (R.hasDerivAt_contact v (hasDerivAt_id' R.C_star) hT rfl ht).1
  have hd := (hv incoming).fun_sub (hv outgoing)
  refine ((hd.fun_div hb.sin R.sin_capB_incoming_ne).congr_deriv ?_).congr_of_eventuallyEq
    (R.eventually_capGap R.p)
  simp only [ht, (R.contact_first_order incoming).1, (R.contact_first_order outgoing).1,
    sub_self, zero_mul, zero_div]

theorem hasDerivAt_capGap {z L : ℝ} (hL : L ∈ Icc 0 0.684) (hz : -z - L ∈ Icc (-R.D) R.p) :
    HasDerivAt (R.capGap z)
      (SectorSpan.R L * R.gSlope (-z - L) - deriv SectorSpan.R L * R.g (-z - L)) L := by
  have hg := (R.hasDerivAt_g hz).comp L ((hasDerivAt_id' L).const_sub (-z))
  have hr := (hasDerivAt_R hL).differentiableAt.hasDerivAt
  refine ((hr.fun_mul hg).const_sub (R.j z)).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

theorem deriv_R_mul_g_q :
    deriv SectorSpan.R R.L_star * R.g R.q = SectorSpan.R R.L_star * R.gSlope R.q := by
  have hg := R.hasDerivAt_capGap (z := R.p) (mem_Icc_of_Ioc R.L_star_mem)
    (by rw [R.neg_p_sub_L_star]; exact R.q_mem)
  rw [R.neg_p_sub_L_star] at hg
  have hL := R.hasDerivAt_capSpan.differentiableAt.hasDerivAt
  have h := (hg.comp_of_eq R.C_star hL R.capSpan_star.symm).unique R.hasDerivAt_capGap_comp
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right R.deriv_capSpan_pos.ne')).symm

theorem sigma_mul_g_lt {z : ℝ} (hz : z ∈ Icc (-R.D) R.p) :
    R.sigma z * R.g z < (1 + ODE.c (R.sigma z)) * R.gSlope z := by
  have hc := ODE.c_pos (R.abs_sigma_lt hz)
  have he : (1 + ODE.c (R.sigma z)) * R.gSlope z - R.sigma z * R.g z =
      (1 + ODE.c (R.sigma z)) ^ 2 * (R.U_star * cos z - R.sigma z) / ODE.c (R.sigma z) ^ 2 := by
    have hs := ODE.c_sq (R.abs_sigma_lt hz)
    unfold gSlope g slope f ODE.slope ODE.f ODE.F ODE.Fx
    field_simp
    grind only
  rw [← sub_pos, he]
  exact div_pos (mul_pos (sq_pos_of_pos (add_pos zero_lt_one hc))
    (sub_pos.mpr ((R.state z hz).2.trans (R.one_lt_price_cos hz)))) (sq_pos_of_pos hc)

theorem alpha_eq_mu_iff {z L : ℝ} (hz : z ∈ Icc (-R.D) R.p) (hL : L ∈ Ioc 0 0.684) :
    R.alpha z = mu L ↔ deriv SectorSpan.R L * R.g z = SectorSpan.R L * R.gSlope z := by
  rw [alpha, mu_eq hL]
  by_cases hg : R.gSlope z = 0
  · have hn := R.sigma_mul_g_lt hz
    rw [hg, mul_zero] at hn
    simp [hg, (mul_ne_zero_iff.mp hn.ne).2, (deriv_R_pos hL).ne',
      (div_pos (R_pos hL) (deriv_R_pos hL)).ne]
  rw [div_eq_div_iff hg (deriv_R_pos hL).ne', mul_comm (R.g z)]

theorem alpha_q_eq_mu : R.alpha R.q = mu R.L_star :=
  (R.alpha_eq_mu_iff R.q_mem R.L_star_mem).mpr R.deriv_R_mul_g_q

end ODERootData

theorem SectorSpan.continuousOn_mu : ContinuousOn mu (Icc 0 0.684) :=
  fun _ h => (hasDerivAt_mu h).continuousAt.continuousWithinAt

namespace UpperSectorSpanCert

variable (S : UpperSectorSpanCert) {L : ℝ}
include S

theorem mu_range (hL : L ∈ Icc 0 0.684) : mu '' Icc 0 L = Icc 0 (mu L) := by
  have h := Icc_subset_Icc (le_refl (0 : ℝ)) hL.2
  rw [(continuousOn_mu.mono h).image_Icc_of_monotoneOn hL.1
    (S.strictMonoOn_mu.monotoneOn.mono h), mu_zero]

variable {R : ODERootData} (H : UpperSectorTraceCert R) (T : UpperTraceCert R)
include H T

theorem mu_image_eq_alpha_image :
    mu '' Icc 0 R.L_star = R.alpha '' Icc (-R.D) R.q := by
  rw [S.mu_range (mem_Icc_of_Ioc R.L_star_mem), H.alpha_range T, R.alpha_q_eq_mu]

end UpperSectorSpanCert

end DelaunayDirect
