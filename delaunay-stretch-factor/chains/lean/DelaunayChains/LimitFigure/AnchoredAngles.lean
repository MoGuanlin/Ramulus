import DelaunayChains.LimitFigure.RunKernel
import DelaunayChains.NumericInterface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace DelaunayChains.LimitFigure

open ODEModel Real Set Filter
open scoped Topology

noncomputable section

variable (fig : LimitFigureBounds)

def D (C : ℝ) (y : ℝ × ℝ) : ℝ :=
  Phi_of C (fig.tFam C) (fun _ => 0) fig.wfun y.1 y.2

theorem q_mem_quadrant {p : ℝ × ℝ} (hp : p ∈ boxB) : p.2 ∈ Ioo 0 (π / 2) := by
  have h := abs_le.mp hp.2
  unfold q0_center at h
  constructor <;> linarith [one_le_pi_div_two]

theorem switch_order {p y : ℝ × ℝ} (hp : p ∈ boxB) (hy : y ∈ boxB) :
    -fig.H < j_arg fig.wfun p.1 p.2 ∧ j_arg fig.wfun p.1 p.2 < y.1 := by
  have h := abs_le.mp hy.1
  unfold g0_center at h
  unfold j_arg
  constructor <;> linarith [fig.hstrip_u p hp, fig.hH_bounds]

theorem g_mem_anchor {p : ℝ × ℝ} (hp : p ∈ boxB) : p.1 ∈ J_anchor fig.H := by
  obtain ⟨hl, hr⟩ := switch_order fig hp hp
  exact ⟨(hl.trans hr).le, by linarith [(abs_le.mp hp.1).2]⟩

theorem j_mem_anchor {p : ℝ × ℝ} (hp : p ∈ boxB) :
    j_arg fig.wfun p.1 p.2 ∈ J_anchor fig.H := by
  obtain ⟨hl, hr⟩ := switch_order fig hp hp
  exact ⟨hl.le, hr.le.trans (g_mem_anchor fig hp).2⟩

theorem hasDerivAt_wfun {q : ℝ} (hq : q ∈ Ioo 0 (π / 2)) :
    HasDerivAt fig.wfun ((1 - cos q) / (1 + cos (fig.wfun q))) q := by
  have spec (r : ℝ) (hr : r ∈ Ioo 0 (π / 2)) :=
    fig.hwfun_spec r hr.1 (hr.2.trans (half_lt_self pi_pos))
  have hw (r : ℝ) (hr : r ∈ Ioo 0 (π / 2)) :
      fig.wfun r ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [(spec r hr).1, pi_pos], ((spec r hr).2.1.trans hr.2).le⟩
  have hd := (hasDerivAt_id' q).fun_sub (Real.hasDerivAt_sin q)
  have hc : ContinuousAt fig.wfun q := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Ioo_mem_nhds hq.1 hq.2,
      Metric.tendsto_nhds.mp hd.continuousAt.tendsto ε hε] with r hr h
    rw [Real.dist_eq, abs_lt] at h ⊢
    have hq' := (spec q hq).2.2
    have hr' := (spec r hr).2.2
    rcases le_total (fig.wfun r) (fig.wfun q) with hl | hl
    · have := monotoneOn_sin (hw r hr) (hw q hq) hl
      constructor <;> linarith
    · have := monotoneOn_sin (hw q hq) (hw r hr) hl
      constructor <;> linarith
  refine HasDerivAt.of_comp_left hc
    ((hasDerivAt_id' _).fun_add (Real.hasDerivAt_sin _)) hd ?_ ?_
  · exact (add_pos_of_pos_of_nonneg zero_lt_one (cos_nonneg_of_mem_Icc (hw q hq))).ne'
  · filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr using (spec r hr).2.2

theorem differentiableOn_D {C : ℝ} (hC : C ∈ boxI) :
    DifferentiableOn ℝ (D fig C) boxB := by
  have hreg := (fig.htFam_anchor C hC).1
  have ht : DifferentiableOn ℝ (fig.tFam C) (J_anchor fig.H) :=
    fun x hx => (hreg x hx).2.2.2.differentiableWithinAt
  have hs (x) (hx : x ∈ J_anchor fig.H) : fig.tFam C x ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hreg x hx).1, (hreg x hx).2.1⟩
  have he : DifferentiableOn ℝ (fun x => ell (fig.tFam C x)) (J_anchor fig.H) :=
    ((differentiableOn_const 1).sub (ht.pow 2)).sqrt fun x hx => (one_sub_sq_pos (hs x hx)).ne'
  have hn (x) (hx : x ∈ J_anchor fig.H) := (ell_pos (hs x hx)).ne'
  have ha : DifferentiableOn ℝ (A_coef C) (J_anchor fig.H) :=
    differentiableOn_id.cos.const_mul C
  have hb : DifferentiableOn ℝ (B_coef C) (J_anchor fig.H) :=
    differentiableOn_id.sin.const_mul C
  have hv : DifferentiableOn ℝ (V_of C (fig.tFam C) (fun _ => 0)) (J_anchor fig.H) := by
    have hu := ((differentiableOn_const 1).sub ((ht.pow 2).const_mul 2)).add (ha.mul (ht.pow 3))
    exact ((hu.div (he.pow 3) (fun x hx => pow_ne_zero 3 (hn x hx))).add
      (hb.div he hn)).add (differentiableOn_const 0)
  have hw : DifferentiableOn ℝ (fun p : ℝ × ℝ => fig.wfun p.2) boxB := fun p hp =>
    ((hasDerivAt_wfun fig (q_mem_quadrant hp)).differentiableAt.comp p
      differentiableAt_snd).differentiableWithinAt
  have h₂ : DifferentiableOn ℝ (fun p : ℝ × ℝ => p.2) boxB := differentiableOn_snd
  have hj : DifferentiableOn ℝ (fun p : ℝ × ℝ => j_arg fig.wfun p.1 p.2) boxB :=
    (differentiableOn_fst.neg.sub h₂).add hw
  have hr : DifferentiableOn ℝ (fun p : ℝ × ℝ => rho_ratio fig.wfun p.2) boxB := by
    simp only [rho_ratio, div_eq_mul_inv]
    refine hw.sin.fun_mul (h₂.sin.inv fun p hp => ?_)
    have hq := q_mem_quadrant hp
    exact (sin_pos_of_pos_of_lt_pi hq.1 (hq.2.trans (half_lt_self pi_pos))).ne'
  have hz := ((hv.sub (differentiableOn_const 1)).sub hb).comp
    differentiableOn_fst (fun _ hp => g_mem_anchor fig hp)
  have hwj := ((hv.add (differentiableOn_const 1)).add hb).comp hj (fun _ hp => j_mem_anchor fig hp)
  exact hz.sub (hr.mul hwj)

end

end DelaunayChains.LimitFigure
