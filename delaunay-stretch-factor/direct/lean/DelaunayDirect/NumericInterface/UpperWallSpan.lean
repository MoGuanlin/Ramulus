module

public import DelaunayDirect.NumericInterface.UpperSectorMatch
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set
open scoped Topology

namespace WallSpan

def e (L : ℝ) : ℝ := arcsin (L / 2 / cos (L / 2)) - L / 2

def b (L : ℝ) : ℝ := L + e L

def ratio (L : ℝ) : ℝ := sin (e L) / sin (b L)

variable {L : ℝ}

theorem b_sub_e (L : ℝ) : b L - e L = L := add_sub_cancel_right _ _

theorem angle_recovery {B E : ℝ} (he : 0 < E) (heb : E < B) (hb : B ≤ π / 2)
    (hd : B - E = L) (hs : sin B + sin E = L) : e L = E ∧ b L = B := by
  have hc : 0 < cos (L / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hm : (B + E) / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_pos], by linarith⟩
  have ha : arcsin (L / 2 / cos (L / 2)) = (B + E) / 2 := by
    rw [arcsin_eq_iff_eq_sin hm, div_eq_iff hc.ne']
    rw [sin_add_sin, hd] at hs
    linarith only [hs]
  have h : e L = E := by rw [e, ha]; linarith only [hd]
  exact ⟨h, by rw [b, h]; linarith only [hd]⟩

theorem ratio_eq_of_coord {B E : ℝ} (he : 0 < E) (heb : E < B) (hb : B ≤ π / 2)
    (hc : B - sin B = E + sin E) : ratio (B - E) = sin E / sin B := by
  obtain ⟨he', hb'⟩ := angle_recovery he heb hb rfl (by linarith only [hc])
  rw [ratio, he', hb']

theorem grid_subset : Icc (0.682 : ℝ) 1.024 ⊆ Ioc 0 1.1 :=
  (Icc_subset_Ioc_left (by norm_num : (0 : ℝ) < 0.682)).trans
    (Ioc_subset_Ioc le_rfl (by norm_num))

private theorem cos_half_gt (h : L ∈ Ioc 0 1.1) : 0.8 < cos (L / 2) := by
  have hs : (L / 2) ^ 2 ≤ (0.55 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (half_pos h.1).le (by linarith only [h.2]) 2
  linarith only [hs, one_sub_sq_div_two_le_cos (x := L / 2)]

theorem half_lt_cos (h : L ∈ Ioc 0 1.1) : L / 2 < cos (L / 2) := by
  linarith only [h.2, cos_half_gt h]

theorem argument_mem (h : L ∈ Ioc 0 1.1) : L / 2 / cos (L / 2) ∈ Ioo (0 : ℝ) 1 := by
  have hc := (half_pos h.1).trans (half_lt_cos h)
  exact ⟨div_pos (half_pos h.1) hc, (div_lt_one hc).mpr (half_lt_cos h)⟩

theorem e_pos (h : L ∈ Ioc 0 1.1) : 0 < e L := by
  have hu := half_pos h.1
  have hm : L / 2 ∈ Ico (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_pos], by linarith [two_le_pi, h.2]⟩
  rw [e, sub_pos, lt_arcsin_iff_sin_lt' hm]
  exact (sin_lt hu).trans_le ((le_div_iff₀ (hu.trans (half_lt_cos h))).mpr
    (mul_le_of_le_one_right hu.le (cos_le_one _)))

theorem e_lt_b (h : L ∈ Ioc 0 1.1) : e L < b L := lt_add_of_pos_left _ h.1

theorem b_lt_pi_div_two (h : L ∈ Ioc 0 1.1) : b L < π / 2 := by
  have hm : π / 2 - L / 2 ∈ Ioc (-(π / 2)) (π / 2) :=
    ⟨by linarith [two_le_pi, h.2], by linarith [h.1]⟩
  have ha : arcsin (L / 2 / cos (L / 2)) < π / 2 - L / 2 := by
    rw [arcsin_lt_iff_lt_sin' hm, sin_pi_div_two_sub,
      div_lt_iff₀ ((half_pos h.1).trans (half_lt_cos h)), ← sq]
    have hs := pow_lt_pow_left₀ (cos_half_gt h) (by norm_num) (by decide : 2 ≠ 0)
    linarith only [hs, h.2]
  unfold b e
  linarith only [ha]

theorem sin_e_pos (h : L ∈ Ioc 0 1.1) : 0 < sin (e L) :=
  sin_pos_of_pos_of_lt_pi (e_pos h) ((e_lt_b h).trans ((b_lt_pi_div_two h).trans
    (half_lt_self pi_pos)))

theorem sin_b_pos (h : L ∈ Ioc 0 1.1) : 0 < sin (b L) :=
  sin_pos_of_pos_of_lt_pi ((e_pos h).trans (e_lt_b h)) ((b_lt_pi_div_two h).trans
    (half_lt_self pi_pos))

theorem cos_e_pos (h : L ∈ Ioc 0 1.1) : 0 < cos (e L) :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans (e_pos h),
    (e_lt_b h).trans (b_lt_pi_div_two h)⟩

theorem cos_b_pos (h : L ∈ Ioc 0 1.1) : 0 < cos (b L) :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ((e_pos h).trans (e_lt_b h)),
    b_lt_pi_div_two h⟩

theorem ratio_pos (h : L ∈ Ioc 0 1.1) : 0 < ratio L := div_pos (sin_e_pos h) (sin_b_pos h)

private theorem sin_sum_of_lt (hu : 0 < L / 2) (hc : L / 2 < cos (L / 2)) :
    sin (b L) + sin (e L) = L := by
  have hd := hu.trans hc
  have hm : (b L + e L) / 2 = arcsin (L / 2 / cos (L / 2)) := by unfold b e; ring
  rw [sin_add_sin, b_sub_e, hm, sin_arcsin (neg_one_lt_zero.trans (div_pos hu hd)).le
    ((div_lt_one hd).mpr hc).le]
  field_simp

theorem sin_sum (h : L ∈ Ioc 0 1.1) : sin (b L) + sin (e L) = L :=
  sin_sum_of_lt (half_pos h.1) (half_lt_cos h)

theorem ratio_eq_sector (h : L ∈ Ioc 0 0.684) : ratio L = SectorSpan.R L := by
  have hg : L ∈ Ioc (0 : ℝ) 1.1 := ⟨h.1, by linarith only [h.2]⟩
  have hm : 0 < cos ((b L + e L) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [e_pos hg, e_lt_b hg, pi_pos],
      by linarith [e_lt_b hg, b_lt_pi_div_two hg]⟩
  exact (SectorSpan.angle_identities h (b_sub_e L) (sin_sum hg) hm.le).2.2.symm

private theorem differentiableAt_e (h : L ∈ Ioc 0 1.1) : DifferentiableAt ℝ e L := by
  have hu := (hasDerivAt_id' L).div_const 2
  have hd := hu.fun_div hu.cos ((half_pos h.1).trans (half_lt_cos h)).ne'
  have ha := argument_mem h
  have hi := hasDerivAt_arcsin (neg_one_lt_zero.trans ha.1).ne' ha.2.ne
  exact ((hi.comp L hd).fun_sub hu).differentiableAt

private theorem hasDerivAt_sin_sum (h : L ∈ Ioc 0 1.1) :
    HasDerivAt (fun x => sin (b x) + sin (e x)) 1 L := by
  have hu := (hasDerivAt_id' L).div_const 2
  refine (hasDerivAt_id' L).congr_of_eventuallyEq ?_
  filter_upwards [hu.continuousAt.eventually_mem (Ioi_mem_nhds (half_pos h.1)),
    hu.continuousAt.eventually_lt hu.cos.continuousAt (half_lt_cos h)] with x hx hc
  exact sin_sum_of_lt hx hc

theorem cos_sum_pos (h : L ∈ Ioc 0 1.1) : 0 < cos (b L) + cos (e L) :=
  add_pos (cos_b_pos h) (cos_e_pos h)

theorem hasDerivAt_e (h : L ∈ Ioc 0 1.1) :
    HasDerivAt e ((1 - cos (b L)) / (cos (b L) + cos (e L))) L := by
  have he := (differentiableAt_e h).hasDerivAt
  have hb : HasDerivAt b (1 + deriv e L) L := (hasDerivAt_id' L).fun_add he
  have hs := (hb.sin.fun_add he.sin).unique (hasDerivAt_sin_sum h)
  refine he.congr_deriv ?_
  rw [eq_div_iff (cos_sum_pos h).ne']
  linarith only [hs]

theorem hasDerivAt_b (h : L ∈ Ioc 0 1.1) :
    HasDerivAt b ((1 + cos (e L)) / (cos (b L) + cos (e L))) L := by
  refine ((hasDerivAt_id' L).fun_add (hasDerivAt_e h)).congr_deriv ?_
  field_simp [(cos_sum_pos h).ne']
  ring

def logSlope (L : ℝ) : ℝ :=
  ((1 - cos (b L)) * cos (e L) / sin (e L) - (1 + cos (e L)) * cos (b L) / sin (b L)) /
    (cos (b L) + cos (e L))

theorem hasDerivAt_ratio (h : L ∈ Ioc 0 1.1) :
    HasDerivAt ratio (ratio L * logSlope L) L := by
  refine ((hasDerivAt_e h).sin.fun_div (hasDerivAt_b h).sin (sin_b_pos h).ne').congr_deriv ?_
  rw [ratio, logSlope]
  field_simp [(sin_b_pos h).ne', (sin_e_pos h).ne', (cos_sum_pos h).ne']

end WallSpan

namespace ODERootData

variable (R : ODERootData)

theorem wallSpan_bounds :
    0.682 < R.L_star ∧ R.L_star < R.D - R.p ∧ R.D - R.p < 1.024 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [L_star]
    linarith only [abs_le.mp R.box.2.2.2.1, abs_le.mp R.box.2.2.2.2]
  · linarith only [R.neg_p_sub_L_star, R.phase_order.1]
  · linarith only [abs_le.mp R.box.2.2.1, R.D_bracket.2]

theorem wallSpan_subset : Icc R.L_star (R.D - R.p) ⊆ Icc 0.682 1.024 :=
  Icc_subset_Icc R.wallSpan_bounds.1.le R.wallSpan_bounds.2.2.le

theorem wallAngles_star : WallSpan.e R.L_star = R.E_0 ∧ WallSpan.b R.L_star = R.A_0 := by
  apply WallSpan.angle_recovery R.E_0_mem.1 R.E_0_lt_A_0 R.A_0_mem.2.le R.L_star_eq.symm
  rw [R.sin_A_0, R.sin_E_0, L_star]

end ODERootData

structure UpperWallSpanCert : Prop where
  logSlope_gt : ∀ L ∈ Icc 0.682 1.024, 2 < WallSpan.logSlope L

namespace UpperWallSpanCert

open WallSpan

variable (W : UpperWallSpanCert) {L : ℝ}
include W

theorem strictMonoOn_ratio_mul_exp :
    StrictMonoOn (fun L => ratio L * exp (-2 * L)) (Icc 0.682 1.024) := by
  have hd (x : ℝ) (hx : x ∈ Icc 0.682 1.024) :
      HasDerivAt (fun L => ratio L * exp (-2 * L))
        (ratio x * (logSlope x - 2) * exp (-2 * x)) x := by
    refine ((hasDerivAt_ratio (grid_subset hx)).fun_mul
      ((hasDerivAt_id' x).const_mul (-2)).exp).congr_deriv ?_
    ring
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hg := interior_subset hx
  rw [(hd x hg).deriv]
  exact mul_pos (mul_pos (ratio_pos (grid_subset hg)) (sub_pos.mpr (W.logSlope_gt x hg)))
    (exp_pos _)

end UpperWallSpanCert

end DelaunayDirect
