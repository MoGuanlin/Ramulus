import DelaunayChains.LimitFigure.RunTemplates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped Nat

noncomputable section

private theorem cos_bounds {a b θ l r : ℝ} (hθ : θ ∈ Icc a b) (ha : 0 < a) (hb : b ≤ 1)
    (hl : l < ∑ i ∈ Finset.range 4, (-1) ^ i * b ^ (2 * i) / (2 * i)!)
    (hr : ∑ i ∈ Finset.range 5, (-1) ^ i * a ^ (2 * i) / (2 * i)! < r) :
    cos θ ∈ Ioo l r := by
  have hb' := ha.trans_le (hθ.1.trans hθ.2)
  have hm := antitoneOn_cos.mono (Icc_subset_Icc ha.le (hb.trans (one_le_two.trans two_le_pi)))
  exact Icc_subset_Ioo (hl.trans (sum_lt_cos hb'.ne' (by decide) (by decide)))
    ((cos_lt_sum ha.ne' (by decide) (by decide)).trans hr) (hm.mapsTo_Icc hθ)

private theorem sin_bounds {a b θ l r : ℝ} (hθ : θ ∈ Icc a b) (ha : 0 < a) (hb : b ≤ 1)
    (hl : l < ∑ i ∈ Finset.range 4, (-1) ^ i * a ^ (2 * i + 1) / (2 * i + 1)!)
    (hr : ∑ i ∈ Finset.range 5, (-1) ^ i * b ^ (2 * i + 1) / (2 * i + 1)! < r) :
    sin θ ∈ Ioo l r := by
  have hb' := ha.trans_le (hθ.1.trans hθ.2)
  have hm := monotoneOn_sin.mono (Icc_subset_Icc ((neg_nonpos.mpr pi_div_two_pos.le).trans ha.le)
    (hb.trans one_le_pi_div_two))
  exact Icc_subset_Ioo (hl.trans (sum_lt_sin_of_pos ha (by decide) (by decide)))
    ((sin_lt_sum_of_pos hb' (by decide)).trans hr) (hm.mapsTo_Icc hθ)

theorem sin_H_bounds (fig : LimitFigureBounds) :
    sin fig.H ∈ Ioo (6736 / 10000) (6737 / 10000) := by
  have hH : fig.H ∈ Icc (73908 / 100000) (73909 / 100000) :=
    ⟨fig.hH_bounds.1.le, fig.hH_bounds.2.le⟩
  apply sin_bounds hH <;> norm_num [Finset.sum_range_succ]

theorem P_bounds (fig : LimitFigureBounds) :
    (P fig.H).re ∈ Ioo (995 / 1000) (996 / 1000) ∧
    (P fig.H).im ∈ Ioo (92 / 1000) (93 / 1000) := by
  have hH := fig.hH_bounds
  have hs := sin_H_bounds fig
  have hi := congrArg Complex.im (P_sub_Qf fig)
  simp [Qf, fig.hH_root.2.2] at hi
  rw [P_re]
  constructor
  · have hl := mul_lt_mul_of_pos' (mul_lt_mul_of_pos_left fig.hH_bounds.1 two_pos) hs.1
      (by norm_num) (mul_pos two_pos fig.hH_root.1)
    have hr := mul_lt_mul_of_pos (mul_lt_mul_of_pos_left fig.hH_bounds.2 two_pos) hs.2
      (mul_pos two_pos fig.hH_root.1) (by norm_num)
    exact ⟨lt_trans (by norm_num) hl, hr.trans (by norm_num)⟩
  · constructor <;> nlinarith only [hi, hH.1, hH.2]

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem incoming_angle_bounds :
    p.g + p.q ∈ Icc (42834 / 100000) (42835 / 100000) ∧
    p.q - p.g ∈ Icc (99615 / 100000) (99617 / 100000) := by
  have hg := abs_le.mp p.hB.1
  have hq := abs_le.mp p.hB.2
  unfold g0_center at hg
  unfold q0_center at hq
  constructor <;> constructor <;> linarith only [hg, hq]

theorem outgoing_angle_bounds :
    p.u - p.w ∈ Icc (3695 / 10000) (3697 / 10000) := by
  have hu : 3989 / 10000 < p.u ∧ p.u < 399 / 1000 := fig.hstrip_u _ p.hB
  have hw : 293 / 10000 < p.w ∧ p.w < 294 / 10000 := fig.hstrip_w _ p.hB
  constructor <;> linarith only [hu, hw]

theorem switch_arc_angles :
    p.g - p.q ∈ Ioo (-1 : ℝ) 0 ∧ p.u - p.w ∈ Ioo (0 : ℝ) (37 / 100) ∧
    2 * (p.q - p.w) ∈ Ioo (0 : ℝ) 2 := by
  have hs := p.incoming_angle_bounds.2
  have he := p.outgoing_angle_bounds
  rw [← p.switch_span]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [hs.1, hs.2, he.1, he.2]

theorem E_re_bounds : p.E.re ∈ Ioo (909 / 1000) (9097 / 10000) := by
  rw [E, unitDir_re]
  apply cos_bounds p.incoming_angle_bounds.1 <;> norm_num [Finset.sum_range_succ]

theorem E_bounds :
    p.E.re ∈ Ioo (909 / 1000) (910 / 1000) ∧
    p.E.im ∈ Ioo (4153 / 10000) (4154 / 10000) := by
  refine ⟨⟨p.E_re_bounds.1, p.E_re_bounds.2.trans (by norm_num)⟩, ?_⟩
  rw [E, unitDir_im]
  apply sin_bounds p.incoming_angle_bounds.1 <;> norm_num [Finset.sum_range_succ]

theorem Bf_bounds :
    p.Bf.re ∈ Ioo (543 / 1000) (544 / 1000) ∧
    p.Bf.im ∈ Ioo (-840 / 1000) (-839 / 1000) := by
  have h := p.incoming_angle_bounds.2
  rw [Bf, unitDir_re, unitDir_im, ← neg_sub p.q p.g, cos_neg, sin_neg]
  constructor
  · apply cos_bounds h <;> norm_num [Finset.sum_range_succ]
  · have hs : sin (p.q - p.g) ∈ Ioo (839 / 1000) (840 / 1000) := by
      apply sin_bounds h <;> norm_num [Finset.sum_range_succ]
    rw [neg_div, neg_div]
    exact ⟨neg_lt_neg hs.2, neg_lt_neg hs.1⟩

theorem Bf_im_hi : p.Bf.im < -839 / 1000 := p.Bf_bounds.2.2

theorem Df_bounds :
    p.Df.re ∈ Ioo (932 / 1000) (933 / 1000) ∧
    p.Df.im ∈ Ioo (361 / 1000) (362 / 1000) := by
  rw [Df, unitDir_re, unitDir_im]
  constructor
  · apply cos_bounds p.outgoing_angle_bounds <;> norm_num [Finset.sum_range_succ]
  · apply sin_bounds p.outgoing_angle_bounds <;> norm_num [Finset.sum_range_succ]

theorem sin_g_bounds_tight : sin p.g ∈ Ioo (-2802 / 10000) (-28 / 100) := by
  have h : -p.g ∈ Icc (28390 / 100000) (28392 / 100000) := by
    have hg := abs_le.mp p.hB.1
    unfold g0_center at hg
    constructor <;> linarith only [hg]
  have hs : sin (-p.g) ∈ Ioo (28 / 100) (2802 / 10000) := by
    apply sin_bounds h <;> norm_num [Finset.sum_range_succ]
  rw [sin_neg] at hs
  constructor <;> linarith only [hs.1, hs.2]

theorem sin_g_bounds : sin p.g ∈ Ioo (-281 / 1000) (-28 / 100) :=
  Ioo_subset_Ioo (by norm_num) le_rfl p.sin_g_bounds_tight

theorem abs_sin_g_lt_tight : |sin p.g| < 2802 / 10000 := by
  obtain ⟨hl, hr⟩ := p.sin_g_bounds_tight
  exact abs_lt.mpr ⟨by linarith only [hl], by linarith only [hr]⟩

theorem abs_sin_g_lt : |sin p.g| < 281 / 1000 :=
  p.abs_sin_g_lt_tight.trans (by norm_num)

theorem cos_g_gt_tight : 9599 / 10000 < cos p.g := by
  have h := (anchor_angle_signs fig (g_mem_anchor fig p.hB)).1
  apply (sq_lt_sq₀ (by norm_num) h.le).mp
  linarith only [sin_sq_add_cos_sq p.g,
    sq_lt_sq.mpr (p.abs_sin_g_lt_tight.trans_le (le_abs_self _))]

theorem cos_g_gt : 959 / 1000 < cos p.g :=
  lt_trans (by norm_num) p.cos_g_gt_tight

theorem q_bounds : p.q ∈ Ioo (712252 / 1000000) (7122545 / 10000000) := by
  have hq := abs_le.mp p.hB.2
  unfold q0_center at hq
  constructor <;> linarith only [hq]

theorem sin_q_bounds_tight : sin p.q ∈ Ioo (653539 / 1000000) (653542 / 1000000) := by
  apply sin_bounds (Ioo_subset_Icc_self p.q_bounds) <;> norm_num [Finset.sum_range_succ]

theorem sin_q_bounds : sin p.q ∈ Ioo (6535 / 10000) (654 / 1000) :=
  Ioo_subset_Ioo (by norm_num) (by norm_num) p.sin_q_bounds_tight

theorem w_sub_sin_bounds : p.w - sin p.w ∈ Ioo (419 / 10 ^ 8) (424 / 10 ^ 8) := by
  have hw : 293 / 10000 < p.w ∧ p.w < 294 / 10000 := fig.hstrip_w _ p.hB
  have hp := p.switchAngle.1.le
  constructor
  · linarith only [sin_le_sub_cube_add_pow_five hp, pow_le_pow_left₀ (by norm_num) hw.1.le 3,
      pow_le_pow_left₀ hp hw.2.le 5]
  · linarith only [sin_ge_sub_cube hp, pow_le_pow_left₀ hp hw.2.le 3]

theorem sin_w_bounds_tight : sin p.w ∈ Ioo (293528 / 10000000) (293557 / 10000000) := by
  have he := p.switchAngle.2.2
  exact ⟨by linarith only [he, p.q_bounds.1, p.sin_q_bounds_tight.2, p.w_sub_sin_bounds.2],
    by linarith only [he, p.q_bounds.2, p.sin_q_bounds_tight.1, p.w_sub_sin_bounds.1]⟩

theorem outgoing_angle_bounds_tight :
    p.u - p.w ∈ Ioo (369625 / 1000000) (369632 / 1000000) := by
  have hg := abs_le.mp p.hB.1
  unfold g0_center at hg
  have he : p.u - p.w = p.g + sin p.q - (p.w - sin p.w) := by
    unfold u
    linarith only [p.switchAngle.2.2]
  rw [he]
  exact ⟨by linarith only [hg.1, p.sin_q_bounds_tight.1, p.w_sub_sin_bounds.2],
    by linarith only [hg.2, p.sin_q_bounds_tight.2, p.w_sub_sin_bounds.1]⟩

theorem Df_bounds_tight :
    p.Df.re ∈ Ioo (93246 / 100000) (932464 / 1000000) ∧
    p.Df.im ∈ Ioo (361265 / 1000000) (361273 / 1000000) := by
  have h := Ioo_subset_Icc_self p.outgoing_angle_bounds_tight
  rw [Df, unitDir_re, unitDir_im]
  constructor
  · apply cos_bounds h <;> norm_num [Finset.sum_range_succ]
  · apply sin_bounds h <;> norm_num [Finset.sum_range_succ]

theorem sin_w_bounds : sin p.w ∈ Ioo (2929 / 100000) (294 / 10000) :=
  Ioo_subset_Ioo (by norm_num) (by norm_num) p.sin_w_bounds_tight

theorem cos_w_bounds : cos p.w ∈ Ioo (9995 / 10000) (9996 / 10000) := by
  have hw := fig.hstrip_w _ p.hB
  have h : p.w ∈ Icc (293 / 10000) (294 / 10000) := ⟨hw.1.le, hw.2.le⟩
  apply cos_bounds h <;> norm_num [Finset.sum_range_succ]

theorem cos_w_gt : 999567 / 1000000 < cos p.w := by
  have hw : p.w < 294 / 10000 := (fig.hstrip_w _ p.hB).2
  refine lt_of_lt_of_le ?_ one_sub_sq_div_two_le_cos
  linarith only [pow_le_pow_left₀ p.switchAngle.1.le hw.le 2]

theorem cos_u_bounds : cos p.u ∈ Ioo (921449 / 1000000) (92149 / 100000) := by
  have hu := fig.hstrip_u _ p.hB
  have h : p.u ∈ Icc (3989 / 10000) (399 / 1000) := ⟨hu.1.le, hu.2.le⟩
  apply cos_bounds h <;> norm_num [Finset.sum_range_succ]

theorem sin_u_bounds : sin p.u ∈ Ioo (3884 / 10000) (3885 / 10000) := by
  have hu := fig.hstrip_u _ p.hB
  have h : p.u ∈ Icc (3989 / 10000) (399 / 1000) := ⟨hu.1.le, hu.2.le⟩
  apply sin_bounds h <;> norm_num [Finset.sum_range_succ]

theorem cos_q_lt : cos p.q < 757 / 1000 := by
  have hs := pow_lt_pow_left₀ p.sin_q_bounds.1 (by norm_num) (by decide : 2 ≠ 0)
  by_contra! h
  linarith only [sin_sq_add_cos_sq p.q, hs, pow_le_pow_left₀ (by norm_num) h 2]

theorem switch_chord_lt : 2 * sin p.q < 14 / 10 := by
  linarith only [p.sin_q_bounds.2]

end RunTemplates

end

end DelaunayChains.LimitFigure
