module

public import DelaunayStretch.NumericInterface.RailPrefixBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration

namespace ODERootData

variable (R : ODERootData) {a z : ℝ}

theorem switch_projection_015 :
    0.867 < cos (R.switchArc.finish - 0.15) ∧ 0.867 < R.switchArc.average 0.15 := by
  obtain ⟨⟨xl, xu⟩, yl, yu⟩ := R.switch_angles
  constructor
  · rw [← cos_neg]
    refine lt_of_lt_of_le ?_ (cos_le_cos_of_nonneg_of_le_pi (y := 0.520)
      (by linarith only [yu]) (by linarith only [pi_gt_three]) (by linarith only [yl]))
    refine lt_trans ?_ (sum_lt_cos (n := 4) (by norm_num) (by decide) (by decide))
    norm_num [Finset.sum_range_succ]
  · refine RailArc.lt_average_of_bounds 0.846 0.519 1.367 (by norm_num) (by norm_num)
      ⟨?_, ?_⟩ ⟨?_, ?_⟩ (by unfold RailArc.span; linarith only [xu, yl]) (by norm_num)
      (by norm_num [sinLower7])
    all_goals linarith only [xl, xu, yl, yu, pi_gt_three]

theorem switch_suffix_average_015 (hz : z ∈ Ioc R.switchArc.finish R.switchArc.start) :
    0.867 < (R.switchArc.suffix z).average 0.15 := by
  obtain ⟨hx, hy⟩ := R.switch_angles
  obtain ⟨hf, hm⟩ := R.switch_projection_015
  exact (lt_min hf hm).trans_le (RailArc.average_suffix (by linarith only [hy.1, pi_gt_three])
    (by linarith only [hx.2, pi_gt_three]) hz)

theorem switch_suffix_excess_015 (hz : z ∈ Ioc R.switchArc.finish R.switchArc.start) :
    0 < (R.switchArc.suffix z).excess 0.15 :=
  (RailArc.excess_pos_iff hz.1).mpr (railK_mem.2.trans (R.switch_suffix_average_015 hz))

theorem switch_thresholds_015 :
    0.15 - π / 6 < R.switchArc.finish ∧
    0.15 + π / 6 ∈ Ioo R.switchArc.finish R.switchArc.start := by
  obtain ⟨hx, hy⟩ := R.switch_angles
  exact ⟨by linarith only [hy.1, pi_gt_d2], by linarith only [hy.2, pi_pos],
    by linarith only [hx.1, pi_lt_d2]⟩

theorem terminal_long_thresholds_015 (ha : a ∈ terminalControls) :
    0.15 - π / 6 < (R.terminalLongArc a).finish ∧
    0.15 + π / 6 ∈ Ioo (R.terminalLongArc a).finish (R.terminalLongArc a).start := by
  obtain ⟨hx, hy⟩ := R.terminal_long_angles ha
  exact ⟨by linarith only [hy.1, pi_gt_three], by linarith only [hy.2, pi_pos],
    by linarith only [hx.1, pi_lt_d2]⟩

theorem switch_loss_015 : R.switchArc.initialLoss 0.15 ∈ Ioo (0 : ℝ) 0.031 := by
  have hx := R.switch_thresholds_015.2.2
  have hu := R.switch_angles.1.2
  refine ⟨RailArc.initialLoss_pos hx (by linarith only [hu, pi_gt_three]), ?_⟩
  exact (RailArc.initialLoss_lt_of_le (d := 0.847) hx.le (by linarith only [hu])
    (by linarith only [pi_gt_three])).trans_le (by norm_num [sinLower7])

theorem terminal_long_loss_015 (ha : a ∈ terminalControls) :
    (R.terminalLongArc a).initialLoss 0.15 / a ∈ Ioo (0 : ℝ) 0.123 := by
  have hx := (R.terminal_long_thresholds_015 ha).2.2
  have hu := (R.terminal_long_angles ha).1.2
  have hp : 0 < a := by linarith only [ha.1]
  refine ⟨div_pos (RailArc.initialLoss_pos hx (by linarith only [hu, pi_gt_three])) hp,
    (div_lt_iff₀ hp).mpr ?_⟩
  apply (RailArc.initialLoss_lt_of_le (d := 1.043) hx.le (by linarith only [hu])
    (by linarith only [pi_gt_three])).trans_le
  exact le_trans (by norm_num [sinLower7]) (mul_le_mul_of_nonneg_left ha.1 (by norm_num))

theorem switch_prefix_loss_015 (hz : z ∈ Icc R.switchArc.finish R.switchArc.start) :
    -(R.switchArc.prefix z).excess 0.15 < 0.031 := by
  have hl := R.switch_thresholds_015.1.le.trans hz.1
  have hu : z ≤ 0.15 + π := by linarith only [hz.2, R.switch_angles.1.2, pi_gt_three]
  exact (RailArc.prefix_loss_le_initialLoss hl hu).trans_lt R.switch_loss_015.2

theorem terminal_long_prefix_loss_015 {h : ℝ} (hh : 0 < h) (ha : a ∈ terminalControls)
    (hz : z ∈ Icc (R.terminalLongArc a).finish (R.terminalLongArc a).start) :
    -(h / a * ((R.terminalLongArc a).prefix z).excess 0.15) < 0.123 * h := by
  have hl := (R.terminal_long_thresholds_015 ha).1.le.trans hz.1
  have hu : z ≤ 0.15 + π := by
    linarith only [hz.2, (R.terminal_long_angles ha).1.2, pi_gt_three]
  have he := RailArc.prefix_loss_le_initialLoss (arc := R.terminalLongArc a) hl hu
  rw [← mul_neg, div_mul_eq_mul_div, mul_div_assoc, mul_comm 0.123]
  exact mul_lt_mul_of_pos_left ((div_le_div_of_nonneg_right he
    (by linarith only [ha.1])).trans_lt (R.terminal_long_loss_015 ha).2) hh

theorem terminal_short_prefix_excess_015 (ha : a ∈ terminalControls)
    (hz : z ∈ Icc (R.terminalShortArc a).finish (R.terminalShortArc a).start) :
    0 ≤ ((R.terminalShortArc a).prefix z).excess 0.15 := by
  obtain ⟨hx, hy⟩ := R.terminal_short_angles ha
  have hl : 0.15 - 0.25 ≤ z := by linarith only [hy.1, hz.1]
  have hu : (R.terminalShortArc a).start ≤ 0.15 + 0.25 := by linarith only [hx.2]
  apply RailArc.excess_nonneg_of_near hz.2
  · change 0.15 - π / 6 ≤ z
    linarith only [hl, pi_gt_three]
  · change (R.terminalShortArc a).start ≤ 0.15 + π / 6
    linarith only [hu, pi_gt_three]

end ODERootData

namespace Calibration

theorem long_loss_angle_015 : π / 6 < 0.87 - 0.15 := by
  linarith only [pi_lt_d2]

theorem long_projection_015 {A : ℝ} (ha : A ∈ Icc (0.87 : ℝ) 1.10) :
    cos (A - 0.15) < railK := by
  rw [← cos_pi_div_six_eq_railK]
  exact cos_lt_cos_of_nonneg_of_le_pi (by linarith only [pi_pos])
    (by linarith only [ha.2, pi_gt_three]) (by linarith only [ha.1, long_loss_angle_015])

theorem long_switch_loss_rate_015 :
    0.395 * railK - 0.263 + 0.031 * 1.263 ∈ Ioo (0 : ℝ) 0.120 := by
  constructor <;> linarith only [railK_mem.1, railK_mem.2]

namespace RailPortion

variable (P : RailPortion)

abbrev Cut := ∀ i, Icc (P.arc i).finish (P.arc i).start

def prefixes (c : P.Cut) : RailPortion where
  count := P.count
  arc i := (P.arc i).prefix (c i)
  radius := P.radius
  radius_nonneg := P.radius_nonneg
  ordered i := (c i).property.2

theorem AnglesIn.prefixes {P : RailPortion} {s : Set ℝ} (ha : P.AnglesIn s) (c : P.Cut) :
    (P.prefixes c).AnglesIn s :=
  fun i _ hA => ha i ⟨(c i).property.1.trans hA.1, hA.2⟩

def fullCut : P.Cut := fun i => ⟨_, left_mem_Icc.mpr (P.ordered i)⟩

theorem prefixes_fullCut : P.prefixes P.fullCut = P := rfl

def cutAt (j : Fin P.count) (z : Icc (P.arc j).finish (P.arc j).start) : P.Cut :=
  fun i => if e : i = j then ⟨z, e.symm ▸ z.property⟩ else
    if i < j then P.fullCut i else ⟨_, right_mem_Icc.mpr (P.ordered i)⟩

theorem excess_cutAt (j : Fin P.count) (z : Icc (P.arc j).finish (P.arc j).start) (B : ℝ) :
    (P.prefixes (P.cutAt j z)).excess B =
      (∑ i : Fin P.count with i < j, P.radius i * (P.arc i).excess B) +
        P.radius j * ((P.arc j).prefix z).excess B := by
  have he := Fintype.sum_ite_eq' j (fun i => P.radius i * ((P.arc i).prefix z).excess B)
  change (∑ i : Fin P.count, P.radius i * ((P.arc i).prefix (P.cutAt j z i)).excess B) = _
  rw [Finset.sum_filter, ← he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with h | e | h
  · simp [cutAt, h.ne, h, fullCut, RailArc.prefix]
  · simp [e, cutAt]
  · simp [cutAt, h.ne', h.not_gt, RailArc.prefix, RailArc.excess, RailArc.projection, RailArc.span]

variable {L : RailPortion}

theorem long_prefix_loss_le_015 (ha : L.AnglesIn (Icc 0.87 1.10)) (c : L.Cut) :
    -(L.prefixes c).excess 0.15 ≤ -L.excess 0.15 := by
  rw [neg_le_neg_iff]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (L.radius_nonneg i)
  change (L.arc i).excess 0.15 ≤ ((L.arc i).prefix (c i)).excess 0.15
  rw [← (L.arc i).excess_split 0.15 (c i)]
  apply add_le_of_nonpos_right
  rw [← neg_nonneg, ← RailArc.integral_loss]
  refine intervalIntegral.integral_nonneg (c i).property.1 fun A hA => sub_nonneg.mpr ?_
  exact (long_projection_015 (ha i ⟨hA.1, hA.2.trans (c i).property.2⟩)).le

theorem long_prefix_loss_015 {h : ℝ} (ha : L.AnglesIn (Icc 0.87 1.10))
    (hl : L.length < 0.395 * h) (hp : 0.263 * h < L.projection 0.15) (c : L.Cut) :
    -(L.prefixes c).excess 0.15 < (0.395 * railK - 0.263) * h := by
  apply (long_prefix_loss_le_015 ha c).trans_lt
  rw [excess_eq]
  have hk : 0 < railK := by linarith only [railK_mem.1]
  linarith only [mul_lt_mul_of_pos_left hl hk, hp]

end RailPortion
end Calibration

theorem ODERootData.long_switch_prefix_loss_015 (R : ODERootData) {h r z : ℝ}
    {L : RailPortion} (hh : 0 < h) (ha : L.AnglesIn (Icc 0.87 1.10))
    (hl : L.length < 0.395 * h) (hp : 0.263 * h < L.projection 0.15)
    (hr : r / h ∈ Ioo (1.260 : ℝ) 1.263) (c : L.Cut)
    (hz : z ∈ Icc R.switchArc.finish R.switchArc.start) :
    -((L.prefixes c).excess 0.15 + r * (R.switchArc.prefix z).excess 0.15) < 0.120 * h := by
  have hrp : 0 < r := (mul_pos (by norm_num) hh).trans ((lt_div_iff₀ hh).mp hr.1)
  have hru := (div_lt_iff₀ hh).mp hr.2
  have hC := mul_lt_mul_of_pos_left (R.switch_prefix_loss_015 hz) hrp
  have hL := RailPortion.long_prefix_loss_015 ha hl hp c
  linarith only [hL, hC, hru, mul_lt_mul_of_pos_right long_switch_loss_rate_015.2 hh]

namespace Calibration

theorem short_gain_015 : 0.0050 < 0.0435 * (cos 0.19 - railK) := by
  linarith only [one_sub_sq_div_two_le_cos (x := 0.19), railK_mem.2]

theorem next_width_loss_015 : 0.123 * 0.0372 ∈ Ioo (0 : ℝ) 0.0050 := by
  norm_num

namespace RailPortion

variable {S : RailPortion} {u h : ℝ}

theorem length_nonneg (P : RailPortion) : 0 ≤ P.length :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.radius_nonneg i) (sub_nonneg.mpr (P.ordered i))

theorem short_excess_015 (hs : S.AnglesIn (Icc 0.27 0.34)) :
    (cos 0.19 - railK) * S.length ≤ S.excess 0.15 := by
  refine S.excess_ge fun i A hA => ?_
  obtain ⟨hl, hu⟩ := hs i hA
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith only [hl])
    (by linarith only [pi_gt_three]) (by linarith only [hu])

theorem short_excess_nonneg_015 (hs : S.AnglesIn (Icc 0.27 0.34)) : 0 ≤ S.excess 0.15 :=
  (mul_nonneg (by linarith only [short_gain_015] : 0 ≤ cos 0.19 - railK)
    S.length_nonneg).trans (short_excess_015 hs)

theorem short_complete_gain_015 (hs : S.AnglesIn (Icc 0.27 0.34))
    (hu : 0 < u) (hl : 0.0435 * u < S.length) : 0.0050 * u < S.excess 0.15 := by
  have hp : 0 < cos 0.19 - railK := by linarith only [short_gain_015]
  calc
    _ < 0.0435 * (cos 0.19 - railK) * u := mul_lt_mul_of_pos_right short_gain_015 hu
    _ = (cos 0.19 - railK) * (0.0435 * u) := by rw [mul_comm 0.0435, mul_assoc]
    _ < _ := (mul_lt_mul_of_pos_left hl hp).trans_le (short_excess_015 hs)

theorem short_covers_next_015 (hs : S.AnglesIn (Icc 0.27 0.34)) (hu : 0 < u)
    (hl : 0.0435 * u < S.length) (hw : h < 0.0372 * u) : 0.123 * h < S.excess 0.15 := by
  calc
    _ < 0.123 * (0.0372 * u) := mul_lt_mul_of_pos_left hw (by norm_num)
    _ < 0.0050 * u := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right next_width_loss_015.2 hu
    _ < _ := short_complete_gain_015 hs hu hl

end RailPortion
end Calibration
end DelaunayStretch
