module

public import DelaunayStretch.NumericInterface.RailProjection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set

namespace Calibration

def sinLower7 (x : ℝ) : ℝ := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

theorem sinLower7_lt_sin {x : ℝ} (hx : 0 < x) : sinLower7 x < sin x := by
  have h := sum_lt_sin_of_pos hx (n := 4) (by decide) (by decide)
  norm_num [Finset.sum_range_succ] at h
  unfold sinLower7
  linarith only [h]

namespace RailArc

variable {arc : RailArc} {B m : ℝ}

theorem lt_average_of_bounds (p q w : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hx : arc.start - B ∈ Icc p (π / 2)) (hy : B - arc.finish ∈ Icc q (π / 2))
    (hw : arc.span ≤ w) (hm : 0 ≤ m) (ht : m * w ≤ sinLower7 p + sinLower7 q) :
    m < arc.average B := by
  have hs : 0 < arc.span := sub_pos.mpr (by linarith only [hp, hq, hx.1, hy.1])
  rw [average, lt_div_iff₀ hs, projection, ← neg_sub B arc.finish, sin_neg, sub_neg_eq_add]
  apply ((mul_le_mul_of_nonneg_left hw hm).trans ht).trans_lt
  exact add_lt_add
    ((sinLower7_lt_sin hp).trans_le
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hp, pi_pos]) hx.2 hx.1))
    ((sinLower7_lt_sin hq).trans_le
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hq, pi_pos]) hy.2 hy.1))

theorem initialLoss_lt_of_le {d : ℝ} (hl : B + π / 6 ≤ arc.start)
    (hd : arc.start - B ≤ d) (hu : d ≤ π) :
    arc.initialLoss B < 0.8661 * (d - 3.1415 / 6) - sinLower7 d + 1 / 2 := by
  have h : 0 ≤ -(⟨B + d, arc.start⟩ : RailArc).excess B := by
    rw [← integral_loss]
    refine intervalIntegral.integral_nonneg (show arc.start ≤ B + d by linarith only [hd]) ?_
    intro A hA
    change A ∈ Icc arc.start (B + d) at hA
    rw [sub_nonneg, ← cos_pi_div_six_eq_railK]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith only [pi_pos])
      (by linarith only [hA.2, hu]) (by linarith only [hl, hA.1])
  have hk : railK < 0.8661 :=
    (div_lt_iff₀ zero_lt_two).mpr ((sqrt_lt' (by norm_num)).mpr (by norm_num))
  have hmul := mul_le_mul hk.le (show d - π / 6 ≤ d - 3.1415 / 6 by linarith only [pi_gt_d4])
    (by linarith only [hl, hd]) (by norm_num)
  simp only [excess, projection, span, add_sub_cancel_left] at h
  unfold initialLoss
  linarith only [h, hmul, sinLower7_lt_sin (show 0 < d by linarith only [hl, hd, pi_pos])]

end RailArc
end Calibration

open Calibration

namespace ODERootData

variable (R : ODERootData) {a z : ℝ}

theorem switch_projection_060 :
    0.885 < cos (R.switchArc.start - 0.60) ∧ 0.885 < R.switchArc.average 0.60 := by
  obtain ⟨⟨xl, xu⟩, yl, yu⟩ := R.switch_angles
  constructor
  · refine lt_of_lt_of_le ?_ (cos_le_cos_of_nonneg_of_le_pi (y := 0.397)
      (by linarith only [xl]) (by linarith only [pi_gt_three]) (by linarith only [xu]))
    exact lt_of_lt_of_le (by norm_num) one_sub_sq_div_two_le_cos
  · refine RailArc.lt_average_of_bounds 0.396 0.969 1.367 (by norm_num) (by norm_num)
      ⟨?_, ?_⟩ ⟨?_, ?_⟩ (by unfold RailArc.span; linarith only [xu, yl]) (by norm_num)
      (by norm_num [sinLower7])
    all_goals linarith only [xl, xu, yl, yu, pi_gt_three]

theorem terminal_long_average_060 (ha : a ∈ terminalControls) :
    railK < (R.terminalLongArc a).average 0.60 := by
  obtain ⟨⟨xl, xu⟩, yl, yu⟩ := R.terminal_long_angles ha
  apply railK_mem.2.trans
  refine RailArc.lt_average_of_bounds 0.592 0.913 1.508 (by norm_num) (by norm_num)
    ⟨?_, ?_⟩ ⟨?_, ?_⟩ (R.terminal_long_arc_bounds ha).1.2.le (by norm_num)
    (by norm_num [sinLower7])
  all_goals linarith only [xl, xu, yl, yu, pi_gt_three]

theorem terminal_long_threshold_060 (ha : a ∈ terminalControls) :
    0.60 + π / 6 ∈ Ioo (R.terminalLongArc a).finish (R.terminalLongArc a).start := by
  obtain ⟨hx, hy⟩ := R.terminal_long_angles ha
  exact ⟨by linarith only [hy.2, pi_pos], by linarith only [hx.1, pi_lt_d4]⟩

theorem terminal_long_loss_060 (ha : a ∈ terminalControls) :
    (R.terminalLongArc a).initialLoss 0.60 / a ∈ Ioo (0 : ℝ) 0.002 := by
  have hx := (R.terminal_long_threshold_060 ha).2
  have hu := (R.terminal_long_angles ha).1.2
  have hp : 0 < a := by linarith only [ha.1]
  refine ⟨div_pos (RailArc.initialLoss_pos hx (by linarith only [hu, pi_gt_three])) hp,
    (div_lt_iff₀ hp).mpr ?_⟩
  apply (RailArc.initialLoss_lt_of_le (d := 0.593) hx.le (by linarith only [hu])
    (by linarith only [pi_gt_three])).trans_le
  exact le_trans (by norm_num [sinLower7]) (mul_le_mul_of_nonneg_left ha.1 (by norm_num))

theorem terminal_long_projection_068 (ha : a ∈ terminalControls) :
    0.87 < cos ((R.terminalLongArc a).start - 0.68) ∧
    0.87 < (R.terminalLongArc a).average 0.68 := by
  obtain ⟨⟨xl, xu⟩, yl, yu⟩ := R.terminal_long_angles ha
  constructor
  · refine lt_of_lt_of_le ?_ (cos_le_cos_of_nonneg_of_le_pi (y := 0.513)
      (by linarith only [xl]) (by linarith only [pi_gt_three]) (by linarith only [xu]))
    refine lt_trans ?_ (sum_lt_cos (n := 4) (by norm_num) (by decide) (by decide))
    norm_num [Finset.sum_range_succ]
  · refine RailArc.lt_average_of_bounds 0.512 0.993 1.508 (by norm_num) (by norm_num)
      ⟨?_, ?_⟩ ⟨?_, ?_⟩ (R.terminal_long_arc_bounds ha).1.2.le (by norm_num)
      (by norm_num [sinLower7])
    all_goals linarith only [xl, xu, yl, yu, pi_gt_three]

theorem switch_prefix_average_060 (hz : z ∈ Ico R.switchArc.finish R.switchArc.start) :
    0.885 < (R.switchArc.prefix z).average 0.60 := by
  obtain ⟨hx, hy⟩ := R.switch_angles
  obtain ⟨hi, hf⟩ := R.switch_projection_060
  exact (lt_min hi hf).trans_le (RailArc.average_prefix (by linarith only [hy.1, pi_gt_three])
    (by linarith only [hx.2, pi_gt_three]) hz)

theorem switch_prefix_excess_060 (hz : z ∈ Ico R.switchArc.finish R.switchArc.start) :
    0 < (R.switchArc.prefix z).excess 0.60 :=
  (RailArc.excess_pos_iff hz.2).mpr
    (railK_mem.2.trans (lt_trans (by norm_num) (R.switch_prefix_average_060 hz)))

theorem terminal_long_prefix_average_068 (ha : a ∈ terminalControls)
    (hz : z ∈ Ico (R.terminalLongArc a).finish (R.terminalLongArc a).start) :
    0.87 < ((R.terminalLongArc a).prefix z).average 0.68 := by
  obtain ⟨hx, hy⟩ := R.terminal_long_angles ha
  obtain ⟨hi, hf⟩ := R.terminal_long_projection_068 ha
  exact (lt_min hi hf).trans_le (RailArc.average_prefix (by linarith only [hy.1, pi_gt_three])
    (by linarith only [hx.2, pi_gt_three]) hz)

theorem terminal_long_prefix_excess_068 (ha : a ∈ terminalControls)
    (hz : z ∈ Ico (R.terminalLongArc a).finish (R.terminalLongArc a).start) :
    0 < ((R.terminalLongArc a).prefix z).excess 0.68 :=
  (RailArc.excess_pos_iff hz.2).mpr
    (railK_mem.2.trans (lt_trans (by norm_num) (R.terminal_long_prefix_average_068 ha hz)))

theorem terminal_long_prefix_loss_060 {h : ℝ} (hh : 0 < h) (ha : a ∈ terminalControls)
    (hz : z ∈ Icc (R.terminalLongArc a).finish (R.terminalLongArc a).start) :
    -(h / a * ((R.terminalLongArc a).prefix z).excess 0.60) < 0.002 * h := by
  obtain ⟨hx, hy⟩ := R.terminal_long_angles ha
  have ht := R.terminal_long_threshold_060 ha
  have he := (RailArc.excess_nonneg_iff (arc := R.terminalLongArc a)
    (ht.1.trans ht.2)).mpr (R.terminal_long_average_060 ha).le
  have hl := RailArc.prefix_loss_le (by linarith only [hy.1, pi_gt_three])
    (by linarith only [hx.2, pi_gt_three]) ht.2 (Or.inl he) hz
  rw [← mul_neg, div_mul_eq_mul_div, mul_div_assoc, mul_comm 0.002]
  exact mul_lt_mul_of_pos_left ((div_le_div_of_nonneg_right hl
    (by linarith only [ha.1])).trans_lt (R.terminal_long_loss_060 ha).2) hh

end ODERootData

namespace Calibration

theorem RailArc.prefix_excess_nonneg {arc : RailArc} {B z : ℝ}
    (hz : z ∈ Icc arc.finish arc.start)
    (hp : ∀ t ∈ Ico arc.finish arc.start, 0 < (arc.prefix t).excess B) :
    0 ≤ (arc.prefix z).excess B := by
  rcases hz.2.eq_or_lt with he | hl
  · simp [he, RailArc.excess, RailArc.projection, RailArc.span, RailArc.prefix]
  exact (hp z ⟨hz.1, hl⟩).le

theorem RailArc.excess_ge_of_projection {arc : RailArc} {m B : ℝ}
    (ho : arc.finish ≤ arc.start) (hc : ∀ A ∈ Icc arc.finish arc.start, m ≤ cos (A - B)) :
    (m - railK) * arc.span ≤ arc.excess B := by
  rcases ho.eq_or_lt with he | hl
  · simp [RailArc.excess, RailArc.projection, RailArc.span, he]
  obtain ⟨A, hA, he⟩ := RailArc.exists_average_eq B hl
  have hm : m ≤ arc.average B := (hc A (Ioo_subset_Icc_self hA)).trans_eq he.symm
  rw [sub_mul, RailArc.excess]
  exact sub_le_sub_right ((le_div_iff₀ (show 0 < arc.span from sub_pos.mpr hl)).mp hm) _

structure RailPortion where
  count : ℕ
  arc : Fin count → RailArc
  radius : Fin count → ℝ
  radius_nonneg : ∀ i, 0 ≤ radius i
  ordered : ∀ i, (arc i).finish ≤ (arc i).start

namespace RailPortion

variable (P : RailPortion)

def length : ℝ := ∑ i, P.radius i * (P.arc i).span

def projection (B : ℝ) : ℝ := ∑ i, P.radius i * (P.arc i).projection B

def excess (B : ℝ) : ℝ := ∑ i, P.radius i * (P.arc i).excess B

def AnglesIn (s : Set ℝ) : Prop := ∀ i, Icc (P.arc i).finish (P.arc i).start ⊆ s

theorem excess_eq (B : ℝ) : P.excess B = P.projection B - railK * P.length := by
  simp only [excess, RailArc.excess, projection, length, Finset.mul_sum, mul_sub,
    Finset.sum_sub_distrib, mul_left_comm railK]

theorem excess_ge {m B : ℝ} (hc : ∀ i, ∀ A ∈ Icc (P.arc i).finish (P.arc i).start,
    m ≤ cos (A - B)) : (m - railK) * P.length ≤ P.excess B := by
  rw [length, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (RailArc.excess_ge_of_projection (P.ordered i) (hc i))
    (P.radius_nonneg i)

variable {P}

theorem short_excess_060 (hs : P.AnglesIn (Icc 0.27 0.34)) :
    (cos 0.33 - railK) * P.length ≤ P.excess 0.60 :=
  P.excess_ge fun i _ hA => (short_projections (hs i hA)).1

theorem short_excess_068 (hs : P.AnglesIn (Icc 0.27 0.34)) : 0 ≤ P.excess 0.68 := by
  simpa only [sub_self, zero_mul] using
    P.excess_ge fun i _ hA => (short_projections (hs i hA)).2.le

end RailPortion

theorem short_gain_060 : 0.002 * 0.0372 < (cos 0.33 - railK) * 0.0435 := by
  linarith only [one_sub_sq_div_two_le_cos (x := 0.33), railK_mem.2]

theorem RailPortion.short_covers_terminal_060 {S : RailPortion} {u h : ℝ}
    (hs : S.AnglesIn (Icc 0.27 0.34)) (hu : 0 < u)
    (hl : 0.0435 * u < S.length) (hw : h < 0.0372 * u) :
    0.002 * h < S.excess 0.60 := by
  have hp : 0 < cos 0.33 - railK := by linarith only [short_gain_060]
  calc
    _ < 0.002 * (0.0372 * u) := mul_lt_mul_of_pos_left hw (by norm_num)
    _ < (cos 0.33 - railK) * (0.0435 * u) := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_lt_mul_of_pos_right short_gain_060 hu
    _ < _ := (mul_lt_mul_of_pos_left hl hp).trans_le (RailPortion.short_excess_060 hs)

end Calibration

namespace ODERootData

variable (R : ODERootData)

theorem ordinary_switch_excess_060 (P : RailPortion)
    (hp : ∀ i, Icc (P.arc i).finish (P.arc i).start ⊆ Icc 0.092 1.10 ∨
      ∃ z ∈ Icc R.switchArc.finish R.switchArc.start, P.arc i = R.switchArc.prefix z) :
    0 ≤ P.excess 0.60 := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg (P.radius_nonneg i) ?_
  rcases hp i with ho | ⟨z, hz, he⟩
  · simpa only [sub_self, zero_mul] using RailArc.excess_ge_of_projection (P.ordered i)
      (fun _ hA => (ordinary_projection (ho hA)).le)
  · rw [he]
    exact RailArc.prefix_excess_nonneg hz fun _ => R.switch_prefix_excess_060

end ODERootData

end DelaunayStretch
