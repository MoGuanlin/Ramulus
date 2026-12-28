module

public import DelaunayStretch.NumericInterface.RailSwitchBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration

namespace Calibration
namespace RailArc

variable (arc : RailArc)

def transverse : ℝ := arc.projection (π / 4 + π / 2)

theorem integral_transverse :
    (∫ A in arc.finish..arc.start, sin (A - π / 4)) = arc.transverse := by
  simp only [transverse, ← integral_projection, sub_add_eq_sub_sub, cos_sub_pi_div_two]

theorem transverse_eq :
    arc.transverse = cos (arc.finish - π / 4) - cos (arc.start - π / 4) := by
  simp only [transverse, projection, sub_add_eq_sub_sub, sin_sub_pi_div_two, neg_sub_neg]

variable {arc} {m z : ℝ}

theorem transverse_le (ho : arc.finish ≤ arc.start)
    (h : ∀ A ∈ Ioo arc.finish arc.start, sin (A - π / 4) ≤ m) :
    arc.transverse ≤ m * arc.span := by
  rw [← integral_transverse]
  calc
    _ ≤ ∫ _ in arc.finish..arc.start, m :=
      intervalIntegral.integral_mono_on_of_le_Ioo ho
        ((continuous_sin.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
        intervalIntegrable_const h
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, span]

theorem transverse_nonpos (ho : arc.finish ≤ arc.start)
    (h : ∀ A ∈ Icc arc.finish arc.start, sin (A - π / 4) ≤ 0) : arc.transverse ≤ 0 := by
  simpa only [zero_mul] using transverse_le ho fun A hA => h A (Ioo_subset_Icc_self hA)

theorem suffix_transverse_nonpos (hy : π / 4 - π ≤ arc.finish) (hx : arc.start ≤ π / 4 + π)
    (hf : arc.transverse ≤ 0) (hz : z ∈ Icc arc.finish arc.start) :
    (arc.suffix z).transverse ≤ 0 := by
  rw [transverse_eq, sub_nonpos] at hf ⊢
  change cos (arc.finish - π / 4) ≤ cos (z - π / 4)
  rcases le_total z (π / 4) with h | h
  · rw [← cos_neg (arc.finish - π / 4), ← cos_neg (z - π / 4)]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith only [h]) (by linarith only [hy])
      (by linarith only [hz.1])
  · exact hf.trans (cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr h)
      (by linarith only [hx]) (sub_le_sub_right hz.2 _))

end RailArc

theorem transverse_neg {A : ℝ} (h : A ∈ Icc (0 : ℝ) 0.60) : sin (A - π / 4) < 0 :=
  sin_neg_of_neg_of_neg_pi_lt (by linarith only [h.2, pi_gt_three])
    (by linarith only [h.1, pi_pos])

theorem short_transverse_neg {A : ℝ} (h : A ∈ Icc (0.27 : ℝ) 0.34) :
    sin (A - π / 4) < 0 :=
  transverse_neg ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

theorem long_transverse_rate : sin (1.10 - π / 4) ∈ Ioo (0 : ℝ) 0.311 := by
  have hl : 0 < 1.10 - π / 4 := by linarith only [pi_lt_d2]
  refine ⟨sin_pos_of_pos_of_lt_pi hl (by linarith only [pi_gt_three]), ?_⟩
  apply (sin_le_sin_of_le_of_le_pi_div_two (y := 0.315)
    (by linarith only [hl, pi_pos]) (by linarith only [pi_gt_three])
    (by linarith only [pi_gt_d2])).trans_lt
  exact (sin_lt_sub_cube_add_pow_five (by norm_num)).trans_le (by norm_num)

theorem long_transverse_lt {A : ℝ} (h : A ∈ Icc (0.87 : ℝ) 1.10) :
    sin (A - π / 4) < 0.311 :=
  (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h.1, pi_pos])
    (by linarith only [pi_gt_three]) (sub_le_sub_right h.2 _)).trans_lt long_transverse_rate.2

theorem initial_transverse_pair : (0.311 : ℝ) * 0.89 < 0.57 * 0.590 := by norm_num

theorem repeat_transverse_pair : (0.311 : ℝ) * 0.395 < 0.57 * 1.260 := by norm_num

end Calibration

namespace ODERootData

variable (R : ODERootData) {a A z : ℝ}

theorem root_transverse_neg (h : A ∈ Icc R.rootEnd 0.60) : sin (A - π / 4) < 0 :=
  transverse_neg ⟨by linarith only [h.1, R.rootEnd_mem.1], h.2⟩

theorem terminal_short_transverse_neg (ha : a ∈ terminalControls)
    (h : A ∈ Icc (R.terminalShortArc a).finish (R.terminalShortArc a).start) :
    sin (A - π / 4) < 0 := by
  obtain ⟨hx, hy⟩ := R.terminal_short_angles ha
  exact transverse_neg ⟨by linarith only [h.1, hy.1], by linarith only [h.2, hx.2]⟩

theorem root_suffix_transverse (hz : z ∈ Icc R.rootEnd 0.60) :
    (⟨z, R.rootEnd⟩ : RailArc).transverse ≤ 0 :=
  RailArc.transverse_nonpos hz.1 fun _ hA => (R.root_transverse_neg ⟨hA.1, hA.2.trans hz.2⟩).le

theorem terminal_short_suffix_transverse (ha : a ∈ terminalControls)
    (hz : z ∈ Icc (R.terminalShortArc a).finish (R.terminalShortArc a).start) :
    ((R.terminalShortArc a).suffix z).transverse ≤ 0 :=
  RailArc.transverse_nonpos hz.1 fun _ hA =>
    (R.terminal_short_transverse_neg ha ⟨hA.1, hA.2.trans hz.2⟩).le

theorem switch_transverse_lt : R.switchArc.transverse < -0.57 := by
  obtain ⟨hx, hy⟩ := R.switch_angles
  have ht : 0.977 < cos (R.switchArc.start - π / 4) := by
    refine lt_of_lt_of_le ?_ (cos_le_cos_of_nonneg_of_le_pi (y := 0.212)
      (by linarith only [hx.1, pi_lt_d2]) (by linarith only [pi_gt_three])
      (by linarith only [hx.2, pi_gt_d2]))
    exact lt_of_lt_of_le (by norm_num) one_sub_sq_div_two_le_cos
  have hb : cos (R.switchArc.finish - π / 4) < 0.405 := by
    rw [← cos_neg]
    apply (cos_le_cos_of_nonneg_of_le_pi (x := 1.154) (by norm_num)
      (by linarith only [hy.1, pi_gt_three]) (by linarith only [hy.2, pi_gt_d2])).trans_lt
    apply (cos_le_sum 1.154 (n := 5) (by decide)).trans_lt
    norm_num [Finset.sum_range_succ]
  rw [RailArc.transverse_eq]
  linarith only [ht, hb]

theorem terminal_long_transverse_neg (ha : a ∈ terminalControls) :
    (R.terminalLongArc a).transverse < 0 := by
  obtain ⟨hx, hy⟩ := R.terminal_long_angles ha
  rw [RailArc.transverse_eq, sub_neg, ← cos_neg ((R.terminalLongArc a).finish - π / 4)]
  exact cos_lt_cos_of_nonneg_of_le_pi (by linarith only [hx.1, pi_lt_d2])
    (by linarith only [hy.1, pi_gt_three]) (by linarith only [hy.2, hx.2, pi_gt_three])

theorem switch_suffix_transverse (hz : z ∈ Icc R.switchArc.finish R.switchArc.start) :
    (R.switchArc.suffix z).transverse ≤ 0 := by
  obtain ⟨hx, hy⟩ := R.switch_angles
  exact RailArc.suffix_transverse_nonpos (by linarith only [hy.1, pi_gt_three])
    (by linarith only [hx.2, pi_gt_three]) (by linarith only [R.switch_transverse_lt]) hz

theorem terminal_long_suffix_transverse (ha : a ∈ terminalControls)
    (hz : z ∈ Icc (R.terminalLongArc a).finish (R.terminalLongArc a).start) :
    ((R.terminalLongArc a).suffix z).transverse ≤ 0 := by
  obtain ⟨hx, hy⟩ := R.terminal_long_angles ha
  exact RailArc.suffix_transverse_nonpos (by linarith only [hy.1, pi_gt_three])
    (by linarith only [hx.2, pi_gt_three]) (R.terminal_long_transverse_neg ha).le hz

end ODERootData

namespace Calibration.RailPortion

variable (P : RailPortion)

def transverse : ℝ := P.projection (π / 4 + π / 2)

theorem transverse_le {m : ℝ} (h : ∀ i, ∀ A ∈ Ioo (P.arc i).finish (P.arc i).start,
    sin (A - π / 4) ≤ m) : P.transverse ≤ m * P.length := by
  rw [transverse, projection, length, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (RailArc.transverse_le (P.ordered i) (h i)) (P.radius_nonneg i)

def suffixes (c : P.Cut) : RailPortion where
  count := P.count
  arc i := (P.arc i).suffix (c i)
  radius := P.radius
  radius_nonneg := P.radius_nonneg
  ordered i := (c i).property.1

theorem AnglesIn.suffixes {P : RailPortion} {s : Set ℝ} (ha : P.AnglesIn s) (c : P.Cut) :
    (P.suffixes c).AnglesIn s :=
  fun i _ hA => ha i ⟨hA.1, hA.2.trans (c i).property.2⟩

theorem suffixes_length_le (c : P.Cut) : (P.suffixes c).length ≤ P.length :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_right (c i).property.2 _) (P.radius_nonneg i)

variable {S L : RailPortion}

theorem short_suffix_transverse (hs : S.AnglesIn (Icc 0.27 0.34)) (c : S.Cut) :
    (S.suffixes c).transverse ≤ 0 := by
  simpa only [zero_mul] using (S.suffixes c).transverse_le fun i _ hA =>
    (short_transverse_neg (hs.suffixes c i (Ioo_subset_Icc_self hA))).le

theorem long_suffix_angles_cutAt (ha : L.AnglesIn (Icc 0.87 1.82))
    (j : Fin L.count) (z : Icc (L.arc j).finish (L.arc j).start)
    (hz : (z : ℝ) ≤ 1.10) (hlater : ∀ i, j < i → (L.arc i).start ≤ 1.10) :
    ∀ i, Ioo (L.arc i).finish (L.cutAt j z i : ℝ) ⊆ Icc 0.87 1.10 := by
  intro i A hA
  refine ⟨(ha i ⟨hA.1.le, hA.2.le.trans (L.cutAt j z i).property.2⟩).1, ?_⟩
  rcases lt_trichotomy i j with h | e | h
  · simp [cutAt, h.ne, h, fullCut] at hA
  · subst i
    exact hA.2.le.trans (by simpa [cutAt] using hz)
  · exact hA.2.le.trans ((L.cutAt j z i).property.2.trans (hlater i h))

theorem long_suffix_transverse_le (c : L.Cut)
    (ha : ∀ i, Ioo (L.arc i).finish (c i : ℝ) ⊆ Icc 0.87 1.10) :
    (L.suffixes c).transverse ≤ 0.311 * L.length :=
  ((L.suffixes c).transverse_le fun i _ hA => (long_transverse_lt (ha i hA)).le).trans
    (mul_le_mul_of_nonneg_left (L.suffixes_length_le c) (by norm_num))

end Calibration.RailPortion
end DelaunayStretch
