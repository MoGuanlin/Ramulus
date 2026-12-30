module

public import DelaunayStretch.LowerBound.TransverseBlocks
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration Ladder

variable {s : Side} {p q : Pt}

namespace TwoWingChain

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)

theorem terminal_suffix_lower_projection_pos_iff (hp : p ∈ arc C n (Fin.last _) s) :
    0 < railProjection s (π / 2 - 0.4) p (rightTerminal R n) ↔ p ≠ rightTerminal R n := by
  have hb : -0.4 ≤ (markedAngles C n (Fin.last _) s).finish ∧
      (markedAngles C n (Fin.last _) s).start ≤ 1.20 := by
    have ha := wingTerminalControl_mem C n
    rw [markedAngles_terminal, terminalRailArc]
    split
    · obtain ⟨hx, hy⟩ := R.terminal_short_angles ha
      exact ⟨le_trans (by norm_num) hy.1.le, hx.2.le.trans (by norm_num)⟩
    · obtain ⟨hx, hy⟩ := R.terminal_long_angles ha
      exact ⟨le_trans (by norm_num) hy.1.le, hx.2.le.trans (by norm_num)⟩
  have hz := arcAngle_mem C hp
  have h := subarc_lower_projection_pos_iff C hp (exit_mem_arc C (Fin.last _) s)
    hz.1 hb.1 (hz.2.trans hb.2)
  rwa [Fin.succ_last, tag_last, twoWingChain_sink] at h

theorem entrance_mem_restartTail (k : Fin (n + 1)) (s : Side) :
    (restartGate R k).endpoint s ∈ restartTail C k s := by
  rw [← pos_restart_entrance C k s]
  exact ⟨_, le_rfl, entrance_mem_arc C _ _⟩

include C in
private theorem through_restart (k : Fin (n + 1))
    (hp : InTerminalCone s p ((restartGate R k).endpoint s))
    (ht :
      let a := (restartGate R k).endpoint s
      let v := rightTerminal R n
      InTerminalCone s a v ∧ (a ≠ v → 0 < railProjection s (π / 2 - 0.4) a v)) :
    InTerminalCone s p (rightTerminal R n) ∧
      (p ≠ rightTerminal R n → 0 < railProjection s (π / 2 - 0.4) p (rightTerminal R n)) := by
  have he : (restartGate R k).endpoint s ≠ rightTerminal R n := by
    intro h
    have hh := (restartGate_crossesAxis C k).height_endpoint s
    rw [h, (s.height_eq_zero_iff _).mpr (rightTerminal_axis C n)] at hh
    exact lt_irrefl _ hh
  refine ⟨hp.trans ht.1, fun _ => ?_⟩
  rw [← railProjection_add s _ p ((restartGate R k).endpoint s) (rightTerminal R n)]
  exact add_pos_of_nonneg_of_pos hp.1 (ht.2 he)

theorem restartTail_projection_bounds (k : Fin (n + 1)) (hp : p ∈ restartTail C k s) :
    InTerminalCone s p (rightTerminal R n) ∧
      (p ≠ rightTerminal R n → 0 < railProjection s (π / 2 - 0.4) p (rightTerminal R n)) := by
  induction k using Fin.reverseInduction generalizing p with
  | last =>
    rw [restartTail_last] at hp
    exact ⟨terminal_suffix_inTerminalCone C hp, (terminal_suffix_lower_projection_pos_iff C hp).mpr⟩
  | cast j ih =>
    rw [restartTail_castSucc] at hp
    rcases hp with hp | hp
    · exact through_restart C j.succ (cycle_suffix_inTerminalCone C j hp)
        (ih (entrance_mem_restartTail C j.succ s))
    · exact ih hp

variable (hn : 0 < n)

theorem supportTail_projection_bounds (hp : p ∈ supportTail C hn s) :
    InTerminalCone s p (rightTerminal R n) ∧
      (p ≠ rightTerminal R n → 0 < railProjection s (π / 2 - 0.4) p (rightTerminal R n)) := by
  let k := Fin.succ (⟨0, hn⟩ : Fin n)
  rcases le_total (railLabel C n p) (railLabel C n ((restartGate R k).endpoint s)) with h | h
  · exact through_restart C k (supportTail_first_block_inTerminalCone C hn hp h)
      (restartTail_projection_bounds C k (entrance_mem_restartTail C k s))
  · exact restartTail_projection_bounds C k ((mem_restartTail_iff C hn k).mpr ⟨hp.1, h⟩)

theorem supportTail_inTerminalCone (hp : p ∈ supportTail C hn s) :
    InTerminalCone s p (rightTerminal R n) :=
  (supportTail_projection_bounds C hn hp).1

end TwoWingChain

theorem railProjection_eq_height (s : Side) (B : ℝ) (p q : Pt) :
    railProjection s B p q =
      (x q - x p) * sin B + (s.height p - s.height q) * cos B := by
  rw [railProjection_eq]
  cases s <;> simp only [sideSign, height] <;> ring

private theorem cos_four_tenths_pos : 0 < cos 0.4 :=
  cos_pos_of_mem_Ioo (by constructor <;> linarith only [pi_gt_three])

theorem railProjection_lower_eq (s : Side) (p q : Pt) :
    railProjection s (π / 2 - 0.4) p q =
      (x q - x p - tan (-0.4) * (s.height p - s.height q)) * cos 0.4 := by
  rw [railProjection_eq_height, sin_pi_div_two_sub, cos_pi_div_two_sub, tan_neg, neg_mul,
    sub_neg_eq_add, add_mul, mul_comm (tan 0.4), mul_assoc _ (tan 0.4),
    tan_mul_cos cos_four_tenths_pos.ne']

theorem inTerminalCone_iff (s : Side) (p q : Pt) :
    InTerminalCone s p q ↔
      x q - x p ∈ Icc (tan (-0.4) * (s.height p - s.height q)) (s.height p - s.height q) := by
  have hc : 0 < cos (π / 4) :=
    cos_pos_of_mem_Ioo (by constructor <;> linarith only [pi_pos])
  rw [InTerminalCone, railProjection_lower_eq, mul_nonneg_iff_of_pos_right cos_four_tenths_pos,
    sub_nonneg, railProjection_eq_height, sin_add_pi_div_two, cos_add_pi_div_two,
    sin_pi_div_four.trans cos_pi_div_four.symm, mul_neg, ← sub_eq_add_neg, sub_nonpos,
    mul_le_mul_iff_left₀ hc, mem_Icc]

namespace InTerminalCone

private theorem tan_lower_mem : tan (-0.4) ∈ Ioo (-1 : ℝ) 0 := by
  constructor
  · rw [← tan_pi_div_four, ← tan_neg]
    apply tan_lt_tan_of_lt_of_lt_pi_div_two <;> linarith only [pi_gt_three]
  · exact tan_neg_of_neg_of_pi_div_two_lt (by norm_num) (by linarith only [pi_gt_three])

theorem height_le (h : InTerminalCone s p q) : s.height q ≤ s.height p := by
  obtain ⟨hl, hu⟩ := (inTerminalCone_iff s p q).mp h
  apply sub_nonneg.mp
  by_contra! hn
  exact (mul_pos_of_neg_of_neg tan_lower_mem.2 hn).not_ge (hl.trans (hu.trans hn.le))

theorem abs_x_sub_le (h : InTerminalCone s p q) :
    |x q - x p| ≤ s.height p - s.height q := by
  obtain ⟨hl, hu⟩ := (inTerminalCone_iff s p q).mp h
  refine abs_le.mpr ⟨?_, hu⟩
  rw [← neg_one_mul]
  exact (mul_le_mul_of_nonneg_right tan_lower_mem.1.le (sub_nonneg.mpr h.height_le)).trans hl

end InTerminalCone

namespace TwoWingChain

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)

theorem supportTail_abs_x_sub_le (hn : 0 < n) (hp : p ∈ supportTail C hn s) :
    |x (rightTerminal R n) - x p| ≤ s.height p := by
  have h := (supportTail_inTerminalCone C hn hp).abs_x_sub_le
  rwa [(s.height_eq_zero_iff _).mpr (rightTerminal_axis C n), sub_zero] at h

end TwoWingChain
end DelaunayStretch.LowerBound
