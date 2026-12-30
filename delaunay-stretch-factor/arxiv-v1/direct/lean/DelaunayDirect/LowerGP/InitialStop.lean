module

public import DelaunayDirect.LowerGP.Fan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.InitialFan

open Real Set

def d (h : ℝ) : ℝ := turn h 2 (π / 2)

def length (h : ℝ) (i : ℕ) : ℝ := fanLength 2 (π / 2) (d h) i

theorem length_eq (h : ℝ) (i : ℕ) : length h i = 2 * cos (i * d h) := by
  rw [length, fanLength, fanParam, sin_pi_div_two_sub, sin_pi_div_two, div_one]

def admissible (h : ℝ) : Set ℕ := {i | i * d h < π / 2 ∧ i * h ≤ length h i}

def stop (h : ℝ) : ℕ := sSup (admissible h)

variable {h : ℝ} (hh : h ∈ Ioc 0 (1 / 2)) {i : ℕ}
local notation "m" => stop h

section
include hh

theorem step : Step h 2 (π / 2) :=
  ⟨hh.1, by linarith only [hh.2], pi_div_two_pos, le_rfl⟩

theorem d_mem : d h ∈ Ioo 0 (π / 2) :=
  ⟨(step hh).turn_pos, (step hh).turn_lt⟩

theorem sin_d : sin (d h) = h / 2 := by
  have he : 2 * sin (d h) = h * sin (π / 2) := (step hh).mul_sin_turn
  rw [sin_pi_div_two, mul_one] at he
  linarith only [he]

theorem one_mem : 1 ∈ admissible h := by
  have ha : (1 : ℕ) * d h < π / 2 := by simpa using (d_mem hh).2
  refine ⟨ha, le_trans ?_ ((step hh).sub_le_fanLength ha)⟩
  rw [Nat.cast_one, one_mul]
  linarith only [hh.2]

theorem admissible_finite : (admissible h).Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge (π / 2 / d h)
  refine (finite_Iic n).subset fun i hi => (Nat.cast_le (α := ℝ)).mp ?_
  exact ((lt_div_iff₀ (d_mem hh).1).mpr hi.1).le.trans hn

theorem stop_greatest : IsGreatest (admissible h) m :=
  Set.Nonempty.isGreatest_csSup ⟨1, one_mem hh⟩ (admissible_finite hh)

theorem one_le_stop : 1 ≤ m := (stop_greatest hh).2 (one_mem hh)

theorem angle_mem : m * d h ∈ Ioo 0 (π / 2) :=
  ⟨mul_pos (Nat.cast_pos.mpr (one_le_stop hh)) (d_mem hh).1, (stop_greatest hh).1.1⟩

theorem mem_iff_le_stop : i ∈ admissible h ↔ i ≤ m := by
  obtain ⟨⟨ha, hl⟩, hmax⟩ := stop_greatest hh
  refine ⟨fun hi => hmax hi, fun hi => ⟨(step hh).fan_prefix ha hi, ?_⟩⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.1.le).trans
    (hl.trans ((step hh).fanLength_le ha hi))

theorem length_mem (hi : i ≤ m) : length h i ∈ Icc 1 2 := by
  obtain ⟨ha, hl⟩ := (mem_iff_le_stop hh).mpr hi
  have hl' : 2 - i * h ≤ length h i := (step hh).sub_le_fanLength ha
  refine ⟨by linarith only [hl, hl'], ?_⟩
  rw [length_eq]
  exact mul_le_of_le_one_right zero_le_two (cos_le_one _)

theorem next_angle_lt : (m + 1 : ℕ) * d h < π / 2 := by
  apply ((step hh).lt_fanLength_iff (angle_mem hh).2).mp
  exact lt_of_lt_of_le (by linarith only [hh.2]) (length_mem hh le_rfl).1

theorem next_label_fails : length h (m + 1) < (m + 1 : ℕ) * h := by
  apply lt_of_not_ge
  intro hl
  exact Nat.not_succ_le_self m ((stop_greatest hh).2 ⟨next_angle_lt hh, hl⟩)

theorem slack_mem : length h m - m * h ∈ Ico 0 (2 * h) := by
  have hl : length h m - h < length h (m + 1) :=
    ((step hh).fanLength_succ_mem (next_angle_lt hh)).1
  have hf := hl.trans (next_label_fails hh)
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hf
  exact ⟨sub_nonneg.mpr (stop_greatest hh).1.2, by linarith only [hf]⟩

end

def points (h : ℝ) : ℕ → Ends Point := Ends.initial.fan .A h 2 (π / 2) 0 1

def labels (h : ℝ) (i : ℕ) : Ends ℝ := ⟨i * h, 0⟩

@[simp] theorem points_zero (h : ℝ) : points h 0 = Ends.initial := rfl

@[simp] theorem fixed_B (h : ℝ) (i : ℕ) : (points h i).B = Ends.initial.B :=
  Ends.initial.fixed_fan .A h 2 (π / 2) 0 1 i

@[simp] theorem labels_zero (h : ℝ) : labels h 0 = ⟨0, 0⟩ := by
  simp [labels]

theorem labels_succ (h : ℝ) (i : ℕ) :
    labels h (i + 1) = (labels h i).advance .A h := by
  simp [labels, Ends.advance, add_mul]

theorem label_diff (h : ℝ) (i : ℕ) : (labels h i).A - (labels h i).B = i * h :=
  sub_zero _

theorem mean_eq (h : ℝ) (i : ℕ) : (labels h i).mean = i * h / 2 := by
  rw [Ends.mean, labels, add_zero]

include hh

theorem active (hi : i ≤ m) :
    (points h i).Active (length h i) (-(i * d h)) 1 := by
  have he := Ends.active_initial.fan (step hh) .A ((mem_iff_le_stop hh).mpr hi).1
  rw [Side.sign, neg_one_mul, zero_add] at he
  exact he

theorem label_bounds (hi : i ≤ m) :
    (labels h i).A - (labels h i).B ∈ Icc 0 (length h i) := by
  rw [label_diff]
  exact ⟨mul_nonneg (Nat.cast_nonneg i) hh.1.le, ((mem_iff_le_stop hh).mpr hi).2⟩

theorem active_label_le (hi : i ≤ m) :
    |(labels h i).A - (labels h i).B| ≤ dist (points h i).A (points h i).B := by
  obtain ⟨h₀, hL⟩ := label_bounds hh hi
  rw [abs_of_nonneg h₀, (active hh hi).dist_eq]
  exact hL

theorem midX_eq (hi : i ≤ m) :
    (points h i).midX = sin (i * d h) * cos (i * d h) := by
  have hx := congrArg (fun v : Point => v 0) (active hh hi).vector
  simp [Ends.initial, length_eq] at hx
  rw [Ends.midX_eq, fixed_B, hx]
  change (_ + 0) / 2 = _
  ring

theorem stop_slack : (labels h m).slack (length h m) ∈ Ico 0 (2 * h) := by
  rw [Ends.slack, label_diff]
  exact slack_mem hh

theorem last_angle :
    (points h m).oppositeAngle (points h (m - 1)).A = π / 2 - m * d h :=
  Ends.active_initial.fan_last_angle (step hh) .A (angle_mem hh).2 (one_le_stop hh)

end DelaunayDirect.LowerGP.InitialFan
