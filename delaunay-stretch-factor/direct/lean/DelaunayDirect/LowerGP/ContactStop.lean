module

public import DelaunayDirect.LowerGP.ContactEntry
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.ContactFan

open Real Set EuclideanGeometry

variable {R : ODERootData} {B : OrdinaryRun R} (W : OrdinaryPath B)

def stop : ℕ := sSup (admissible W)

local notation "a" => arcsin R.s
local notation "L" => B.length B.stop
local notation "j" => stop W

theorem label_diff (i : ℕ) :
    (labels W i).A - (labels W i).B =
      (W.labels B.stop).A - (W.labels B.stop).B - i * B.h :=
  sub_add_eq_sub_sub _ _ _

theorem points_succ (i : ℕ) :
    points W (i + 1) = (points W i).step .B B.h (length B i) (a - i * d B)
      (W.angle B.stop + i * d B) W.ν := by
  rw [points, Ends.fan_succ, Side.sign, one_mul]
  rfl

variable {ℓ₀ : ℝ} (V : B.Valid ℓ₀) {i : ℕ}
include V

theorem admissible_finite : (admissible W).Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge (a / d B)
  refine (finite_Iic n).subset fun i hi => (Nat.cast_le (α := ℝ)).mp ?_
  exact ((lt_div_iff₀ (d_mem V).1).mpr hi.1).le.trans hn

theorem stop_greatest : IsGreatest (admissible W) j :=
  Set.Nonempty.isGreatest_csSup ⟨1, one_mem W V⟩ (admissible_finite W V)

theorem one_le_stop : 1 ≤ j := (stop_greatest W V).2 (one_mem W V)

theorem mem_iff_le_stop : i ∈ admissible W ↔ i ≤ j :=
  ⟨fun hi => (stop_greatest W V).2 hi, mem_of_le W V (stop_greatest W V).1⟩

theorem eq_stop_iff : i = j ↔ i ∈ admissible W ∧ i + 1 ∉ admissible W := by
  rw [mem_iff_le_stop W V, mem_iff_le_stop W V, not_le, Nat.lt_succ_iff, le_antisymm_iff]

theorem angle_lt (hi : i ≤ j) : i * d B < a :=
  ((mem_iff_le_stop W V).mpr hi).1

theorem angle_mem : j * d B ∈ Ioo 0 a :=
  ⟨mul_pos (Nat.cast_pos.mpr (one_le_stop W V)) (d_mem V).1, angle_lt W V le_rfl⟩

theorem next_label_fails (ha : (j + 1 : ℕ) * d B < a) :
    length B (j + 1) < (labels W (j + 1)).B - (labels W (j + 1)).A :=
  lt_of_not_ge fun hl => ((eq_stop_iff W V).mp rfl).2 ⟨ha, hl⟩

theorem length_mem (hi : i ≤ j) : length B i ∈ Ioc 0 L := by
  have ha := angle_lt W V hi
  exact ⟨(step V).fanLength_pos ha,
    ((step V).fanLength_le ha (Nat.zero_le i)).trans_eq (length_zero V)⟩

theorem reverse_label_le (ha : i * d B < a) :
    (labels W i).A - (labels W i).B ≤ length B i := by
  rw [label_diff]
  exact (sub_le_sub (W.label_bounds V le_rfl).2 le_rfl).trans ((step V).sub_le_fanLength ha)

theorem label_bounds (hi : i ≤ j) :
    (labels W i).A - (labels W i).B ≤ length B i ∧
      (labels W i).B - (labels W i).A ≤ length B i := by
  obtain ⟨ha, hl⟩ := (mem_iff_le_stop W V).mpr hi
  exact ⟨reverse_label_le W V ha, hl⟩

theorem active (hi : i ≤ j) :
    (points W i).Active (length B i) (W.angle B.stop + i * d B) W.ν := by
  have he := (W.active V le_rfl).fan (step V) .B (angle_lt W V hi)
  rw [Side.sign, one_mul] at he
  exact he

theorem dist_eq (hi : i ≤ j) :
    dist (points W i).A (points W i).B = length B i :=
  (active W V hi).dist_eq

theorem active_label_le (hi : i ≤ j) :
    |(labels W i).A - (labels W i).B| ≤ dist (points W i).A (points W i).B := by
  rw [dist_eq W V hi, abs_sub_le_iff]
  exact label_bounds W V hi

theorem step_of_lt_stop (hi : i < j) : Step B.h (length B i) (a - i * d B) :=
  (step V).fanStep (angle_lt W V (Nat.succ_le_of_lt hi))

theorem boundary_angle (hi : i < j) :
    ∠ (points W i).B (W.points B.stop).A (points W (i + 1)).B = d B :=
  (W.active V le_rfl).fan_angle_fixed (step V) .B (angle_lt W V (Nat.succ_le_of_lt hi))

theorem last_angle :
    (points W j).oppositeAngle (points W (j - 1)).B = a - j * d B :=
  (W.active V le_rfl).fan_last_angle (step V) .B (angle_mem W V).2 (one_le_stop W V)

end DelaunayDirect.LowerGP.ContactFan
