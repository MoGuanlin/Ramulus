module

public import DelaunayStretch.Criticality.CrossingAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder Side Set
open scoped Real

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1)) (j : Fin n)

def thetaIn : ℝ := Fin.cases 0 (fun k => C.chordAngle k k.succ) i

def thetaOut : ℝ := Fin.lastCases π (fun k => C.chordAngle k k.castSucc) i

def phiIn : ℝ := Fin.cases (C.disk 0).centerAngle C.normalAngle i

def phiOut : ℝ := Fin.lastCases (-(C.disk (Fin.last n)).centerAngle) C.normalAngle i

def meanRailAngle : ℝ := C.thetaOut i - C.thetaIn i

@[simp] theorem thetaIn_zero : C.thetaIn 0 = 0 := rfl

@[simp] theorem thetaIn_succ : C.thetaIn j.succ = C.chordAngle j j.succ := by
  rw [thetaIn, Fin.cases_succ]

@[simp] theorem thetaOut_castSucc : C.thetaOut j.castSucc = C.chordAngle j j.castSucc := by
  rw [thetaOut, Fin.lastCases_castSucc]

@[simp] theorem thetaOut_last : C.thetaOut (Fin.last n) = π := by
  rw [thetaOut, Fin.lastCases_last]

@[simp] theorem phiIn_zero : C.phiIn 0 = (C.disk 0).centerAngle := rfl

@[simp] theorem phiIn_succ : C.phiIn j.succ = C.normalAngle j := by
  rw [phiIn, Fin.cases_succ]

@[simp] theorem phiOut_castSucc : C.phiOut j.castSucc = C.normalAngle j := by
  rw [phiOut, Fin.lastCases_castSucc]

@[simp] theorem phiOut_last : C.phiOut (Fin.last n) = -(C.disk (Fin.last n)).centerAngle := by
  rw [phiOut, Fin.lastCases_last]

theorem abs_phiIn_lt_pi_div_two : |C.phiIn i| < π / 2 := by
  cases i using Fin.cases with
  | zero => exact ((C.disk 0).centerAngle_spec (C.abs_y_center_lt_radius 0)).1
  | succ k => rw [phiIn_succ]; exact (C.normalAngle_spec k).1

theorem abs_phiOut_lt_pi_div_two : |C.phiOut i| < π / 2 := by
  cases i using Fin.lastCases with
  | last =>
    rw [phiOut_last, abs_neg]
    exact ((C.disk _).centerAngle_spec (C.abs_y_center_lt_radius _)).1
  | cast k => rw [phiOut_castSucc]; exact (C.normalAngle_spec k).1

theorem abs_phi_sub_lt_pi : |C.phiOut i - C.phiIn i| < π :=
  (abs_sub _ _).trans_lt ((add_lt_add (C.abs_phiOut_lt_pi_div_two i)
    (C.abs_phiIn_lt_pi_div_two i)).trans_eq (add_halves π))

theorem g_entrance_eq :
    C.g i.castSucc = 2 * (C.disk i).radius * Real.sin (C.thetaIn i) := by
  cases i using Fin.cases with
  | zero => simp
  | succ k =>
    rw [Fin.castSucc_succ, thetaIn_succ]
    exact C.g_eq_two_mul_sin_chordAngle k (Or.inr rfl)

theorem g_exit_eq :
    C.g i.succ = 2 * (C.disk i).radius * Real.sin (C.thetaOut i) := by
  cases i using Fin.lastCases with
  | last => simp
  | cast k =>
    rw [thetaOut_castSucc]
    exact C.g_eq_two_mul_sin_chordAngle k (Or.inl rfl)

theorem arcPos_entrance :
    (C.disk i).arcPos upper (C.pos (tag i.castSucc upper)) =
      C.thetaIn i - C.phiIn i - π / 2 ∧
    (C.disk i).arcPos lower (C.pos (tag i.castSucc lower)) =
      C.thetaIn i + C.phiIn i - π / 2 := by
  cases i using Fin.cases with
  | zero =>
    have h (s : Side) := (C.disk 0).arcPos_left s C.source_on C.source_axis
      (C.center_mem_query 0).1
    rw [Fin.castSucc_zero, tag_zero, tag_zero, h, h, Disk.arcHalfAngle_upper,
      Disk.arcHalfAngle_lower, thetaIn_zero, phiIn_zero]
    constructor <;> ring
  | succ k =>
    rw [Fin.castSucc_succ, tag_gate, tag_gate, thetaIn_succ, phiIn_succ]
    exact C.arcPos_gate k (Or.inr rfl)

theorem arcPos_exit :
    (C.disk i).arcPos upper (C.pos (tag i.succ upper)) =
      C.thetaOut i - C.phiOut i - π / 2 ∧
    (C.disk i).arcPos lower (C.pos (tag i.succ lower)) =
      C.thetaOut i + C.phiOut i - π / 2 := by
  cases i using Fin.lastCases with
  | last =>
    have h (s : Side) := (C.disk (Fin.last n)).arcPos_right s C.sink_on C.sink_axis
      (C.center_mem_query (Fin.last n)).2
    rw [Fin.succ_last, tag_last, tag_last, h, h, Disk.arcHalfAngle_upper,
      Disk.arcHalfAngle_lower, thetaOut_last, phiOut_last]
    constructor <;> ring
  | cast k =>
    rw [tag_gate, tag_gate, thetaOut_castSucc, phiOut_castSucc]
    exact C.arcPos_gate k (Or.inl rfl)

theorem railFormulas :
    C.rail i upper = (C.disk i).radius * (C.meanRailAngle i - C.phiOut i + C.phiIn i) ∧
    C.rail i lower = (C.disk i).radius * (C.meanRailAngle i + C.phiOut i - C.phiIn i) := by
  obtain ⟨hu, hl⟩ := C.arcPos_entrance i
  obtain ⟨ku, kl⟩ := C.arcPos_exit i
  rw [rail, rail, hu, hl, ku, kl, meanRailAngle]
  constructor <;> ring

theorem mean_rail_eq :
    (C.rail i upper + C.rail i lower) / 2 = (C.disk i).radius * C.meanRailAngle i := by
  rw [(C.railFormulas i).1, (C.railFormulas i).2]
  ring

theorem rail_sub_eq :
    C.rail i upper - C.rail i lower = 2 * (C.disk i).radius * (C.phiIn i - C.phiOut i) := by
  rw [(C.railFormulas i).1, (C.railFormulas i).2]
  ring

theorem rail_nonneg (s : Side) : 0 ≤ C.rail i s := C.weight_nonneg (.rail i s)

theorem not_both_rails_zero : ¬ (C.rail i upper = 0 ∧ C.rail i lower = 0) := by
  rintro ⟨hu, hl⟩
  apply i.castSucc_lt_succ.ne
  apply C.injective_G
  rw [G, G, (C.rail_eq_zero_iff i upper).mp hu, (C.rail_eq_zero_iff i lower).mp hl]

theorem meanRailAngle_pos : 0 < C.meanRailAngle i := by
  have hu := C.rail_nonneg i upper
  have hl := C.rail_nonneg i lower
  rw [← mul_pos_iff_of_pos_left (C.disk i).radius_pos, ← C.mean_rail_eq]
  apply half_pos
  exact lt_of_le_of_ne' (add_nonneg hu hl) fun he =>
    C.not_both_rails_zero i ((add_eq_zero_iff_of_nonneg hu hl).mp he)

theorem thetaIn_lt_thetaOut : C.thetaIn i < C.thetaOut i :=
  sub_pos.mp (C.meanRailAngle_pos i)

def IsStump : Prop := ∀ s, 0 < C.rail i s

def IsWedge : Prop := ∃ s, C.rail i s = 0

theorem isStump_iff_not_isWedge : C.IsStump i ↔ ¬ C.IsWedge i := by
  simp only [IsStump, IsWedge, not_exists, lt_iff_le_and_ne', C.rail_nonneg, true_and, Ne]

theorem isStump_or_isWedge : C.IsStump i ∨ C.IsWedge i :=
  (em (C.IsWedge i)).symm.imp_left (C.isStump_iff_not_isWedge i).mpr

theorem zero_rail_tip (s : Side) (hz : C.rail i s = 0) :
    C.pos (tag i.castSucc s) = C.pos (tag i.succ s) ∧
    0 < s.height (C.pos (tag i.castSucc s)) := by
  have he := (C.rail_eq_zero_iff i s).mp hz
  have ht : C.SharedEndpoint i (C.pos (tag i.castSucc s)) := ⟨s, rfl, he⟩
  exact ⟨he, lt_of_le_of_ne' (C.tag_height_nonneg _ s) fun h =>
    C.ne_axis_of_mem_consecutive_gates i ht.mem ((s.height_eq_zero_iff _).mp h)⟩

theorem isStump_zero : C.IsStump 0 := by
  rw [isStump_iff_not_isWedge]
  rintro ⟨s, hs⟩
  exact (C.zero_rail_tip 0 s hs).2.ne' ((s.height_eq_zero_iff _).mpr C.source_axis)

theorem isStump_last : C.IsStump (Fin.last n) := by
  rw [isStump_iff_not_isWedge]
  rintro ⟨s, hs⟩
  obtain ⟨he, ht⟩ := C.zero_rail_tip _ s hs
  rw [he, Fin.succ_last, tag_last] at ht
  exact ht.ne' ((s.height_eq_zero_iff _).mpr C.sink_axis)

theorem IsWedge.internal {C : DiskChain n} {i : Fin (n + 1)} (hw : C.IsWedge i) :
    i ≠ 0 ∧ i ≠ Fin.last n := by
  constructor
  · rintro rfl
    exact (C.isStump_iff_not_isWedge _).mp C.isStump_zero hw
  · rintro rfl
    exact (C.isStump_iff_not_isWedge _).mp C.isStump_last hw

theorem IsWedge.chordAngles {C : DiskChain n} {i : Fin (n + 1)} (hw : C.IsWedge i) :
    0 < C.thetaIn i ∧ C.thetaIn i < C.thetaOut i ∧ C.thetaOut i < π := by
  refine ⟨?_, C.thetaIn_lt_thetaOut i, ?_⟩
  · cases i using Fin.cases with
    | zero => exact (hw.internal.1 rfl).elim
    | succ k =>
      rw [thetaIn_succ]
      exact (C.chordAngle_spec k (Or.inr rfl)).1.1
  · cases i using Fin.lastCases with
    | last => exact (hw.internal.2 rfl).elim
    | cast k =>
      rw [thetaOut_castSucc]
      exact (C.chordAngle_spec k (Or.inl rfl)).1.2

theorem abs_phi_sub_le_meanRailAngle : |C.phiOut i - C.phiIn i| ≤ C.meanRailAngle i := by
  have hu := C.rail_nonneg i upper
  have hl := C.rail_nonneg i lower
  rw [(C.railFormulas i).1, mul_nonneg_iff_of_pos_left (C.disk i).radius_pos] at hu
  rw [(C.railFormulas i).2, mul_nonneg_iff_of_pos_left (C.disk i).radius_pos] at hl
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

theorem upper_rail_eq_zero_iff :
    C.rail i upper = 0 ↔ C.meanRailAngle i = C.phiOut i - C.phiIn i := by
  rw [(C.railFormulas i).1, mul_eq_zero, or_iff_right (C.disk i).radius_pos.ne']
  constructor <;> intro h <;> linarith only [h]

theorem lower_rail_eq_zero_iff :
    C.rail i lower = 0 ↔ C.meanRailAngle i = C.phiIn i - C.phiOut i := by
  rw [(C.railFormulas i).2, mul_eq_zero, or_iff_right (C.disk i).radius_pos.ne']
  constructor <;> intro h <;> linarith only [h]

theorem isWedge_iff_abs_phi_sub_eq :
    C.IsWedge i ↔ |C.phiOut i - C.phiIn i| = C.meanRailAngle i := by
  rw [abs_eq (C.meanRailAngle_pos i).le, ← neg_eq_iff_eq_neg, neg_sub]
  constructor
  · rintro ⟨s, hs⟩
    cases s with
    | upper => exact Or.inl ((C.upper_rail_eq_zero_iff i).mp hs).symm
    | lower => exact Or.inr ((C.lower_rail_eq_zero_iff i).mp hs).symm
  · rintro (hu | hl)
    · exact ⟨upper, (C.upper_rail_eq_zero_iff i).mpr hu.symm⟩
    · exact ⟨lower, (C.lower_rail_eq_zero_iff i).mpr hl.symm⟩

theorem isStump_iff_abs_phi_sub_lt :
    C.IsStump i ↔ |C.phiOut i - C.phiIn i| < C.meanRailAngle i := by
  rw [isStump_iff_not_isWedge, isWedge_iff_abs_phi_sub_eq, lt_iff_le_and_ne,
    and_iff_right (C.abs_phi_sub_le_meanRailAngle i)]

theorem IsWedge.angle_mem {C : DiskChain n} {i : Fin (n + 1)} (hw : C.IsWedge i) :
    C.meanRailAngle i ∈ Ioo 0 π :=
  ⟨C.meanRailAngle_pos i, ((C.isWedge_iff_abs_phi_sub_eq i).mp hw).symm.trans_lt
    (C.abs_phi_sub_lt_pi i)⟩

end DelaunayStretch.DiskChain
