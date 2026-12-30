module

public import DelaunayStretch.UpperBound.SignedCircleCosts.TaggedDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set Side Ladder

variable {n : ℕ} {A : DiskChain n} {i : Fin (n + 1)} {j : Fin (n + 2)}
  {O : Disk} {a φ b ψ θ : ℝ}

def levelMidpoint (A : DiskChain n) (j : Fin (n + 2)) : Pt :=
  midpoint ℝ (A.pos (tag j upper)) (A.pos (tag j lower))

@[simp] theorem levelMidpoint_zero (A : DiskChain n) :
    levelMidpoint A 0 = A.pos .source := by simp [levelMidpoint]

@[simp] theorem levelMidpoint_last (A : DiskChain n) :
    levelMidpoint A (Fin.last (n + 1)) = A.pos .sink := by simp [levelMidpoint]

private theorem half_pi_mem : π / 2 ∈ Icc (0 : ℝ) π :=
  ⟨pi_div_two_pos.le, (half_lt_self pi_pos).le⟩

namespace GateAt

variable (h : GateAt A j O θ φ)
include h

theorem midpoint_eq : levelMidpoint A j = chordPoint O θ φ 0 := by
  rw [levelMidpoint, ← h.tips, ← h.tips, midpoint_eq_smul_add, smul_add,
    invOf_eq_inv, chordPoint_eq_affine]
  simp [one_div]

theorem midpoint_eq_sub :
    levelMidpoint A j = O.center - (O.radius * cos θ) • (!₂[cos φ, sin φ] : Pt) := by
  rw [h.midpoint_eq]
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [chordPoint, x, y]

theorem x_midpoint :
    x (levelMidpoint A j) = x O.center - O.radius * cos θ * cos φ := by
  rw [h.midpoint_eq, x_chordPoint, mul_zero, zero_mul, sub_zero]

theorem acute_iff : θ < π / 2 ↔ x (levelMidpoint A j) < x O.center := by
  rw [h.x_midpoint, sub_lt_self_iff, mul_pos_iff_of_pos_right h.gate.cos_pos,
    mul_pos_iff_of_pos_left O.radius_pos, ← cos_pi_div_two,
    strictAntiOn_cos.lt_iff_gt half_pi_mem h.gate.angle]

theorem reverse_acute_iff : π - θ < π / 2 ↔ x O.center < x (levelMidpoint A j) := by
  have he : x (levelMidpoint A j) - x O.center = O.radius * cos (π - θ) * cos φ := by
    rw [h.x_midpoint, cos_pi_sub]
    ring
  conv_rhs => rw [← sub_pos]
  rw [he, mul_pos_iff_of_pos_right h.gate.cos_pos,
    mul_pos_iff_of_pos_left O.radius_pos, ← cos_pi_div_two,
    strictAntiOn_cos.lt_iff_gt half_pi_mem h.gate.reverse.angle]

end GateAt

theorem GateAt.two_acute_iff {Q : Disk} (hl : GateAt A j O b ψ) (hr : GateAt A j Q a φ) :
    π - b < π / 2 ∧ a < π / 2 ↔ x (levelMidpoint A j) ∈ Ioo (x O.center) (x Q.center) := by
  rw [hl.reverse_acute_iff, hr.acute_iff, mem_Ioo]

private theorem sin_le_iff_angle_sum (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ π) :
    sin a ≤ sin b ↔ a + b ≤ π := by
  have hp : 0 < 2 * sin ((b - a) / 2) := by
    apply mul_pos zero_lt_two
    exact sin_pos_of_pos_of_lt_pi (half_pos (sub_pos.mpr hab))
      (by linarith only [ha, hb, pi_pos])
  have hm : (b + a) / 2 ∈ Icc (0 : ℝ) π := by
    constructor <;> linarith only [ha, hab, hb]
  rw [← sub_nonneg, sin_sub_sin, mul_nonneg_iff_of_pos_left hp, ← cos_pi_div_two,
    strictAntiOn_cos.le_iff_ge half_pi_mem hm, div_le_div_iff_of_pos_right zero_lt_two, add_comm]

namespace DiskGates

variable (g : DiskGates A i a φ b ψ)
include g

theorem width_le_iff : A.h i.castSucc ≤ A.h i.succ ↔ a + b ≤ π := by
  rw [← g.entrance.width_eq, ← g.exit.width_eq, halfWidth, halfWidth,
    mul_le_mul_iff_right₀ (A.disk i).radius_pos]
  exact sin_le_iff_angle_sum g.entrance.gate.angle.1 g.lt g.exit.gate.angle.2

theorem reverse_width_le_iff : A.h i.succ ≤ A.h i.castSucc ↔ π ≤ a + b := by
  have h := sin_le_iff_angle_sum g.exit.gate.reverse.angle.1 (sub_lt_sub_left g.lt π)
    g.entrance.gate.reverse.angle.2
  rw [sin_pi_sub, sin_pi_sub] at h
  rw [← g.exit.width_eq, ← g.entrance.width_eq, halfWidth, halfWidth,
    mul_le_mul_iff_right₀ (A.disk i).radius_pos, h]
  constructor <;> intro he <;> linarith only [he]

theorem width_eq_iff : A.h i.castSucc = A.h i.succ ↔ b = π - a := by
  rw [le_antisymm_iff, g.width_le_iff, g.reverse_width_le_iff, ← le_antisymm_iff,
    eq_sub_iff_add_eq, add_comm]

theorem acute_of_width_le (hw : A.h i.castSucc ≤ A.h i.succ) : a < π / 2 := by
  linarith only [g.lt, g.width_le_iff.mp hw]

theorem reverse_acute_of_width_le (hw : A.h i.succ ≤ A.h i.castSucc) : π - b < π / 2 := by
  linarith only [g.lt, g.reverse_width_le_iff.mp hw]

end DiskGates

theorem midpoint_lt_center_of_width_le (hw : A.h i.castSucc ≤ A.h i.succ) :
    x (levelMidpoint A i.castSucc) < x (A.disk i).center := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
  exact g.entrance.acute_iff.mp (g.acute_of_width_le hw)

theorem center_lt_midpoint_of_width_le (hw : A.h i.succ ≤ A.h i.castSucc) :
    x (A.disk i).center < x (levelMidpoint A i.succ) := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
  exact g.exit.reverse_acute_iff.mp (g.reverse_acute_of_width_le hw)

theorem center_between_midpoints_of_width_eq (hw : A.h i.castSucc = A.h i.succ) :
    x (A.disk i).center ∈ Ioo (x (levelMidpoint A i.castSucc)) (x (levelMidpoint A i.succ)) :=
  ⟨midpoint_lt_center_of_width_le hw.le, center_lt_midpoint_of_width_le hw.ge⟩

def LeftWingDisk (A : DiskChain n) (i : Fin (n + 1)) : Prop :=
  ∀ ⦃b ψ : ℝ⦄, GateAt A i.succ (A.disk i) b ψ → π - b < π / 2 →
    (A.rail i upper = 0 ∨ A.rail i lower = 0) ∧ A.h i.castSucc ≤ 2 * A.h i.succ / 3

def RightWingDisk (A : DiskChain n) (i : Fin (n + 1)) : Prop :=
  ∀ ⦃a φ : ℝ⦄, GateAt A i.castSucc (A.disk i) a φ → a < π / 2 →
    (A.rail i upper = 0 ∨ A.rail i lower = 0) ∧ A.h i.succ ≤ 2 * A.h i.castSucc / 3

theorem DiskGates.leftWingDisk_iff (g : DiskGates A i a φ b ψ) :
    LeftWingDisk A i ↔ (π - b < π / 2 → (A.rail i upper = 0 ∨ A.rail i lower = 0) ∧
      A.h i.castSucc ≤ 2 * A.h i.succ / 3) := by
  refine ⟨fun h => h g.exit, ?_⟩
  intro h b' ψ' hb
  rwa [(hb.unique g.exit).1]

theorem DiskGates.rightWingDisk_iff (g : DiskGates A i a φ b ψ) :
    RightWingDisk A i ↔ (a < π / 2 → (A.rail i upper = 0 ∨ A.rail i lower = 0) ∧
      A.h i.succ ≤ 2 * A.h i.castSucc / 3) := by
  refine ⟨fun h => h g.entrance, ?_⟩
  intro h a' φ' ha
  rwa [(ha.unique g.entrance).1]

theorem leftWingDisk_iff_midpoint :
    LeftWingDisk A i ↔ (x (A.disk i).center < x (levelMidpoint A i.succ) →
      (A.rail i upper = 0 ∨ A.rail i lower = 0) ∧ A.h i.castSucc ≤ 2 * A.h i.succ / 3) := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
  rw [g.leftWingDisk_iff, g.exit.reverse_acute_iff]

theorem rightWingDisk_iff_midpoint :
    RightWingDisk A i ↔ (x (levelMidpoint A i.castSucc) < x (A.disk i).center →
      (A.rail i upper = 0 ∨ A.rail i lower = 0) ∧ A.h i.succ ≤ 2 * A.h i.castSucc / 3) := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
  rw [g.rightWingDisk_iff, g.entrance.acute_iff]

theorem adjacent_wingDisk_iff (A : DiskChain n) (k : Fin n) :
    LeftWingDisk A k.castSucc ∨ RightWingDisk A k.succ ↔
      (x (levelMidpoint A k.castSucc.succ) ∈
        Ioo (x (A.disk k.castSucc).center) (x (A.disk k.succ).center) →
        (A.rail k.castSucc upper = 0 ∨ A.rail k.castSucc lower = 0) ∧
          A.h k.castSucc.castSucc ≤ 2 * A.h k.castSucc.succ / 3 ∨
        (A.rail k.succ upper = 0 ∨ A.rail k.succ lower = 0) ∧
          A.h k.succ.succ ≤ 2 * A.h k.castSucc.succ / 3) := by
  rw [leftWingDisk_iff_midpoint, rightWingDisk_iff_midpoint, Fin.castSucc_succ, mem_Ioo]
  simp only [imp_iff_not_or, not_and_or, or_assoc, or_left_comm, or_comm]

private theorem not_tied_of_terminal (hi : i = 0 ∨ i = Fin.last n) :
    ¬ (A.rail i upper = 0 ∨ A.rail i lower = 0) := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
  exact not_or.mpr ⟨(g.rail_pos_of_terminal hi upper).ne', (g.rail_pos_of_terminal hi lower).ne'⟩

theorem LeftWingDisk.width_lt (h : LeftWingDisk A i) : A.h i.castSucc < A.h i.succ := by
  by_contra! hw
  obtain ⟨ht, hd⟩ := leftWingDisk_iff_midpoint.mp h (center_lt_midpoint_of_width_le hw)
  cases i using Fin.lastCases with
  | last => exact not_tied_of_terminal (.inr rfl) ht
  | cast k =>
    have hp : 0 < A.h k.castSucc.succ := half_pos (A.g_pos k)
    linarith only [hw, hd, hp]

theorem RightWingDisk.width_lt (h : RightWingDisk A i) : A.h i.succ < A.h i.castSucc := by
  by_contra! hw
  obtain ⟨ht, hd⟩ := rightWingDisk_iff_midpoint.mp h (midpoint_lt_center_of_width_le hw)
  cases i using Fin.cases with
  | zero => exact not_tied_of_terminal (.inl rfl) ht
  | succ k =>
    have hp : 0 < A.h k.succ.castSucc := by rw [Fin.castSucc_succ]; exact half_pos (A.g_pos k)
    linarith only [hw, hd, hp]

end DelaunayStretch.SignedCircleCosts
