module

public import DelaunayChains.SaturatedGates.GateArcPositions
public import DelaunayChains.SaturatedGates.InscribedArc
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates.Wedge
open Side
open scoped Real

variable {n : ℕ} {C : DiskChain n} {i : Fin (n + 1)} {l r : Fin n}

theorem opposite_rail_eq_angle {s : Side} (hw : Wedge C i s) :
    C.rail i (opposite s) = 2 * (C.disk i).radius * wedgeAngle C i s := by
  rw [DiskChain.rail, hw.opposite_arc.advance, wedgeAngle, ← mul_assoc, mul_comm _ (2 : ℝ)]

variable (hw : Wedge C i upper)
include hw

theorem chordAngle_sub_eq (hl : l.succ = i) (hr : r.castSucc = i) :
    leftChordAngle C r - rightChordAngle C l = normalAngle C r - normalAngle C l := by
  have ha := (entrance_arc_positions C hl).1
  rw [hw.apex_eq, (exit_arc_positions C hr).1] at ha
  linarith only [ha]

theorem lower_rail_eq_normalAngle_sub (hl : l.succ = i) (hr : r.castSucc = i) :
    C.rail i lower = 2 * (C.disk i).radius * (normalAngle C r - normalAngle C l) := by
  rw [(rail_eq_chord_angles C hl hr).2, hw.chordAngle_sub_eq hl hr, ← two_mul,
    ← mul_assoc, mul_comm _ (2 : ℝ)]

theorem normalAngle_lt (hl : l.succ = i) (hr : r.castSucc = i) :
    normalAngle C l < normalAngle C r := by
  have hp : 0 < C.rail i lower := hw.pos
  rwa [hw.lower_rail_eq_normalAngle_sub hl hr,
    mul_pos_iff_of_pos_left (mul_pos two_pos (C.disk i).radius_pos), sub_pos] at hp

theorem chordAngle_lt (hl : l.succ = i) (hr : r.castSucc = i) :
    rightChordAngle C l < leftChordAngle C r := by
  rw [← sub_pos, hw.chordAngle_sub_eq hl hr, sub_pos]
  exact hw.normalAngle_lt hl hr

theorem angle_eq_normalAngle_sub (hl : l.succ = i) (hr : r.castSucc = i) :
    wedgeAngle C i upper = normalAngle C r - normalAngle C l := by
  apply mul_left_cancel₀ (mul_pos two_pos (C.disk i).radius_pos).ne'
  exact hw.opposite_rail_eq_angle.symm.trans (hw.lower_rail_eq_normalAngle_sub hl hr)

theorem exists_upper_angles :
    ∃ l r : Fin n, l.succ = i ∧ r.castSucc = i ∧
      let p := rightChordAngle C l
      let θ := leftChordAngle C r
      let ω := wedgeAngle C i upper
      0 < p ∧ p < θ ∧ θ < π ∧ ω = θ - p ∧ ω = normalAngle C r - normalAngle C l ∧
        0 < ω ∧ C.rail i lower = 2 * (C.disk i).radius * ω := by
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hw.internal.1
  obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.mpr hw.internal.2
  have he := hw.angle_eq_normalAngle_sub hl hr
  exact ⟨l, r, hl, hr, (rightChordAngle_mem C l).1, hw.chordAngle_lt hl hr,
    (leftChordAngle_mem C r).2, he.trans (hw.chordAngle_sub_eq hl hr).symm, he,
    he.symm ▸ sub_pos.mpr (hw.normalAngle_lt hl hr), hw.opposite_rail_eq_angle⟩

end DelaunayChains.SaturatedGates.Wedge
