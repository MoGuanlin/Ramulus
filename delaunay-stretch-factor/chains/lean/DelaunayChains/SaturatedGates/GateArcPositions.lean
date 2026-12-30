module

public import DelaunayChains.SaturatedGates.ArcPosition
public import DelaunayChains.SaturatedGates.GateAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side
open scoped Real

theorem chord_endpoint (M : Pt) (r θ φ : ℝ) :
    M + (r * Real.sin θ) • unitDirection (φ + π / 2) =
      M + (r * Real.cos θ) • unitDirection φ + r • unitDirection (π - θ + φ) := by
  apply PiLp.ext
  simp [Fin.forall_fin_two, unitDirection, Real.cos_add, Real.sin_add,
    Real.cos_pi_sub, Real.sin_pi_sub]
  constructor <;> ring

section Directions

variable (O : Disk) (θ φ : ℝ)

theorem arcPoint_upper_direction :
    O.arcPoint upper (θ - φ - π / 2) =
      O.center + O.radius • unitDirection (π - θ + φ) := by
  rw [show π - θ + φ = π - (θ - φ) by ring]
  apply PiLp.ext
  simp [Fin.forall_fin_two, Disk.arcPoint, x, y, unitDirection, Real.sin_sub_pi_div_two,
    Real.cos_sub_pi_div_two, Real.cos_pi_sub, Real.sin_pi_sub]

theorem arcPoint_lower_direction :
    O.arcPoint lower (θ + φ - π / 2) =
      O.center + O.radius • unitDirection (π + θ + φ) := by
  rw [show π + θ + φ = θ + φ + π by ring]
  apply PiLp.ext
  simp [Fin.forall_fin_two, Disk.arcPoint, x, y, unitDirection, Real.sin_sub_pi_div_two,
    Real.cos_sub_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
  ring

variable {θ φ} (hθ : θ ∈ Set.Ioo 0 π) (hφ : φ ∈ Set.Ioo (-(π / 2)) (π / 2))
include hθ hφ

theorem arcFromLeft_upper_direction :
    arcFromLeft O upper (O.center + O.radius • unitDirection (π - θ + φ)) =
      θ + diskAngle O - φ := by
  have ht : θ - φ - π / 2 ∈ Set.Ioo (-π) π :=
    ⟨by linarith only [hθ.1, hφ.2], by linarith only [hθ.2, hφ.1]⟩
  rw [← arcPoint_upper_direction, arcFromLeft, O.arcPos_arcPoint _ ⟨ht.1, ht.2.le⟩,
    arcHalfAngle_upper]
  ring

theorem arcFromLeft_lower_direction :
    arcFromLeft O lower (O.center + O.radius • unitDirection (π + θ + φ)) =
      θ - diskAngle O + φ := by
  have ht : θ + φ - π / 2 ∈ Set.Ioo (-π) π :=
    ⟨by linarith only [hθ.1, hφ.1], by linarith only [hθ.2, hφ.2]⟩
  rw [← arcPoint_lower_direction, arcFromLeft, O.arcPos_arcPoint _ ⟨ht.1, ht.2.le⟩,
    arcHalfAngle_lower]
  ring

end Directions

namespace GateCoordinates

variable {n : ℕ} {C : DiskChain n} {j : Fin n} {O : Disk} {X : ℝ}
  (h : GateCoordinates C j O X)
include h

theorem upper_endpoint :
    C.pos (.gate j upper) =
      O.center + O.radius • unitDirection (π - chordAngle O X + normalAngle C j) := by
  rw [(gate_endpoints C j).1, ← h.sin_eq, chord_endpoint, ← h.center_angle]

theorem lower_endpoint :
    C.pos (.gate j lower) =
      O.center + O.radius • unitDirection (π + chordAngle O X + normalAngle C j) := by
  have he := chord_endpoint (gateMidpoint C j) O.radius (-chordAngle O X) (normalAngle C j)
  rw [Real.sin_neg, mul_neg, neg_smul, ← sub_eq_add_neg, Real.cos_neg, sub_neg_eq_add,
    ← h.center_angle, h.sin_eq, ← (gate_endpoints C j).2] at he
  exact he

theorem arcFromLeft_upper :
    arcFromLeft O upper (C.pos (.gate j upper)) =
      chordAngle O X + diskAngle O - normalAngle C j := by
  rw [h.upper_endpoint, arcFromLeft_upper_direction O h.angle_mem (normalAngle_mem C j)]

theorem arcFromLeft_lower :
    arcFromLeft O lower (C.pos (.gate j lower)) =
      chordAngle O X - diskAngle O + normalAngle C j := by
  rw [h.lower_endpoint, arcFromLeft_lower_direction O h.angle_mem (normalAngle_mem C j)]

theorem arcFromLeft_add :
    arcFromLeft O upper (C.pos (.gate j upper)) +
      arcFromLeft O lower (C.pos (.gate j lower)) = 2 * chordAngle O X := by
  rw [h.arcFromLeft_upper, h.arcFromLeft_lower]
  ring

end GateCoordinates

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def leftChordAngle : ℝ :=
  chordAngle (C.disk j.castSucc) (-chordOffset (C.disk j.castSucc) (C.disk j.succ))

def rightChordAngle : ℝ :=
  let O := C.disk j.castSucc
  let Q := C.disk j.succ
  chordAngle Q (dist O.center Q.center - chordOffset O Q)

theorem leftChordAngle_mem : leftChordAngle C j ∈ Set.Ioo 0 π :=
  (gateCoordinates_left C j).angle_mem

theorem rightChordAngle_mem : rightChordAngle C j ∈ Set.Ioo 0 π :=
  (gateCoordinates_right C j).angle_mem

variable {i : Fin (n + 1)} {l r : Fin n}

theorem entrance_arc_positions (hl : l.succ = i) :
    let O := C.disk i
    arcFromLeft O upper (C.pos (tag i.castSucc upper)) =
      rightChordAngle C l + diskAngle O - normalAngle C l ∧
    arcFromLeft O lower (C.pos (tag i.castSucc lower)) =
      rightChordAngle C l - diskAngle O + normalAngle C l := by
  subst i
  rw [Fin.castSucc_succ, tag_gate, tag_gate]
  exact ⟨(gateCoordinates_right C l).arcFromLeft_upper,
    (gateCoordinates_right C l).arcFromLeft_lower⟩

theorem exit_arc_positions (hr : r.castSucc = i) :
    let O := C.disk i
    arcFromLeft O upper (C.pos (tag i.succ upper)) =
      leftChordAngle C r + diskAngle O - normalAngle C r ∧
    arcFromLeft O lower (C.pos (tag i.succ lower)) =
      leftChordAngle C r - diskAngle O + normalAngle C r := by
  subst i
  rw [tag_gate, tag_gate]
  exact ⟨(gateCoordinates_left C r).arcFromLeft_upper,
    (gateCoordinates_left C r).arcFromLeft_lower⟩

theorem rail_eq_chord_angles (hl : l.succ = i) (hr : r.castSucc = i) :
    let Δθ := leftChordAngle C r - rightChordAngle C l
    let Δφ := normalAngle C r - normalAngle C l
    C.rail i upper = (C.disk i).radius * (Δθ - Δφ) ∧
    C.rail i lower = (C.disk i).radius * (Δθ + Δφ) := by
  obtain ⟨ha, hb⟩ := entrance_arc_positions C hl
  obtain ⟨ha', hb'⟩ := exit_arc_positions C hr
  constructor
  · rw [DiskChain.rail, ← arcFromLeft_sub, ha', ha]
    ring
  · rw [DiskChain.rail, ← arcFromLeft_sub, hb', hb]
    ring

end DelaunayChains.SaturatedGates
