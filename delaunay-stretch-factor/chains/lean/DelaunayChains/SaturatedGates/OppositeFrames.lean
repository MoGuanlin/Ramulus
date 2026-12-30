module

public import DelaunayChains.SaturatedGates.ArcTriangle
public import DelaunayChains.SaturatedGates.WedgeAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side
open scoped Real

variable {n : ℕ} {C : DiskChain n} {i : Fin (n + 1)} {l j r : Fin n}

section LowerApex

variable (hw : Wedge C i lower)
include hw

theorem Wedge.lower_chordAngle_sub_eq (hl : l.succ = i) (hr : r.castSucc = i) :
    leftChordAngle C r - rightChordAngle C l = normalAngle C l - normalAngle C r := by
  have ha := (entrance_arc_positions C hl).2
  rw [hw.apex_eq, (exit_arc_positions C hr).2] at ha
  linarith only [ha]

theorem Wedge.upper_rail_eq_normalAngle_sub (hl : l.succ = i) (hr : r.castSucc = i) :
    C.rail i upper = 2 * (C.disk i).radius * (normalAngle C l - normalAngle C r) := by
  rw [(rail_eq_chord_angles C hl hr).1, hw.lower_chordAngle_sub_eq hl hr]
  ring

theorem Wedge.lower_angle_eq_normalAngle_sub (hl : l.succ = i) (hr : r.castSucc = i) :
    wedgeAngle C i lower = normalAngle C l - normalAngle C r := by
  apply mul_left_cancel₀ (mul_pos two_pos (C.disk i).radius_pos).ne'
  exact hw.opposite_rail_eq_angle.symm.trans (hw.upper_rail_eq_normalAngle_sub hl hr)

end LowerApex

theorem gate_up_ray (C : DiskChain n) (j : Fin n) :
    complexCoord (C.pos (.gate j upper) - C.pos (.gate j lower)) =
      (C.g j.castSucc.succ : ℂ) * Circle.exp (normalAngle C j + π / 2) := by
  obtain ⟨ha, hb⟩ := gate_endpoints C j
  rw [ha, hb, sub_eq_add_neg (gateMidpoint C j), add_sub_add_left_eq_sub,
    sub_neg_eq_add, ← add_smul, DiskChain.h, add_halves, map_smul,
    complexCoord_unitDirection, Complex.real_smul]

theorem gate_down_ray (C : DiskChain n) (j : Fin n) :
    complexCoord (C.pos (.gate j lower) - C.pos (.gate j upper)) =
      (C.g j.castSucc.succ : ℂ) * Circle.exp (normalAngle C j - π / 2) := by
  rw [← neg_sub, map_neg, gate_up_ray,
    show normalAngle C j + π / 2 = normalAngle C j - π / 2 + π by ring,
    Circle.exp_add, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I,
    mul_neg_one, mul_neg, neg_neg]

namespace Wedge

def leftTriangle (hw : Wedge C j.castSucc upper) : ArcTriangle where
  w := C.g j.castSucc.succ
  b := C.g j.castSucc.castSucc
  ω := wedgeAngle C j.castSucc upper
  w_pos := C.g_pos j
  b_pos := by
    obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hw.internal.1
    rw [← hl, Fin.castSucc_succ]
    exact C.g_pos l
  ω_mem := hw.angle_mem

def rightTriangle (hw : Wedge C j.succ lower) : ArcTriangle where
  w := C.g j.castSucc.succ
  b := C.g j.succ.succ
  ω := wedgeAngle C j.succ lower
  w_pos := C.g_pos j
  b_pos := by
    obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.mpr hw.internal.2
    rw [← hr]
    exact C.g_pos r
  ω_mem := hw.angle_mem

theorem left_turn (hw : Wedge C j.castSucc upper) (hl : l.succ = j.castSucc) :
    hw.leftTriangle.ω = normalAngle C j - normalAngle C l ∧
    hw.leftTriangle.ω = leftChordAngle C j - rightChordAngle C l ∧
    C.rail j.castSucc lower = 2 * (C.disk j.castSucc).radius * hw.leftTriangle.ω := by
  have he := hw.angle_eq_normalAngle_sub hl rfl
  exact ⟨he, he.trans (hw.chordAngle_sub_eq hl rfl).symm, hw.opposite_rail_eq_angle⟩

theorem right_turn (hw : Wedge C j.succ lower) (hr : r.castSucc = j.succ) :
    hw.rightTriangle.ω = normalAngle C j - normalAngle C r ∧
    hw.rightTriangle.ω = leftChordAngle C r - rightChordAngle C j ∧
    C.rail j.succ upper = 2 * (C.disk j.succ).radius * hw.rightTriangle.ω := by
  have he := hw.lower_angle_eq_normalAngle_sub rfl hr
  exact ⟨he, he.trans (hw.lower_chordAngle_sub_eq rfl hr).symm, hw.opposite_rail_eq_angle⟩

theorem left_frame (hw : Wedge C j.castSucc upper) :
    let A := C.pos (.gate j upper)
    let B := C.pos (.gate j lower)
    dist A B = hw.leftTriangle.w ∧
      wedgeCoord A B (C.pos (tag j.castSucc.castSucc lower)) = hw.leftTriangle.z := by
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hw.internal.1
  have hd : dist (C.pos (.gate j upper)) (C.pos (.gate j lower)) = hw.leftTriangle.w := by
    simp only [leftTriangle, DiskChain.g, tag_gate]
  refine ⟨hd, hw.leftTriangle.coord_of_rays (φ := normalAngle C j - π / 2) hd
    (gate_down_ray C j) ?_⟩
  have ha := hw.apex_eq
  rw [tag_gate] at ha
  rw [← ha, (hw.left_turn hl).1,
    show normalAngle C j - π / 2 - (normalAngle C j - normalAngle C l) =
      normalAngle C l - π / 2 by ring]
  change complexCoord (_ - _) = (C.g j.castSucc.castSucc : ℂ) * _
  rw [← hl, Fin.castSucc_succ, tag_gate, tag_gate]
  exact gate_down_ray C l

theorem right_frame (hw : Wedge C j.succ lower) :
    let A := C.pos (.gate j upper)
    let B := C.pos (.gate j lower)
    dist B A = hw.rightTriangle.w ∧
      wedgeCoord B A (C.pos (tag j.succ.succ upper)) = hw.rightTriangle.z := by
  obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.mpr hw.internal.2
  have hd : dist (C.pos (.gate j lower)) (C.pos (.gate j upper)) = hw.rightTriangle.w := by
    rw [dist_comm]
    simp only [rightTriangle, DiskChain.g, tag_gate]
  refine ⟨hd, hw.rightTriangle.coord_of_rays (φ := normalAngle C j + π / 2) hd
    (gate_up_ray C j) ?_⟩
  have hb := hw.apex_eq
  rw [Fin.castSucc_succ, tag_gate] at hb
  rw [hb, (hw.right_turn hr).1,
    show normalAngle C j + π / 2 - (normalAngle C j - normalAngle C r) =
      normalAngle C r + π / 2 by ring]
  change complexCoord (_ - _) = (C.g j.succ.succ : ℂ) * _
  rw [← hr, tag_gate, tag_gate]
  exact gate_up_ray C r

theorem eventually_oppositeLeftArc (hw : Wedge C j.castSucc upper) :
    oppositeLeftArc C j =ᶠ[𝓝 (1, 1)] fun m => hw.leftTriangle.movingArc m.1 :=
  (hw.leftTriangle.eventually_wedgeArcLength hw.left_frame.1 hw.left_frame.2).comp_tendsto
    (continuous_fst.tendsto ((1, 1) : ℂ × ℂ))

theorem eventually_oppositeRightArc (hw : Wedge C j.succ lower) :
    oppositeRightArc C j =ᶠ[𝓝 (1, 1)] fun m => hw.rightTriangle.movingArc m.2 :=
  (hw.rightTriangle.eventually_wedgeArcLength hw.right_frame.1 hw.right_frame.2).comp_tendsto
    (continuous_snd.tendsto ((1, 1) : ℂ × ℂ))

end Wedge
end DelaunayChains.SaturatedGates
