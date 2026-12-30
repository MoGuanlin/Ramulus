module

public import DelaunayStretch.Criticality.SlidePositivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder Real Set Side Wedge

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

structure OppositeTies : Prop where
  left : C.rail j.castSucc upper = 0
  right : C.rail j.succ lower = 0

theorem OppositeTies.reverse {C : DiskChain n} {j : Fin n} (h : C.OppositeTies j) :
    (C.symmetry .reverse).OppositeTies j.rev := by
  constructor
  · simpa only [Symmetry.reverse_index, Fin.rev_succ, opposite_lower] using
      (C.symmetry_rail_index .reverse _ lower).trans h.right
  · simpa only [Symmetry.reverse_index, Fin.rev_castSucc, opposite_upper] using
      (C.symmetry_rail_index .reverse _ upper).trans h.left

theorem reverse_gate_pos (d : Side) :
    (C.symmetry .reverse).pos (.gate j.rev d) =
      C.symmetryMap .reverse (C.pos (.gate j d.opposite)) := by
  rw [C.symmetry_pos, Symmetry.tagPerm_gate, Symmetry.reverse_index, Fin.rev_rev]

theorem reverse_gate_length :
    (C.symmetry .reverse).g j.rev.castSucc.succ = C.g j.castSucc.succ := by
  rw [C.symmetry_g, Symmetry.index_gate, Symmetry.reverse_index, Fin.rev_rev]

theorem reverse_exterior_length :
    (C.symmetry .reverse).g j.rev.castSucc.castSucc = C.g j.succ.succ := by
  rw [C.symmetry_g, Symmetry.reverse_index, Fin.rev_castSucc, Fin.rev_castSucc, Fin.rev_rev]

theorem reverse_opening :
    (C.symmetry .reverse).meanRailAngle j.rev.castSucc = C.meanRailAngle j.succ := by
  rw [C.symmetry_meanRailAngle, Symmetry.reverse_index, Fin.rev_castSucc, Fin.rev_rev]

theorem reverse_normal :
    (C.symmetry .reverse).normal j.rev.castSucc.succ = C.normal j.castSucc.succ := by
  rw [← chordNormal_gate, ← chordNormal_gate, C.reverse_gate_pos, C.reverse_gate_pos,
    opposite_upper, opposite_lower, chordNormal, chordNormal, AffineIsometryEquiv.dist_map,
    dist_comm, C.symmetryMap_reverse_apply, C.symmetryMap_reverse_apply, sub_sub_sub_cancel_left]

theorem reverse_normalAngle :
    (C.symmetry .reverse).normalAngle j.rev = C.normalAngle j := by
  rw [normalAngle, C.reverse_normal, normalAngle]

theorem reverse_gateOffset (p : Pt) :
    (C.symmetry .reverse).gateOffset j.rev (C.symmetryMap .reverse p) =
      -C.gateOffset j p := by
  rw [gateOffset_apply, C.reverse_normal, C.symmetry_contact, Symmetry.index_gate,
    Symmetry.reverse_index, Fin.rev_rev, C.symmetryMap_reverse_apply, C.symmetryMap_reverse_apply,
    sub_sub_sub_cancel_left, ← neg_sub p, inner_neg_right, gateOffset_apply]

theorem reverse_chordAngle (i : Fin (n + 1)) :
    (C.symmetry .reverse).chordAngle j.rev i = π - C.chordAngle j i.rev := by
  rw [chordAngle, C.symmetry_disk, Symmetry.reverse_index, Disk.map, C.reverse_gateOffset,
    neg_div, arccos_neg, chordAngle]

theorem reverse_exit_angle :
    (C.symmetry .reverse).thetaOut j.rev.castSucc = π - C.chordAngle j j.succ := by
  rw [thetaOut_castSucc, C.reverse_chordAngle, Fin.rev_castSucc, Fin.rev_rev]

def gateDelta : ℝ := C.chordAngle j j.castSucc - C.chordAngle j j.succ

theorem gateDelta_mem : C.gateDelta j ∈ Ioo 0 π := C.chordAngle_sub_mem j

theorem reverse_gateDelta : (C.symmetry .reverse).gateDelta j.rev = C.gateDelta j := by
  rw [gateDelta, C.reverse_chordAngle, C.reverse_chordAngle, Fin.rev_castSucc, Fin.rev_succ,
    Fin.rev_rev, sub_sub_sub_cancel_left, gateDelta]

theorem gateDelta_eq_exit_angles :
    C.gateDelta j = C.thetaOut j.castSucc + (C.symmetry .reverse).thetaOut j.rev.castSucc - π := by
  rw [gateDelta, thetaOut_castSucc, C.reverse_exit_angle]
  ring

namespace OppositeTies

variable {C : DiskChain n} {j : Fin n} (h : C.OppositeTies j)
include h

theorem exterior_directions :
    C.phiIn j.castSucc = C.normalAngle j - C.meanRailAngle j.castSucc ∧
    C.phiOut j.succ = C.normalAngle j - C.meanRailAngle j.succ := by
  rw [(C.upper_rail_eq_zero_iff _).mp h.left, (C.lower_rail_eq_zero_iff _).mp h.right,
    phiOut_castSucc, phiIn_succ, sub_sub_cancel, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

theorem tips :
    C.pos (tag j.castSucc.castSucc upper) = C.pos (.gate j upper) ∧
    C.pos (tag j.succ.succ lower) = C.pos (.gate j lower) := by
  have hl := (C.rail_eq_zero_iff _ _).mp h.left
  have hr := (C.rail_eq_zero_iff _ _).mp h.right
  rw [tag_gate] at hl
  rw [Fin.castSucc_succ, tag_gate] at hr
  exact ⟨hl, hr.symm⟩

end OppositeTies

def tipVector : Pt :=
  (C.g j.castSucc.succ)⁻¹ • (C.pos (.gate j upper) - C.pos .source)

theorem reverse_tipVector :
    (C.symmetry .reverse).tipVector j.rev =
      (C.g j.castSucc.succ)⁻¹ • (C.pos .sink - C.pos (.gate j lower)) := by
  rw [tipVector, C.reverse_gate_length, C.reverse_gate_pos, opposite_upper, C.symmetry_source,
    C.symmetryMap_reverse_apply, sub_right_comm, add_sub_cancel_left]

theorem x_tipVector :
    x (C.tipVector j) = (x (C.pos (.gate j upper)) - x (C.pos .source)) / C.g j.castSucc.succ := by
  rw [div_eq_inv_mul]
  rfl

theorem y_tipVector :
    y (C.tipVector j) = y (C.pos (.gate j upper)) / C.g j.castSucc.succ := by
  change (C.g j.castSucc.succ)⁻¹ * (y (C.pos (.gate j upper)) - y (C.pos .source)) = _
  rw [C.source_axis, sub_zero, div_eq_inv_mul]

theorem y_tipVector_pos : 0 < y (C.tipVector j) := by
  rw [C.y_tipVector]
  exact div_pos (C.straddle j).1 (C.g_pos j)

theorem gate_chord_unit :
    (C.g j.castSucc.succ)⁻¹ • (C.pos (.gate j lower) - C.pos (.gate j upper)) =
      upper.chordDir (C.normalAngle j) := by
  rw [← opposite_upper, C.gate_chord j upper, inv_smul_smul₀ (C.g_pos j).ne']

theorem tipVector_displacement :
    C.tipVector j + upper.chordDir (C.normalAngle j) + (C.symmetry .reverse).tipVector j.rev =
      !₂[C.L / C.g j.castSucc.succ, 0] := by
  rw [C.reverse_tipVector, tipVector, ← C.gate_chord_unit, ← smul_add, ← smul_add,
    sub_add_sub_cancel', sub_add_sub_cancel']
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change (C.g j.castSucc.succ)⁻¹ * (x (C.pos .sink) - x (C.pos .source)) =
      C.L / C.g j.castSucc.succ
    rw [C.L_eq, div_eq_inv_mul]
  · change (C.g j.castSucc.succ)⁻¹ * (y (C.pos .sink) - y (C.pos .source)) = 0
    rw [C.sink_axis, C.source_axis, sub_zero, mul_zero]

theorem tipVector_heights :
    let H₁ := y (C.tipVector j)
    let H₂ := y ((C.symmetry .reverse).tipVector j.rev)
    0 < H₁ ∧ 0 < H₂ ∧ H₁ + H₂ = cos (C.normalAngle j) := by
  refine ⟨C.y_tipVector_pos j, (C.symmetry .reverse).y_tipVector_pos j.rev, ?_⟩
  have h := congrArg y (C.tipVector_displacement j)
  change y (C.tipVector j) + -cos (C.normalAngle j) +
    y ((C.symmetry .reverse).tipVector j.rev) = 0 at h
  rwa [add_right_comm, ← sub_eq_add_neg, sub_eq_zero] at h

theorem L_div_g_eq :
    C.L / C.g j.castSucc.succ =
      x (C.tipVector j) + x ((C.symmetry .reverse).tipVector j.rev) + sin (C.normalAngle j) := by
  have h := congrArg x (C.tipVector_displacement j)
  change x (C.tipVector j) + sin (C.normalAngle j) +
    x ((C.symmetry .reverse).tipVector j.rev) = C.L / C.g j.castSucc.succ at h
  exact h.symm.trans (add_right_comm _ _ _)

end DelaunayStretch.DiskChain
