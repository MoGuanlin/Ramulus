module

public import DelaunayChains.SaturatedGates.OpeningRails
public import DelaunayChains.SaturatedGates.WedgeAngles

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {n : ℕ} (C : DiskChain n) (l : Fin n) (t : ℝ)

def slideDisk : Disk :=
  diskThrough (C.disk l.succ) (C.pos (.gate l upper))
    ((C.disk l.succ).center + t • C.normal l.castSucc.succ)

@[simp] theorem slideDisk_center :
    (slideDisk C l t).center = (C.disk l.succ).center + t • C.normal l.castSucc.succ := rfl

@[simp] theorem slideDisk_zero : slideDisk C l 0 = C.disk l.succ := by
  have ha := ((C.disk l.succ).mem_circle _).mp (C.gate_on l upper).2
  simp [slideDisk, diskThrough, ha, (C.disk l.succ).radius_pos]

theorem tendsto_slideDisk : DiskTendsto (slideDisk C l) (𝓝 0) (C.disk l.succ) := by
  have hc : Continuous (fun t : ℝ => (C.disk l.succ).center + t • C.normal l.castSucc.succ) := by
    fun_prop
  exact (diskThrough_spec (C.gate_on l upper).2 (by simpa using hc.tendsto 0)).1

theorem slideDisk_coordinates :
    GateCoordinates C l (slideDisk C l t)
      ((C.disk l.succ).radius * Real.cos (rightChordAngle C l) + t) := by
  have hc : (slideDisk C l t).center = gateMidpoint C l +
      ((C.disk l.succ).radius * Real.cos (rightChordAngle C l) + t) • C.normal l.castSucc.succ := by
    have he := (gateCoordinates_right C l).center_angle
    rw [← gate_normal] at he
    rw [slideDisk_center, he, add_assoc, ← add_smul]
    rfl
  have hp : 0 < dist (C.pos (.gate l upper)) (slideDisk C l t).center := by
    rw [← sq_lt_sq₀ le_rfl dist_nonneg, zero_pow (by decide : 2 ≠ 0), hc, dist_gate_center_sq]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (gate_h_pos C l))
  apply gateCoordinates_of_center C l _ hc
  rw [Disk.mem_circle]
  exact (ite_eq_left hp).symm

theorem slideDisk_radius_sq :
    let r := (C.disk l.succ).radius
    let p := rightChordAngle C l
    (slideDisk C l t).radius ^ 2 = (r * Real.cos p + t) ^ 2 + (r * Real.sin p) ^ 2 := by
  rw [← (slideDisk_coordinates C l t).radius_sq, ← (gateCoordinates_right C l).sin_eq]
  rfl

theorem slideDisk_gate_on (s : Side) : C.pos (.gate l s) ∈ (slideDisk C l t).circle :=
  (slideDisk_coordinates C l t).on_circle s

theorem eventually_slide_entrance :
    ∀ᶠ t in 𝓝 0, ∀ s, circlePoint (C.disk l.castSucc) (slideDisk C l t) s =
      C.pos (.gate l s) := by
  have hL : DiskTendsto (fun _ : ℝ => C.disk l.castSucc) (𝓝 0) (C.disk l.castSucc) :=
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  refine eventually_all.mpr fun s => ?_
  have h := (gate_transverse C l).eventually_eq_circlePoint hL (tendsto_slideDisk C l) s
    (p := fun _ => C.pos (.gate l s)) (by rw [circlePoint_initial]; exact tendsto_const_nhds)
    (Eventually.of_forall fun t => ⟨(C.gate_on l s).1, slideDisk_gate_on C l t s⟩)
  exact h.symm

def slideAngle (j : Fin n) (t : ℝ) : ℝ :=
  centerAngle (slideDisk C l t).center (C.disk j.succ).center

variable {C l} {j : Fin n}

theorem slideAngle_zero (hl : l.succ = j.castSucc) : slideAngle C l j 0 = normalAngle C j := by
  rw [slideAngle, slideDisk_zero, hl, normalAngle]

theorem tendsto_slideAngle (hl : l.succ = j.castSucc) :
    Tendsto (slideAngle C l j) (𝓝 0) (𝓝 (normalAngle C j)) := by
  have hd := (tendsto_slideDisk C l).center
  rw [hl] at hd
  exact tendsto_centerAngle hd tendsto_const_nhds (C.centers j.castSucc_lt_succ)

namespace Wedge

variable (hw : Wedge C j.castSucc upper)
include hw

theorem eventually_slide_exit (hl : l.succ = j.castSucc) :
    let R := C.disk j.succ
    ∀ᶠ t in 𝓝 0, circlePoint (slideDisk C l t) R upper = C.pos (.gate j upper) ∧
      circlePoint (slideDisk C l t) R lower =
        rotateAt R.center (2 * (slideAngle C l j t - normalAngle C j)) (C.pos (.gate j lower)) := by
  have ha : C.pos (.gate l upper) = C.pos (.gate j upper) := by
    rw [← tag_gate, ← Fin.castSucc_succ, hl, hw.apex_eq, tag_gate]
  have hd := tendsto_slideDisk C l
  rw [hl] at hd
  have hr : DiskTendsto (fun _ : ℝ => C.disk j.succ) (𝓝 0) (C.disk j.succ) :=
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  have h := (gate_transverse C j).eventually_rotate_of_fixed_apex hd hr (.inr rfl)
    (Eventually.of_forall fun _ => .inr rfl) (by
      rw [circlePoint_initial]
      exact Eventually.of_forall fun t => ⟨ha ▸ slideDisk_gate_on C l t upper, (C.gate_on j upper).2⟩)
  rw [circlePoint_initial, circlePoint_initial] at h
  exact h

theorem eventually_slide_arcPos (hl : l.succ = j.castSucc) :
    let R := C.disk j.succ
    ∀ᶠ t in 𝓝 0, R.arcPos lower (circlePoint (slideDisk C l t) R lower) =
      R.arcPos lower (C.pos (.gate j lower)) + 2 * (slideAngle C l j t - normalAngle C j) := by
  have hs := entrance_mem_slitPlane C j.succ lower
  rw [Fin.castSucc_succ, tag_gate] at hs
  have ht := ((tendsto_slideAngle (C := C) hl).sub_const (normalAngle C j)).const_mul 2
  rw [sub_self, mul_zero] at ht
  filter_upwards [hw.eventually_slide_exit hl, ht.eventually (eventually_arcPos_rotate_lower hs)]
    with t he hp
  rw [he.2]
  exact hp

end Wedge
end DelaunayChains.SaturatedGates
