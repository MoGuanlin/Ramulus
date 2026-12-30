module

public import DelaunayChains.SaturatedGates.InscribedArc
public import DelaunayChains.SaturatedGates.RadialCompetitor

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side

variable {n : ℕ}

def radialLowerSum (C : DiskChain n) (j : Fin n) (t : ℝ) : ℝ :=
  arcFactor (wedgeAngle C j.castSucc upper) *
      dist (radialEnd C j t) (C.pos (tag j.castSucc.castSucc lower)) +
    arcFactor (wedgeAngle C j.succ upper) *
      dist (radialEnd C j t) (C.pos (tag j.succ.succ lower))

variable {C A : DiskChain n} {j : Fin n} {t : ℝ}

theorem radialLowerSum_coefficients (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ upper) :
    0 < arcFactor (wedgeAngle C j.castSucc upper) ∧ 0 < arcFactor (wedgeAngle C j.succ upper) :=
  ⟨arcFactor_pos hl.angle_mem, arcFactor_pos hr.angle_mem⟩

theorem radialLowerSum_initial (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ upper) :
    radialLowerSum C j (C.g j.castSucc.succ) = C.rail j.castSucc lower + C.rail j.succ lower := by
  have h₁ := hl.opposite_rail
  have h₂ := hr.opposite_rail
  simp only [opposite, Fin.castSucc_succ, tag_gate] at h₁ h₂
  rw [radialLowerSum, radialEnd_initial, h₁, h₂, dist_comm (C.pos (tag j.castSucc.castSucc lower))]

namespace RadialCompetitor

variable (h : RadialCompetitor C j t A)
include h

theorem outer_lower :
    A.pos (tag j.castSucc.castSucc lower) = C.pos (tag j.castSucc.castSucc lower) ∧
      A.pos (tag j.succ.succ lower) = C.pos (tag j.succ.succ lower) :=
  ⟨h.pos_of_ne j.castSucc.castSucc_lt_succ.ne lower,
    h.pos_of_ne ((Fin.succ_injective _).ne j.castSucc_lt_succ.ne') lower⟩

theorem angles :
    wedgeAngle A j.castSucc upper = wedgeAngle C j.castSucc upper ∧
      wedgeAngle A j.succ upper = wedgeAngle C j.succ upper := by
  have hd := C.g_pos j
  rw [DiskChain.g, tag_gate, tag_gate] at hd
  have hs := div_pos h.positive hd
  have he := (radialPoint_sub (C.pos (.gate j upper)) (C.pos (.gate j lower)) t).symm
  constructor
  · simp only [wedgeAngle, opposite, h.wedges.1.apex_eq, h.left.apex_eq, tag_gate,
      h.outer_lower.1, h.middle.1, h.middle.2]
    exact EuclideanGeometry.angle_smul_right_of_pos _ hs he
  · simp only [wedgeAngle, opposite, Fin.castSucc_succ, tag_gate, h.outer_lower.2,
      h.middle.1, h.middle.2]
    exact EuclideanGeometry.angle_smul_left_of_pos _ hs he

theorem lower_pair_eq :
    A.rail j.castSucc lower + A.rail j.succ lower = radialLowerSum C j t := by
  rw [← radialLowerSum_initial h.wedges.1 h.wedges.2, radialLowerSum, radialEnd_initial,
    h.angles.1, h.angles.2, h.middle.2, h.outer_lower.1, h.outer_lower.2]
  rfl

end RadialCompetitor

end DelaunayChains.SaturatedGates
