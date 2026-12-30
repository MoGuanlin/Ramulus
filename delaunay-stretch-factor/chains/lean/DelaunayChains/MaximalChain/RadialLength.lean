module

public import DelaunayChains.MaximalChain.InscribedArc
public import DelaunayChains.MaximalChain.WedgeSwitch
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open EuclideanGeometry Ladder Side

theorem angle_radialPoint (F A B : Pt) {t : ℝ} (ht : 0 < t) :
    ∠ F A (radialPoint A B t) = ∠ F A B := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub, radialPoint, add_sub_cancel_left,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht, InnerProductGeometry.angle_normalize_right]

variable {n : ℕ}

def wedgeCoeff (C : DiskChain (n + 1)) (j : Fin n) : ℝ :=
  wedgeAngle C j / Real.sin (wedgeAngle C j)

theorem UpperWedge.coeff_pos {C : DiskChain (n + 1)} {j : Fin n} (h : UpperWedge C j) :
    0 < wedgeCoeff C j := by
  obtain ⟨hp, hπ⟩ := h.angle_sweep.1
  exact div_pos hp (Real.sin_pos_of_pos_of_lt_pi hp hπ)

namespace AdjacentWedges

def radialSum (C : DiskChain (n + 2)) (j : Fin n) (t : ℝ) : ℝ :=
  wedgeCoeff C j.castSucc * dist (radialPoint (A C j) (B C j) t) (leftB C j) +
  wedgeCoeff C j.succ * dist (radialPoint (A C j) (B C j) t) (rightB C j)

variable {C : DiskChain (n + 2)} {j : Fin n} (h : AdjacentWedges C j)
include h

theorem angles :
    wedgeAngle C j.castSucc = ∠ (leftB C j) (A C j) (B C j) ∧
    wedgeAngle C j.succ = ∠ (rightB C j) (A C j) (B C j) := by
  constructor
  · rw [wedgeAngle, h.left_tip]
    rfl
  · rw [wedgeAngle, EuclideanGeometry.angle_comm]
    rfl

theorem lowerSum_eq :
    lowerSum C j = wedgeCoeff C j.castSucc * dist (B C j) (leftB C j) +
      wedgeCoeff C j.succ * dist (B C j) (rightB C j) := by
  change C.rail j.castSucc.castSucc.succ lower + C.rail j.succ.castSucc.succ lower = _
  rw [h.left.lower_length, h.right.lower_length, wedgeCoeff, wedgeCoeff]
  unfold leftB B rightB
  rw [Fin.castSucc_succ j, dist_comm (C.pos (.gate j.castSucc.castSucc lower))]
  ring

theorem radialSum_start : radialSum C j ‖B C j - A C j‖ = lowerSum C j := by
  rw [radialSum, radialPoint_start, h.lowerSum_eq]

namespace RadialCompetitor

variable {h} {t : ℝ} {D : DiskChain (n + 2)} (hd : h.RadialCompetitor t D)
include hd

theorem labels :
    A D j = A C j ∧ B D j = radialPoint (A C j) (B C j) t ∧
      leftB D j = leftB C j ∧ rightB D j = rightB C j := by
  unfold A B leftB rightB
  rw [hd.pos, h.gate_upper, h.moving_lower, h.gate_eq t j.castSucc.castSucc_lt_succ.ne,
    h.gate_eq t j.succ.castSucc_lt_succ.ne']
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem angles :
    wedgeAngle D j.castSucc = wedgeAngle C j.castSucc ∧
      wedgeAngle D j.succ = wedgeAngle C j.succ := by
  obtain ⟨ha, hb, hl, hr⟩ := hd.labels
  rw [hd.wedges.angles.1, hd.wedges.angles.2, h.angles.1, h.angles.2, ha, hb, hl, hr,
    angle_radialPoint _ _ _ hd.parameter_pos, angle_radialPoint _ _ _ hd.parameter_pos]
  exact ⟨rfl, rfl⟩

theorem lowerSum_eq : lowerSum D j = radialSum C j t := by
  obtain ⟨_, hb, hl, hr⟩ := hd.labels
  simp only [hd.wedges.lowerSum_eq, hb, hl, hr, radialSum, wedgeCoeff, hd.angles.1, hd.angles.2]

end RadialCompetitor
end AdjacentWedges
end DelaunayChains.MaximalChain
