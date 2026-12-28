module

public import DelaunayStretch.Shape.GateInsertionRails
public import DelaunayStretch.UpperBound.SignedCircleCosts.Tilt
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Real Set Side SignedCircleCosts

variable {n m : ℕ} {C : DiskChain n} {i : Fin (n + 1)} {j : Fin n}
  {a b θ φ ψ : ℝ}

theorem SignedCircleCosts.GateAt.normalAngle_eq {O : Disk}
    (g : GateAt C j.castSucc.succ O θ φ) : C.normalAngle j = φ := by
  apply injOn_sin (abs_le.mp (C.normalAngle_spec j).1.le) (abs_le.mp g.forward.le)
  exact congrArg y ((C.normal_eq_angle j).symm.trans g.normal_eq)

theorem DiskChain.gateAt_chordAngle (C : DiskChain n) (j : Fin n)
    (hi : i = j.castSucc ∨ i = j.succ) :
    GateAt C j.castSucc.succ (C.disk i) (C.chordAngle j i) (C.normalAngle j) := by
  have ht (s : Side) : tip (C.disk i) (C.chordAngle j i) (C.normalAngle j) s =
      C.pos (tag j.castSucc.succ s) := by
    rw [tip_eq_arcPoint, tag_gate]
    cases s
    · exact (C.gate_eq_arcPoint j hi).1.symm
    · exact (C.gate_eq_arcPoint j hi).2.symm
  refine ⟨.proper (C.chordAngle_spec j hi).1 ?_, (C.normalAngle_spec j).1, ht⟩
  simpa only [Straddles, ht, tag_gate] using C.straddle j

theorem DiskChain.diskGates (C : DiskChain n) (i : Fin (n + 1)) :
    DiskGates C i (C.thetaIn i) (C.phiIn i) (C.thetaOut i) (C.phiOut i) := by
  constructor
  · cases i using Fin.cases with
    | zero => exact GateAt.source C
    | succ k =>
      rw [Fin.castSucc_succ, thetaIn_succ, phiIn_succ]
      exact C.gateAt_chordAngle k (Or.inr rfl)
  · cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, thetaOut_last, phiOut_last]
      exact GateAt.sink C
    | cast k =>
      rw [thetaOut_castSucc, phiOut_castSucc]
      exact C.gateAt_chordAngle k (Or.inl rfl)

namespace SignedCircleCosts

variable {k : Fin (n + 2)} {O : Disk}

private theorem Gate.of_height_radius {Q : Disk} (g : Gate O θ φ)
    (hy : y Q.center = y O.center) (hr : Q.radius = O.radius) : Gate Q θ φ := by
  rcases g with ⟨ha, hs⟩ | ⟨ha, hf, hs⟩
  · apply Gate.proper ha
    simpa only [Straddles, tip, y_chordPoint, halfWidth, hy, hr] using hs
  · refine .point ha hf ?_
    simpa only [visit, visitParam, y_chordPoint, halfWidth, hy, hr] using hs

theorem GateAt.reverse (g : GateAt C k O θ φ) :
    GateAt (C.symmetry .reverse) k.rev (O.map (C.symmetryMap .reverse)) (π - θ) φ := by
  refine ⟨g.gate.reverse.of_height_radius (C.y_symmetryMap .reverse O.center) rfl,
    g.forward, fun s => ?_⟩
  rw [C.symmetry_pos, Symmetry.tagPerm_tag, Symmetry.reverse_index, Fin.rev_rev, ← g.tips]
  cases s <;> refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [Disk.map, C.symmetryMap_reverse_apply, tip, chordPoint, halfWidth,
      cos_pi_sub, sin_pi_sub, x, y] <;> ring

theorem GateAt.reflect (g : GateAt C k O θ φ) :
    GateAt (C.symmetry .reflect) k (O.map (C.symmetryMap .reflect)) θ (-φ) := by
  refine ⟨g.gate.reflect.of_height_radius (C.y_symmetryMap .reflect O.center) rfl,
    by simpa only [abs_neg] using g.forward, fun s => ?_⟩
  rw [C.symmetry_pos, Symmetry.tagPerm_tag, Symmetry.reflect_index, ← g.tips]
  cases s <;> refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [Disk.map, C.symmetryMap_reflect_apply, tip, chordPoint, halfWidth, x, y] <;> ring

theorem DiskGates.reverse (g : DiskGates C i a φ b ψ) :
    DiskGates (C.symmetry .reverse) i.rev (π - b) ψ (π - a) φ := by
  constructor
  · simpa only [Fin.rev_succ, C.symmetry_disk, Symmetry.reverse_index, Fin.rev_rev] using
      g.exit.reverse
  · simpa only [Fin.rev_castSucc, C.symmetry_disk, Symmetry.reverse_index, Fin.rev_rev] using
      g.entrance.reverse

theorem DiskGates.reflect (g : DiskGates C i a φ b ψ) :
    DiskGates (C.symmetry .reflect) i a (-φ) b (-ψ) :=
  ⟨g.entrance.reflect, g.exit.reflect⟩

end SignedCircleCosts

namespace DiskChain.IsBudgetMaximizer

variable {marks : Finset (Fin (n + 1))} (h : C.IsBudgetMaximizer m marks)
  (gl : GateAt C j.castSucc.succ (C.disk j.castSucc) b ψ)
  (gr : GateAt C j.castSucc.succ (C.disk j.succ) a φ)
  (hl : π - b < π / 2) (hr : a < π / 2)
include h gl gr hl hr

theorem isLocalMaxOn_insertion :
    IsLocalMaxOn (fun ℓ => parallelRail (C.h j.castSucc.succ) ℓ / B_m m -
      insertionLength C.L φ ℓ) (Ici 0) 0 := by
  rw [← gr.normalAngle_eq]
  exact (insertion_max_iff C.L_pos (B_m_pos h.one_le_budget) h.P_eq).mpr
    (h.eventually_insertion_comparison gl gr hl hr)

theorem one_div_le_cos :
    1 / B_m m ≤ cos φ :=
  one_div_le_cos_of_insertion_max (half_pos (C.g_pos j)) C.L_pos
    (h.isLocalMaxOn_insertion gl gr hl hr)

end DiskChain.IsBudgetMaximizer

end DelaunayStretch
