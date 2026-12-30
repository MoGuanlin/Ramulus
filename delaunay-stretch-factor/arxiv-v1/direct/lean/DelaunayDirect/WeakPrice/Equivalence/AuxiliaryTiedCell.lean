module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTiedPolygon
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Option.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set TerminalRefinement

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n) (j : Fin n)
  (h : D.exitAngle j + D.entryAngle j = π)

def tiedCell :
    AuxiliaryCell (D.d j.castSucc.castSucc) (D.d j.succ.succ) where
  n := D.tiedLast j
  size := le_trans (by decide : 3 ≤ 4) (D.tied_size j)
  center := (D.cell j.castSucc).center
  radius := (D.cell j.castSucc).radius
  radius_pos := (D.cell j.castSucc).radius_pos
  θ := D.tiedAngles j
  ordered := D.tiedAngles_ordered j h
  entry := D.tiedExitIndex j (D.cell j.castSucc).entry
  exit := D.tiedEntryIndex j (D.cell j.succ).exit
  entryAt := by
    let i := D.tiedExitIndex j (D.cell j.castSucc).entry
    change (D.d j.castSucc.castSucc).elim (D.tiedVertex j i = 0)
      (fun d => s(D.tiedVertex j i, D.tiedVertex j (i + 1)) = s(d.L, d.U))
    obtain ⟨he, he'⟩ := D.tiedExitIndex_endpoints j (D.cell j.castSucc).entry_ne_exit
    dsimp only [i]
    rw [he, he']
    exact (D.cell j.castSucc).entryAt
  exitAt := by
    let i := D.tiedEntryIndex j (D.cell j.succ).exit
    change (D.d j.succ.succ).elim (D.tiedVertex j i = 1)
      (fun d => s(D.tiedVertex j i, D.tiedVertex j (i + 1)) = s(d.L, d.U))
    obtain ⟨he, he'⟩ := D.tiedEntryIndex_endpoints j h (D.cell j.succ).entry_ne_exit.symm
    dsimp only [i]
    rw [he, he']
    exact (D.cell j.succ).exitAt
  lt := by
    rw [← D.atCut_castSucc, ← D.atCut_succ]
    exact (D.mark_lt j.castSucc).trans (D.mark_lt j.succ)

theorem tiedCell_entry :
    (D.tiedCell j h).entry = D.tiedExitIndex j (D.cell j.castSucc).entry := rfl

theorem tiedCell_exit :
    (D.tiedCell j h).exit = D.tiedEntryIndex j (D.cell j.succ).exit := rfl

theorem tiedCell_lowerStart :
    (D.tiedCell j h).lowerStart = D.tiedExitIndex j (D.cell j.castSucc).lowerStart := by
  dsimp only [AuxiliaryCell.lowerStart, tiedCell]
  rw [← Option.elim_comp (D.tiedExitIndex j),
    D.tiedExitIndex_add_one j (D.cell j.castSucc).entry_ne_exit]

theorem tiedCell_upperEnd :
    (D.tiedCell j h).upperEnd = D.tiedEntryIndex j (D.cell j.succ).upperEnd := by
  dsimp only [AuxiliaryCell.upperEnd, tiedCell]
  rw [← Option.elim_comp (D.tiedEntryIndex j),
    D.tiedEntryIndex_add_one j (D.cell j.succ).entry_ne_exit.symm]

theorem oppositeAngle_tiedCell_entry :
    oppositeAngle (D.tiedCell j h).θ (D.tiedCell j h).entry =
      oppositeAngle (D.cell j.castSucc).θ (D.cell j.castSucc).entry :=
  D.oppositeAngle_tiedExitIndex j (D.cell j.castSucc).entry_ne_exit

theorem oppositeAngle_tiedCell_exit :
    oppositeAngle (D.tiedCell j h).θ (D.tiedCell j h).exit =
      oppositeAngle (D.cell j.succ).θ (D.cell j.succ).exit :=
  D.oppositeAngle_tiedEntryIndex j h (D.cell j.succ).entry_ne_exit.symm

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
