module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTiedArcs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import DelaunayDirect.UpperDirect.TerminalCyclicSeparation
import Mathlib.Analysis.Convex.Join
import Mathlib.Order.Fin.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Real Set TerminalRefinement BoundaryRun

variable {n : ℕ} (D : AuxiliaryDevelopment n) (j : Fin n)

def tiedLast : ℕ := (D.cell j.castSucc).n + (D.cell j.succ).n - 1

theorem tiedLast_add_one :
    D.tiedLast j + 1 = (D.cell j.castSucc).n + (D.cell j.succ).n := by
  have := (D.cell j.succ).size
  unfold tiedLast
  omega

theorem tied_size : 4 ≤ D.tiedLast j + 1 := by
  rw [D.tiedLast_add_one]
  have := (D.cell j.castSucc).size
  have := (D.cell j.succ).size
  omega

instance instNeZeroTiedLast : NeZero (D.tiedLast j) := by
  have := D.tied_size j
  exact NeZero.of_pos (by omega)

abbrev TiedVertex := Fin (D.tiedLast j + 1)
abbrev TiedStep := Fin (D.cell j.castSucc).n ⊕ Fin (D.cell j.succ).n

def tiedSideStart : D.TiedStep j ≃ D.TiedVertex j :=
  finSumFinEquiv.trans (finCongr (D.tiedLast_add_one j).symm)

@[simp] theorem tiedSideStart_exit_val (k : Fin (D.cell j.castSucc).n) :
    (D.tiedSideStart j (.inl k)).val = k.val := rfl

@[simp] theorem tiedSideStart_entry_val (k : Fin (D.cell j.succ).n) :
    (D.tiedSideStart j (.inr k)).val = (D.cell j.castSucc).n + k.val := rfl

@[simp] theorem tiedSideStart_zero : D.tiedSideStart j (.inl 0) = 0 := Fin.ext rfl

def tiedAngles (v : D.TiedVertex j) : ℝ :=
  Fin.append (fun k => D.exitArc j k.castSucc) (fun k => D.entryArc j k.castSucc)
    (v.cast (D.tiedLast_add_one j))

theorem tiedAngles_exit (k : Fin (D.cell j.castSucc).n) :
    D.tiedAngles j (D.tiedSideStart j (.inl k)) = D.exitArc j k.castSucc :=
  Fin.append_left _ _ k

theorem tiedAngles_entry (k : Fin (D.cell j.succ).n) :
    D.tiedAngles j (D.tiedSideStart j (.inr k)) = D.entryArc j k.castSucc :=
  Fin.append_right _ _ k

theorem tiedAngles_zero : D.tiedAngles j 0 = D.exitArc j 0 := by
  simpa only [D.tiedSideStart_zero, Fin.castSucc_zero] using D.tiedAngles_exit j 0

def tiedExitIndex (v : (D.cell j.castSucc).Vertex) : D.TiedVertex j :=
  Fin.snoc (α := fun _ => D.TiedVertex j)
    (fun k => D.tiedSideStart j (.inl k)) (D.tiedSideStart j (.inr 0))
    ((arcIndex (D.cell j.castSucc).exit).symm v)

def tiedEntryIndex (v : (D.cell j.succ).Vertex) : D.TiedVertex j :=
  Fin.snoc (α := fun _ => D.TiedVertex j)
    (fun k => D.tiedSideStart j (.inr k)) 0 ((arcIndex (D.cell j.succ).entry).symm v)

@[simp] theorem tiedExitIndex_arcSide (k : Fin (D.cell j.castSucc).n) :
    D.tiedExitIndex j (arcSide (D.cell j.castSucc).exit k) = D.tiedSideStart j (.inl k) := by
  rw [tiedExitIndex, arcSide, Equiv.symm_apply_apply, Fin.snoc_castSucc]

@[simp] theorem tiedEntryIndex_arcSide (k : Fin (D.cell j.succ).n) :
    D.tiedEntryIndex j (arcSide (D.cell j.succ).entry k) = D.tiedSideStart j (.inr k) := by
  rw [tiedEntryIndex, arcSide, Equiv.symm_apply_apply, Fin.snoc_castSucc]

@[simp] theorem tiedExitIndex_exit :
    D.tiedExitIndex j (D.cell j.castSucc).exit = D.tiedSideStart j (.inr 0) := by
  rw [tiedExitIndex, (arcIndex _).symm_apply_eq.mpr (arcIndex_last _).symm, Fin.snoc_last]

@[simp] theorem tiedEntryIndex_entry : D.tiedEntryIndex j (D.cell j.succ).entry = 0 := by
  rw [tiedEntryIndex, (arcIndex _).symm_apply_eq.mpr (arcIndex_last _).symm, Fin.snoc_last]

@[simp] theorem tiedExitIndex_exit_add_one :
    D.tiedExitIndex j ((D.cell j.castSucc).exit + 1) = 0 := by
  simpa only [arcSide, Fin.castSucc_zero, arcIndex_zero, D.tiedSideStart_zero] using
    D.tiedExitIndex_arcSide j 0

@[simp] theorem tiedEntryIndex_entry_add_one :
    D.tiedEntryIndex j ((D.cell j.succ).entry + 1) = D.tiedSideStart j (.inr 0) := by
  simpa only [arcSide, Fin.castSucc_zero, arcIndex_zero] using D.tiedEntryIndex_arcSide j 0

theorem tiedSideStart_exit_lt_last (k : Fin (D.cell j.castSucc).n) :
    D.tiedSideStart j (.inl k) < Fin.last _ := by
  rw [Fin.lt_def, D.tiedSideStart_exit_val, Fin.val_last]
  have := D.tiedLast_add_one j
  have := (D.cell j.succ).size
  omega

theorem tiedSideStart_entry_eq_last_iff (k : Fin (D.cell j.succ).n) :
    D.tiedSideStart j (.inr k) = Fin.last _ ↔ k.succ = Fin.last _ := by
  simp only [Fin.ext_iff, D.tiedSideStart_entry_val, Fin.val_succ, Fin.val_last]
  have := D.tiedLast_add_one j
  omega

theorem tiedExitIndex_step (k : Fin (D.cell j.castSucc).n) :
    D.tiedExitIndex j (arcIndex (D.cell j.castSucc).exit k.succ) =
      D.tiedSideStart j (.inl k) + 1 := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (D.tiedSideStart_exit_lt_last j k), D.tiedSideStart_exit_val]
  rcases Fin.eq_castSucc_or_eq_last k.succ with ⟨l, hl⟩ | hl
  · rw [hl, ← arcSide, D.tiedExitIndex_arcSide, D.tiedSideStart_exit_val]
    exact congrArg Fin.val hl.symm
  · rw [hl, arcIndex_last, D.tiedExitIndex_exit, D.tiedSideStart_entry_val, Fin.val_zero]
    exact congrArg Fin.val hl.symm

theorem tiedEntryIndex_step (k : Fin (D.cell j.succ).n) :
    D.tiedEntryIndex j (arcIndex (D.cell j.succ).entry k.succ) =
      D.tiedSideStart j (.inr k) + 1 := by
  rcases Fin.eq_castSucc_or_eq_last k.succ with ⟨l, hl⟩ | hl
  · have hne := (D.tiedSideStart_entry_eq_last_iff j k).not.mpr (hl.trans_ne l.castSucc_ne_last)
    rw [hl, ← arcSide, D.tiedEntryIndex_arcSide, Fin.ext_iff,
      Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hne), D.tiedSideStart_entry_val,
      D.tiedSideStart_entry_val]
    exact congrArg ((D.cell j.castSucc).n + ·) (congrArg Fin.val hl.symm)
  · rw [hl, arcIndex_last, D.tiedEntryIndex_entry,
      (D.tiedSideStart_entry_eq_last_iff j k).mpr hl, Fin.last_add_one]

theorem tiedExitIndex_add_one {v : (D.cell j.castSucc).Vertex}
    (hv : v ≠ (D.cell j.castSucc).exit) :
    D.tiedExitIndex j (v + 1) = D.tiedExitIndex j v + 1 := by
  obtain ⟨k, rfl, _⟩ := (existsUnique_arcSide_iff _ _).mpr hv
  rw [← arcIndex_succ, D.tiedExitIndex_step, D.tiedExitIndex_arcSide]

theorem tiedEntryIndex_add_one {v : (D.cell j.succ).Vertex}
    (hv : v ≠ (D.cell j.succ).entry) :
    D.tiedEntryIndex j (v + 1) = D.tiedEntryIndex j v + 1 := by
  obtain ⟨k, rfl, _⟩ := (existsUnique_arcSide_iff _ _).mpr hv
  rw [← arcIndex_succ, D.tiedEntryIndex_step, D.tiedEntryIndex_arcSide]

theorem tied_side_cases (i : D.TiedVertex j) :
    (∃ v, v ≠ (D.cell j.castSucc).exit ∧ D.tiedExitIndex j v = i) ∨
    (∃ v, v ≠ (D.cell j.succ).entry ∧ D.tiedEntryIndex j v = i) := by
  obtain ⟨k | k, rfl⟩ := (D.tiedSideStart j).surjective i
  · exact .inl ⟨_, arcSide_ne _ k, D.tiedExitIndex_arcSide j k⟩
  · exact .inr ⟨_, arcSide_ne _ k, D.tiedEntryIndex_arcSide j k⟩

theorem tiedAngles_exitArc (t : (D.cell j.castSucc).Vertex) :
    D.tiedAngles j (D.tiedExitIndex j (arcIndex (D.cell j.castSucc).exit t)) =
      D.exitArc j t := by
  rcases Fin.eq_castSucc_or_eq_last t with ⟨k, rfl⟩ | rfl
  · rw [← arcSide, D.tiedExitIndex_arcSide, D.tiedAngles_exit]
  · rw [arcIndex_last, D.tiedExitIndex_exit, D.tiedAngles_entry, Fin.castSucc_zero,
      D.entryArc_zero]

theorem tiedAngles_entryArc (h : D.exitAngle j + D.entryAngle j = π)
    (t : (D.cell j.succ).Vertex) :
    (if t = Fin.last _ then D.tiedAngles j 0 + 2 * π else
      D.tiedAngles j (D.tiedEntryIndex j (arcIndex (D.cell j.succ).entry t))) =
        D.entryArc j t := by
  rcases Fin.eq_castSucc_or_eq_last t with ⟨k, rfl⟩ | rfl
  · rw [ite_eq_right k.castSucc_ne_last, ← arcSide, D.tiedEntryIndex_arcSide,
      D.tiedAngles_entry]
  · rw [ite_eq_left rfl, D.tiedAngles_zero, (D.entryArc_last_eq_iff j).mpr h]

theorem gap_tiedExitIndex {v : (D.cell j.castSucc).Vertex} (hv : v ≠ (D.cell j.castSucc).exit) :
    gap (D.tiedAngles j) (D.tiedExitIndex j v) = gap (D.cell j.castSucc).θ v := by
  obtain ⟨k, rfl, _⟩ := (existsUnique_arcSide_iff _ _).mpr hv
  rw [D.tiedExitIndex_arcSide, gap, ite_eq_right (D.tiedSideStart_exit_lt_last j k).ne,
    ← D.tiedExitIndex_step, D.tiedAngles_exitArc, D.tiedAngles_exit, exitArc,
    AuxiliaryCell.arcLift_succ, add_sub_cancel_left]

theorem gap_tiedEntryIndex (h : D.exitAngle j + D.entryAngle j = π)
    {v : (D.cell j.succ).Vertex} (hv : v ≠ (D.cell j.succ).entry) :
    gap (D.tiedAngles j) (D.tiedEntryIndex j v) = gap (D.cell j.succ).θ v := by
  obtain ⟨k, rfl, _⟩ := (existsUnique_arcSide_iff _ _).mpr hv
  rw [D.tiedEntryIndex_arcSide, gap, if_congr (D.tiedSideStart_entry_eq_last_iff j k) rfl rfl,
    ← D.tiedEntryIndex_step, D.tiedAngles_entryArc j h, D.tiedAngles_entry, entryArc,
    AuxiliaryCell.arcLift_succ, add_sub_cancel_left]

theorem tiedAngles_ordered (h : D.exitAngle j + D.entryAngle j = π) :
    Ordered (D.tiedAngles j) := by
  have pos (i : D.TiedVertex j) : 0 < gap (D.tiedAngles j) i := by
    rcases D.tied_side_cases j i with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [D.gap_tiedExitIndex j hv]
      exact ((D.cell j.castSucc).ordered.gap_mem v).1
    · rw [D.gap_tiedEntryIndex j h hv]
      exact ((D.cell j.succ).ordered.gap_mem v).1
  refine ⟨Fin.strictMono_iff_lt_succ.mpr fun k => ?_, ?_⟩
  · simpa only [gap, ite_eq_right k.castSucc_ne_last, Fin.coeSucc_eq_succ, sub_pos] using
      pos k.castSucc
  · simpa only [gap, ↓reduceIte, sub_pos] using pos (Fin.last _)

theorem oppositeAngle_tiedExitIndex {v : (D.cell j.castSucc).Vertex}
    (hv : v ≠ (D.cell j.castSucc).exit) :
    oppositeAngle (D.tiedAngles j) (D.tiedExitIndex j v) =
      oppositeAngle (D.cell j.castSucc).θ v := by
  rw [oppositeAngle, D.gap_tiedExitIndex j hv, oppositeAngle]

theorem oppositeAngle_tiedEntryIndex (h : D.exitAngle j + D.entryAngle j = π)
    {v : (D.cell j.succ).Vertex} (hv : v ≠ (D.cell j.succ).entry) :
    oppositeAngle (D.tiedAngles j) (D.tiedEntryIndex j v) =
      oppositeAngle (D.cell j.succ).θ v := by
  rw [oppositeAngle, D.gap_tiedEntryIndex j h hv, oppositeAngle]

def tiedVertex (i : D.TiedVertex j) : ℂ :=
  circleMap (D.cell j.castSucc).center (D.cell j.castSucc).radius (D.tiedAngles j i)

@[simp] theorem tiedVertex_exitIndex (v : (D.cell j.castSucc).Vertex) :
    D.tiedVertex j (D.tiedExitIndex j v) = (D.cell j.castSucc).vertex v := by
  obtain ⟨t, rfl⟩ := (arcIndex (D.cell j.castSucc).exit).surjective v
  rw [tiedVertex, D.tiedAngles_exitArc, D.circleMap_exitArc]

theorem tiedVertex_entryIndex (h : D.exitAngle j + D.entryAngle j = π)
    (v : (D.cell j.succ).Vertex) :
    D.tiedVertex j (D.tiedEntryIndex j v) = (D.cell j.succ).vertex v := by
  by_cases hv : v = (D.cell j.succ).entry
  · rw [hv, D.tiedEntryIndex_entry, tiedVertex, D.tiedAngles_zero,
      (D.circleMap_exitArc_endpoints j).1, (D.entry_endpoints j).1]
  obtain ⟨k, rfl, _⟩ := (existsUnique_arcSide_iff _ _).mpr hv
  rw [D.tiedEntryIndex_arcSide, tiedVertex, D.tiedAngles_entry, D.circleMap_entryArc_of_tie j h]
  rfl

theorem tiedExitIndex_endpoints {v : (D.cell j.castSucc).Vertex}
    (hv : v ≠ (D.cell j.castSucc).exit) :
    D.tiedVertex j (D.tiedExitIndex j v) = (D.cell j.castSucc).vertex v ∧
    D.tiedVertex j (D.tiedExitIndex j v + 1) = (D.cell j.castSucc).vertex (v + 1) := by
  rw [← D.tiedExitIndex_add_one j hv]
  exact ⟨D.tiedVertex_exitIndex j v, D.tiedVertex_exitIndex j _⟩

theorem tiedEntryIndex_endpoints (h : D.exitAngle j + D.entryAngle j = π)
    {v : (D.cell j.succ).Vertex} (hv : v ≠ (D.cell j.succ).entry) :
    D.tiedVertex j (D.tiedEntryIndex j v) = (D.cell j.succ).vertex v ∧
    D.tiedVertex j (D.tiedEntryIndex j v + 1) = (D.cell j.succ).vertex (v + 1) := by
  rw [← D.tiedEntryIndex_add_one j hv]
  exact ⟨D.tiedVertex_entryIndex j h v, D.tiedVertex_entryIndex j h _⟩

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
