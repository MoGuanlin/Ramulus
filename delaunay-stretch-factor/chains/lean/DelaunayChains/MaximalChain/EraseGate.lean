module

public import DelaunayChains.MaximalChain.EqualCenters

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n : ℕ} (j : Fin (n + 1))

def skipGate : Tag n → Tag (n + 1)
  | .source => .source
  | .gate k s => .gate (j.succAbove k) s
  | .sink => .sink

theorem skipGate_tag (k : Fin (n + 2)) (s : Side) :
    skipGate j (tag k s) = tag (j.castSucc.succ.succAbove k) s := by
  cases k using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero, tag_zero, tag_zero]; rfl
  | succ k =>
    cases k using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last, Fin.succ_castSucc,
        Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _), tag_last]
      rfl
    | cast k =>
      rw [tag_gate, Fin.succ_succAbove_succ, Fin.castSucc_succAbove_castSucc, tag_gate]
      rfl

theorem skipGate_entry (i : Fin (n + 1)) (s : Side) :
    skipGate j (tag i.castSucc s) = tag (j.succ.succAbove i).castSucc s := by
  rw [skipGate_tag, Fin.succ_castSucc, Fin.castSucc_succAbove_castSucc]

theorem skipGate_exit (i : Fin (n + 1)) (s : Side) :
    skipGate j (tag i.succ s) = tag (j.castSucc.succAbove i).succ s := by
  rw [skipGate_tag, Fin.succ_succAbove_succ]

theorem skipDisk_eq {i : Fin (n + 1)} (hi : i ≠ j) :
    j.castSucc.succAbove i = j.succ.succAbove i := by
  rcases lt_or_gt_of_ne hi with h | h
  · rw [Fin.succAbove_castSucc_of_lt _ _ h, Fin.succAbove_succ_of_le _ _ h.le]
  · rw [Fin.succAbove_castSucc_of_le _ _ h.le, Fin.succAbove_succ_of_lt _ _ h]

variable (D : GateData (n + 1)) {O : Fin (n + 2) → Disk}

def GateData.eraseGate : GateData n where
  pos := D.pos ∘ skipGate j
  contact := D.contact ∘ j.castSucc.succ.succAbove
  leftX := D.leftX ∘ j.succ.succAbove
  rightX := D.rightX ∘ j.succ.succAbove

theorem GateData.eraseGate_rail (O : Fin (n + 2) → Disk) {i : Fin (n + 1)} (hi : i ≠ j)
    (s : Side) :
    (D.eraseGate j).rail (O ∘ j.succ.succAbove) i s = D.rail O (j.succ.succAbove i) s := by
  simp only [rail, eraseGate, Function.comp_apply, skipGate_entry, skipGate_exit, skipDisk_eq j hi]

theorem GateData.eraseGate_rail_add (he : O j.castSucc = O j.succ) (s : Side) :
    (D.eraseGate j).rail (O ∘ j.succ.succAbove) j s =
      D.rail O j.castSucc s + D.rail O j.succ s := by
  rw [D.rail_add_of_disk_eq j he, rail_eq_sub]
  simp only [eraseGate, Function.comp_apply, skipGate_entry, skipGate_exit,
    Fin.succAbove_succ_self, Fin.succAbove_castSucc_self]

namespace IsWeakChain

variable {D} (h : IsWeakChain D O)
include h

theorem eraseGate (hlast : O (j.succ.succAbove (Fin.last n)) = O (Fin.last (n + 1)))
    (hon : ∀ s, D.pos (tag j.succ.succ s) ∈ (O j.castSucc).circle)
    (hord : ∀ s, (O j.castSucc).arcPos s (D.pos (tag j.castSucc.castSucc s)) ≤
      (O j.castSucc).arcPos s (D.pos (tag j.succ.succ s))) :
    IsWeakChain (D.eraseGate j) (O ∘ j.succ.succAbove) where
  source := h.source
  sink := h.sink
  start := by
    change D.contact (j.castSucc.succ.succAbove 0) = D.pos .source
    rw [Fin.succ_succAbove_zero, h.start]
  finish := by
    change D.contact (j.castSucc.succ.succAbove (Fin.last (n + 1))) = D.pos .sink
    rw [Fin.succ_castSucc, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _), h.finish]
  axis _ := h.axis _
  gateX_interior k := by
    simpa only [GateData.gateX, GateData.eraseGate, Function.comp_apply,
      Fin.succ_succAbove_succ, Fin.castSucc_succAbove_castSucc] using
      h.gateX_interior (j.succAbove k)
  straddle k := h.straddle (j.succAbove k)
  contact_mem k := by
    simp only [GateData.eraseGate, Function.comp_apply, skipGate, Fin.succ_succAbove_succ,
      Fin.castSucc_succAbove_castSucc]
    exact h.contact_mem _
  centers := h.centers.comp (Fin.strictMono_succAbove _).monotone
  contacts := h.contacts.comp (Fin.strictMono_succAbove _).monotone
  axis_mono := ⟨h.axis_mono.1.comp (Fin.strictMono_succAbove _).monotone,
    h.axis_mono.2.comp (Fin.strictMono_succAbove _).monotone⟩
  axis_width _ := h.axis_width _
  axis_ends _ := h.axis_ends _
  terminal_ends := by
    rw [Function.comp_apply, Function.comp_apply, Fin.succ_succAbove_zero, hlast]
    exact h.terminal_ends
  entrance_on i s := by
    simp only [GateData.eraseGate, Function.comp_apply, skipGate_entry]
    exact h.entrance_on _ _
  exit_on i s := by
    simp only [GateData.eraseGate, Function.comp_apply, skipGate_exit]
    by_cases hi : i = j
    · rw [hi, Fin.succAbove_succ_self, Fin.succAbove_castSucc_self]
      exact hon s
    · rw [skipDisk_eq j hi]
      exact h.exit_on _ _
  ordered i s := by
    simp only [GateData.eraseGate, Function.comp_apply, skipGate_entry, skipGate_exit]
    by_cases hi : i = j
    · rw [hi, Fin.succAbove_succ_self, Fin.succAbove_castSucc_self]
      exact hord s
    · rw [skipDisk_eq j hi]
      exact h.ordered _ _

theorem merge (he : O j.castSucc = O j.succ) :
    IsWeakChain (D.eraseGate j) (O ∘ j.succ.succAbove) := by
  refine h.eraseGate j ?_ ?_ (h.ordered_join j he)
  · by_cases hj : Fin.last n = j
    · subst j
      rw [Fin.succAbove_succ_self]
      exact he
    · rw [← skipDisk_eq j hj, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)]
  · rw [he]
    exact h.exit_on j.succ

end IsWeakChain
end DelaunayChains.MaximalChain
