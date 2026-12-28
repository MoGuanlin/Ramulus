module

public import DelaunayStretch.Criticality.CoincidentContacts

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain.WeakChain
open Ladder Side

variable {n : ℕ}

theorem contact_eq_of_rails_zero (W : WeakChain n) {i : Fin (n + 1)}
    (hz : ∀ s, W.rail i s = 0) : W.contact i.castSucc = W.contact i.succ := by
  have hp (s : Side) := (W.rail_eq_zero_iff i s).mp (hz s)
  simp only [contact, formalContact, hp]

variable (W : WeakChain (n + 1)) (j : Fin (n + 1)) (hz : ∀ s, W.rail j.succ s = 0)

include hz in
theorem pos_skipGate_exit (i : Fin (n + 1)) (s : Side) :
    W.pos (skipGate j (tag i.succ s)) = W.pos (tag (j.succ.succAbove i).succ s) := by
  rw [skipGate_exit]
  by_cases hi : i = j
  · rw [hi, Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, ← Fin.castSucc_succ]
    exact ((W.rail_eq_zero_iff j.succ s).mp (hz s)).symm
  · rw [succAbove_castSucc_eq_succAbove_succ hi]

def deleteDisk : WeakChain n where
  disk := W.disk ∘ j.succ.succAbove
  pos := W.pos ∘ skipGate j
  source := W.source
  sink := W.sink
  entrance_on i s := by
    simp only [Function.comp_apply, skipGate_entrance]
    exact W.entrance_on _ s
  exit_on i s := by
    simp only [Function.comp_apply, W.pos_skipGate_exit j hz]
    exact W.exit_on _ s
  straddle k := W.straddle (j.succAbove k)
  centers := W.centers.comp (Fin.strictMono_succAbove _).monotone
  contacts := by
    simp only [formalContact_skipGate]
    exact W.contacts.comp (strictMono_skipLevel j).monotone
  ordered i s := by
    simp only [Function.comp_apply, skipGate_entrance, W.pos_skipGate_exit j hz]
    exact W.ordered _ s

@[simp] theorem deleteDisk_disk (i : Fin (n + 1)) :
    (W.deleteDisk j hz).disk i = W.disk (j.succ.succAbove i) := rfl

@[simp] theorem deleteDisk_pos (a : Tag n) :
    (W.deleteDisk j hz).pos a = W.pos (skipGate j a) := rfl

@[simp] theorem deleteDisk_contact (k : Fin (n + 2)) :
    (W.deleteDisk j hz).contact k = W.contact (skipLevel j k) :=
  formalContact_skipGate W.pos j k

theorem deleteDisk_entrance (i : Fin (n + 1)) (s : Side) :
    (W.deleteDisk j hz).pos (tag i.castSucc s) = W.pos (tag (j.succ.succAbove i).castSucc s) := by
  rw [deleteDisk_pos, skipGate_entrance]

theorem deleteDisk_exit (i : Fin (n + 1)) (s : Side) :
    (W.deleteDisk j hz).pos (tag i.succ s) = W.pos (tag (j.succ.succAbove i).succ s) :=
  W.pos_skipGate_exit j hz i s

theorem deleteDisk_end_disks :
    (W.deleteDisk j hz).disk 0 = W.disk 0 ∧
      (W.deleteDisk j hz).disk (Fin.last n) = W.disk (Fin.last (n + 1)) := by
  obtain ⟨h₀, h₁⟩ := W.internal_of_contact_eq (W.contact_eq_of_rails_zero hz)
  rw [deleteDisk_disk, deleteDisk_disk, Fin.succAbove_ne_zero_zero h₀,
    Fin.succAbove_ne_last_last h₁]
  exact ⟨rfl, rfl⟩

theorem strictMono_centers_deleteDisk (hd : StrictMono fun i => x (W.disk i).center) :
    StrictMono fun i => x ((W.deleteDisk j hz).disk i).center :=
  hd.comp (Fin.strictMono_succAbove j.succ)

theorem range_deleteDisk_contact :
    Set.range (W.deleteDisk j hz).contact = Set.range W.contact := by
  ext p
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨skipLevel j k, (W.deleteDisk_contact j hz k).symm⟩
  · rintro ⟨l, rfl⟩
    by_cases hl : l = j.castSucc.succ
    · refine ⟨j.succ, ?_⟩
      rw [deleteDisk_contact, skipLevel_succ, Fin.succAbove_castSucc_self, hl,
        ← Fin.castSucc_succ, W.contact_eq_of_rails_zero hz]
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
    exact ⟨k, W.deleteDisk_contact j hz k⟩

theorem deleteDisk_rail (i : Fin (n + 1)) (s : Side) :
    (W.deleteDisk j hz).rail i s = W.rail (j.succ.succAbove i) s := by
  simp only [rail, formalRail, deleteDisk_disk, deleteDisk_entrance, deleteDisk_exit]

theorem deleteDisk_weight_rail (i : Fin (n + 1)) (s : Side) :
    (W.deleteDisk j hz).weight (.rail i s) = W.weight (.rail (j.succ.succAbove i) s) :=
  W.deleteDisk_rail j hz i s

theorem deleteDisk_railSum (s : Side) (k : Fin (n + 2)) :
    railSum (W.deleteDisk j hz).weight s k = railSum W.weight s (skipLevel j k) := by
  unfold railSum
  induction k using Fin.induction with
  | zero => rw [skipLevel_zero, Fin.partialSum_zero, Fin.partialSum_zero]
  | succ i ih =>
    rw [Fin.partialSum_succ, ih, skipLevel_castSucc, skipLevel_succ, deleteDisk_weight_rail]
    by_cases hi : i = j
    · subst i
      rw [Fin.succAbove_succ_self, Fin.succAbove_castSucc_self, Fin.partialSum_succ,
        Fin.castSucc_succ, Fin.partialSum_succ, weight_rail W j.succ, hz, add_zero]
    · rw [succAbove_castSucc_eq_succAbove_succ hi, Fin.partialSum_succ]

theorem sum_deleteDisk_rail (s : Side) :
    ∑ i, (W.deleteDisk j hz).rail i s = ∑ i, W.rail i s := by
  have h := W.deleteDisk_railSum j hz s (Fin.last (n + 1))
  rw [skipLevel_last, railSum_last, railSum_last] at h
  exact h

theorem walkCost_deleteDiskEdgeWalk (e : Edge n) :
    walkCost (cost W.weight) (mergeEdgeWalk j e) = (W.deleteDisk j hz).weight e := by
  cases e with
  | rung k => exact walkCost_step W.weight (.rung (j.succAbove k))
  | rail i s =>
    rw [deleteDisk_weight_rail]
    by_cases hi : i = j
    · rw [hi, walkCost_mergeEdgeWalk_rail, Fin.succAbove_succ_self,
        weight_rail W j.succ, hz, add_zero]
    · exact walkCost_mergeEdgeWalk_rail_of_ne j W.weight hi s

theorem exists_walk_of_deleteDisk {a b : Tag n} (p : (graph n).Walk (.inl a) (.inl b)) :
    ∃ q : (graph (n + 1)).Walk (.inl (skipGate j a)) (.inl (skipGate j b)),
      walkCost (cost W.weight) q ≤ walkCost (cost (W.deleteDisk j hz).weight) p :=
  exists_walk_of_edge_walks (W.deleteDisk j hz).weight_nonneg (skipGate j)
    (mergeEdgeWalk j) (fun e => (W.walkCost_deleteDiskEdgeWalk j hz e).le) p

theorem P_le_deleteDisk : W.P ≤ (W.deleteDisk j hz).P := by
  obtain ⟨p, hp⟩ := Ladder.exists_shortest _ (W.deleteDisk j hz).weight_nonneg
  obtain ⟨q, hq⟩ := W.exists_walk_of_deleteDisk j hz p.val
  exact (pathDist_le_walkCost _ (cost_nonneg _ W.weight_nonneg) q).trans (hq.trans_eq hp)

theorem exists_deleteDisk_of_not_strictMono_contacts
    (hd : StrictMono fun i => x (W.disk i).center) (hc : ¬ StrictMono fun k => x (W.contact k)) :
    ∃ (l : Fin (n + 1)) (h : ∀ s, W.rail l.succ s = 0),
      StrictMono (fun i => x ((W.deleteDisk l h).disk i).center) ∧
      Set.range (W.deleteDisk l h).contact = Set.range W.contact ∧ W.P ≤ (W.deleteDisk l h).P := by
  obtain ⟨l, _, h⟩ := W.exists_zero_rails_of_not_strictMono_contacts hd hc
  exact ⟨l, h, W.strictMono_centers_deleteDisk l h hd, W.range_deleteDisk_contact l h,
    W.P_le_deleteDisk l h⟩

end DelaunayStretch.DiskChain.WeakChain
