module

public import DelaunayStretch.Criticality.DeleteDisk

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain.WeakChain
open Ladder

variable {n m r : ℕ}

inductive DeletesTo : {n m : ℕ} → WeakChain n → WeakChain m → Prop where
  | refl {n : ℕ} (W : WeakChain n) : DeletesTo W W
  | step {n m : ℕ} {W : WeakChain (n + 1)} {V : WeakChain m} (j : Fin (n + 1))
      (hz : ∀ s, W.rail j.succ s = 0) (rest : DeletesTo (W.deleteDisk j hz) V) :
      DeletesTo W V

namespace DeletesTo

variable {W : WeakChain n} {V : WeakChain m} (h : W.DeletesTo V)

include h

theorem count_le : m ≤ n := by
  induction h with
  | refl => exact le_rfl
  | step _ _ _ ih => exact Nat.le_succ_of_le ih

theorem strictMono_centers (hd : StrictMono fun i => x (W.disk i).center) :
    StrictMono fun i => x (V.disk i).center := by
  induction h with
  | refl => exact hd
  | step j hz _ ih => exact ih (strictMono_centers_deleteDisk _ j hz hd)

theorem end_disks :
    V.disk 0 = W.disk 0 ∧ V.disk (Fin.last m) = W.disk (Fin.last n) := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step j hz _ ih =>
    obtain ⟨h₀, h₁⟩ := deleteDisk_end_disks _ j hz
    exact ⟨ih.1.trans h₀, ih.2.trans h₁⟩

theorem sum_rail (s : Side) : ∑ i, V.rail i s = ∑ i, W.rail i s := by
  induction h with
  | refl => rfl
  | step j hz _ ih => exact ih.trans (sum_deleteDisk_rail _ j hz s)

theorem exists_disk_embedding :
    ∃ d : Fin (m + 1) → Fin (n + 1), StrictMono d ∧ V.disk = W.disk ∘ d ∧
      (∀ i s, V.pos (tag i.castSucc s) = W.pos (tag (d i).castSucc s) ∧
        V.pos (tag i.succ s) = W.pos (tag (d i).succ s) ∧ V.rail i s = W.rail (d i) s) ∧
      ∀ i s, 0 < W.rail i s → i ∈ Set.range d := by
  induction h with
  | refl =>
    exact ⟨id, strictMono_id, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun i _ _ => ⟨i, rfl⟩⟩
  | @step n m W V j hz _ ih =>
    obtain ⟨d, hd, he, hp, hr⟩ := ih
    refine ⟨j.succ.succAbove ∘ d, (Fin.strictMono_succAbove _).comp hd, he, ?_, ?_⟩
    · intro i s
      obtain ⟨ha, hb, hl⟩ := hp i s
      exact ⟨ha.trans (W.deleteDisk_entrance j hz _ _), hb.trans (W.deleteDisk_exit j hz _ _),
        hl.trans (W.deleteDisk_rail j hz _ _)⟩
    · intro i s hi
      have hne : i ≠ j.succ := fun he => hi.ne' (he ▸ hz s)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      obtain ⟨l, rfl⟩ := hr k s (by rw [deleteDisk_rail]; exact hi)
      exact ⟨l, rfl⟩

theorem range_disk (hd : StrictMono fun i => x (W.disk i).center)
    (hc : StrictMono fun k => x (V.contact k)) :
    Set.range V.disk = W.disk '' {i | ∃ s, 0 < W.rail i s} := by
  obtain ⟨d, _, he, hp, hr⟩ := h.exists_disk_embedding
  rw [he, Set.range_comp]
  apply congrArg (Set.image W.disk)
  ext i
  constructor
  · rintro ⟨l, rfl⟩
    obtain ⟨s, hs⟩ := (V.strictMono_contacts_iff_pos_rail (h.strictMono_centers hd)).mp hc l
    exact ⟨s, hs.trans_eq (hp l s).2.2⟩
  · rintro ⟨s, hs⟩
    exact hr i s hs

end DeletesTo

structure DeletionLift (W : WeakChain n) (V : WeakChain m) where
  level : Fin (m + 2) → Fin (n + 2)
  strictMono_level : StrictMono level
  toTag : Tag m → Tag n
  injective : Function.Injective toTag
  source : toTag .source = .source
  sink : toTag .sink = .sink
  tag_eq : ∀ k s, toTag (tag k s) = tag (level k) s
  pos : V.pos = W.pos ∘ toTag
  railSum_eq : ∀ s k, railSum V.weight s k = railSum W.weight s (level k)
  walk : ∀ {a b : Tag m} (p : (graph m).Walk (.inl a) (.inl b)),
    ∃ q : (graph n).Walk (.inl (toTag a)) (.inl (toTag b)),
      walkCost (cost W.weight) q ≤ walkCost (cost V.weight) p

variable {W : WeakChain n} {V : WeakChain m}

namespace DeletesTo

variable (h : W.DeletesTo V)

include h

theorem exists_lift : Nonempty (DeletionLift W V) := by
  induction h with
  | refl =>
    exact ⟨{
      level := id
      strictMono_level := strictMono_id
      toTag := id
      injective := Function.injective_id
      source := rfl
      sink := rfl
      tag_eq _ _ := rfl
      pos := rfl
      railSum_eq _ _ := rfl
      walk p := ⟨p, le_rfl⟩ }⟩
  | @step n m W V j hz _ ih =>
    obtain ⟨L⟩ := ih
    exact ⟨{
      level := skipLevel j ∘ L.level
      strictMono_level := (strictMono_skipLevel j).comp L.strictMono_level
      toTag := skipGate j ∘ L.toTag
      injective := (skipGate_injective j).comp L.injective
      source := by simp [L.source]
      sink := by simp [L.sink]
      tag_eq k s := by simp only [Function.comp_apply, L.tag_eq, skipGate_tag]
      pos := L.pos
      railSum_eq s k := (L.railSum_eq s k).trans (W.deleteDisk_railSum j hz s _)
      walk p := by
        obtain ⟨q, hq⟩ := L.walk p
        obtain ⟨u, hu⟩ := W.exists_walk_of_deleteDisk j hz q
        exact ⟨u, hu.trans hq⟩ }⟩

theorem P_le : W.P ≤ V.P := by
  obtain ⟨L⟩ := h.exists_lift
  obtain ⟨p, hp⟩ := Ladder.exists_shortest _ V.weight_nonneg
  have hl := L.walk p.val
  rw [L.source, L.sink] at hl
  obtain ⟨q, hq⟩ := hl
  exact (pathDist_le_walkCost _ (cost_nonneg _ W.weight_nonneg) q).trans (hq.trans_eq hp)

theorem count_eq_iff (hc : StrictMono fun k => x (V.contact k)) :
    m = n ↔ StrictMono fun k => x (W.contact k) := by
  cases h with
  | refl => exact iff_of_true rfl hc
  | @step n m W V j hz rest =>
    exact iff_of_false (Nat.lt_succ_of_le rest.count_le).ne fun hs =>
      W.strictMono_contacts_iff.mp hs j.succ (W.contact_eq_of_rails_zero hz)

end DeletesTo

theorem exists_deletesTo_strict (W : WeakChain n) (hd : StrictMono fun i => x (W.disk i).center) :
    ∃ m, ∃ V : WeakChain m, W.DeletesTo V ∧ StrictMono fun k => x (V.contact k) := by
  induction n with
  | zero =>
    refine ⟨0, W, .refl W, W.strictMono_contacts_iff.mpr fun i he => ?_⟩
    exact (W.internal_of_contact_eq he).1 (Fin.eq_zero i)
  | succ n ih =>
    by_cases hc : StrictMono fun k => x (W.contact k)
    · exact ⟨n + 1, W, .refl W, hc⟩
    obtain ⟨j, hz, hd', _, _⟩ := W.exists_deleteDisk_of_not_strictMono_contacts hd hc
    obtain ⟨m, V, h, hV⟩ := ih (W.deleteDisk j hz) hd'
    exact ⟨m, V, .step j hz h, hV⟩

end DelaunayStretch.DiskChain.WeakChain
