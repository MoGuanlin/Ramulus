import DelaunayDirect.StripConstruction.WordIncidence

noncomputable section
namespace DelaunayDirect.StripConstruction

open WordIndex

variable {n k : ℕ}

theorem WordIndex.newSide_orient_iff (g : ℕ) (a b v : WordIndex n k)
    (s : WordIndex n k × WordIndex n k) :
    NewSide (orientSide g a b) v s ↔
      s = orientSide g b v ∨ s = (orientSide g a v).swap := by
  unfold NewSide orientSide
  split
  · rfl
  · exact or_comm

namespace GroupWord

variable {p : GroupProfile} {w : GroupWord p n k} {a b v o : WordIndex n k}
  {e s d : WordIndex n k × WordIndex n k}

theorem HalfFace.new_reverse_unique (h : w.HalfFace e v) (hs : NewSide e v s)
    (hd : NewSide e v d) (hrs : w.HasSide s.swap) (hrd : w.HasSide d.swap) : s = d := by
  obtain ⟨u, hu⟩ := hrs
  obtain ⟨t, ht⟩ := hrd
  have hu' := (h.new_reverse_iff hs).mp hu
  have ht' := (h.new_reverse_iff hd).mp ht
  obtain rfl : u = t := by
    apply rank_injective
    rw [← hu'.rank_eq, ← ht'.rank_eq, max_comm s.swap.1.rank, max_comm d.swap.1.rank]
    exact congrArg Nat.succ ((h.new_rank hs).trans (h.new_rank hd).symm)
  exact Prod.swap_injective (hu'.unique ht')

theorem Attachment.one_boundary (h : w.Attachment a b v) :
    w.BoundarySide (orientSide v.frame b v) a ∨
    w.BoundarySide (orientSide v.frame a v).swap b := by
  obtain ⟨ha, hb⟩ := h.new_incidents
  by_cases hr : w.HasSide (orientSide v.frame b v).swap
  · refine .inr ⟨hb, fun hr' => ?_⟩
    have he := h.oriented.new_reverse_unique
      ((newSide_orient_iff ..).mpr (.inl rfl)) ((newSide_orient_iff ..).mpr (.inr rfl)) hr hr'
    rw [he] at ha
    exact h.old_ne (ha.unique hb)
  · exact .inl ⟨ha, hr⟩

variable (w)

theorem pair_incoming (i : Fin k) (j : Fin (n + 1)) :
    w.HasSide (orientSide i.val (w.pairHigh i j) (w.pairLow i j)) := by
  cases j using Fin.lastCases with
  | cast j => exact ⟨_, (Attachment.pairB i j).oriented.incident⟩
  | last => exact ⟨_, (Attachment.moving i (w.group i).firstIdx).oriented.incident⟩

theorem fan_incoming (j : Fin (n + 1)) : w.HasSide (.fan j, .base) := by
  rw [← orientSide_zero]
  cases j using Fin.lastCases with
  | cast j => exact ⟨_, (Attachment.fan j).oriented.incident⟩
  | last => exact w.pair_incoming ⟨0, w.hk⟩ 0

theorem diagonal_incoming (i : Fin k) (j : Fin n) :
    w.HasSide (orientSide i.val (w.pairHigh i j.castSucc) (.pairB i j)) :=
  ⟨_, (Attachment.pairA i j).oriented.incident⟩

theorem pair_outgoing_reverse (i : Fin k) (j : Fin n) :
    w.HasSide (orientSide i.val (.pairB i j) (.pairA i j)).swap := by
  rw [orientSide_swap, ← w.pairHigh_succ, ← w.pairLow_succ]
  exact w.pair_incoming i j.succ

theorem boundary_incoming_or_terminal (i : Fin (k + 1)) :
    w.HasSide (orientSide i.val (w.boundaryHigh i) (w.boundaryLow i)) ∨
    (orientSide i.val (w.boundaryHigh i) (w.boundaryLow i)).swap =
      (w.secondIndex (Fin.last k), w.firstIndex (Fin.last k)) := by
  cases i using Fin.lastCases with
  | cast i => exact .inl (w.pair_incoming i 0)
  | last =>
    right
    unfold orientSide secondIndex firstIndex
    split <;> rfl

theorem switch_incoming_or_terminal (i : Fin k) (j : Fin (n + 1)) :
    w.HasSide (orientSide i.val (w.pivot i) (w.switchMoving i j)) ∨
    (orientSide i.val (w.pivot i) (w.switchMoving i j)).swap =
      (w.secondIndex (Fin.last k), w.firstIndex (Fin.last k)) := by
  cases j using Fin.lastCases with
  | cast j => exact .inl ⟨_, (Attachment.moving i j).oriented.incident⟩
  | last =>
    have h := w.boundary_incoming_or_terminal i.succ
    rwa [(w.exchange_indices i).1, (w.exchange_indices i).2, Fin.val_succ,
      orientSide_exchange] at h

theorem fan_boundary (j : Fin n) :
    w.BoundarySide (.fan j.succ, .fan j.castSucc) .base := by
  have h := (Attachment.fan (w := w) j).one_boundary
  rw [frame, orientSide_zero, orientSide_zero] at h
  exact h.resolve_left (fun hb => hb.2 (w.fan_incoming j.succ))

theorem pairB_boundary (i : Fin k) (j : Fin n) :
    w.BoundarySide (orientSide i.val (w.pairLow i j.castSucc) (.pairB i j))
      (w.pairHigh i j.castSucc) :=
  (Attachment.pairB i j).one_boundary.resolve_right (fun hb => hb.2 (w.diagonal_incoming i j))

theorem pairA_boundary (i : Fin k) (j : Fin n) :
    w.BoundarySide (orientSide i.val (w.pairHigh i j.castSucc) (.pairA i j)).swap
      (.pairB i j) :=
  (Attachment.pairA i j).one_boundary.resolve_left (fun hb => hb.2 (w.pair_outgoing_reverse i j))

theorem HalfFace.boundary_of_terminal {w : GroupWord p n k} (h : w.HalfFace e v)
    (hs : NewSide e v s) (ho : w.Incident s o) (hv : v = w.terminal) :
    w.BoundarySide s o := by
  apply ho.boundary_of_last
  rw [h.new_rank hs, hv, w.terminal_rank]

theorem switch_outgoing_boundary_iff (i : Fin k) (j : Fin n) :
    w.BoundarySide (orientSide i.val (w.pivot i) (.moving i j)).swap
      (w.switchMoving i j.castSucc) ↔ (.moving i j : WordIndex n k) = w.terminal := by
  have ht := Attachment.moving (w := w) i j
  have hn : NewSide (orientSide i.val (w.pivot i) (w.switchMoving i j.castSucc)) (.moving i j)
      (orientSide i.val (w.pivot i) (.moving i j)).swap :=
    (newSide_orient_iff ..).mpr (.inr rfl)
  refine ⟨fun hb => ?_, ht.oriented.boundary_of_terminal hn ht.new_incidents.2⟩
  have hr := w.switch_incoming_or_terminal i j.succ
  rw [w.switchMoving_succ] at hr
  have he := hr.resolve_left hb.2
  have hrank := w.terminal_side.rank_eq
  rw [← he, ht.oriented.new_rank hn] at hrank
  exact rank_injective (Nat.succ.inj (hrank.trans w.terminal_rank.symm))

theorem moving_boundary (i : Fin k) (j : Fin n) :
    w.BoundarySide (orientSide i.val (w.switchMoving i j.castSucc) (.moving i j))
      (w.pivot i) := by
  have ht := Attachment.moving (w := w) i j
  rcases ht.one_boundary with h | h
  · exact h
  · exact ht.oriented.boundary_of_terminal ((newSide_orient_iff ..).mpr (.inl rfl))
      ht.new_incidents.1 ((w.switch_outgoing_boundary_iff i j).mp h)

inductive OuterSide : WordIndex n k × WordIndex n k → WordIndex n k → Prop
  | fan (j : Fin n) : OuterSide (.fan j.succ, .fan j.castSucc) .base
  | pairA (i : Fin k) (j : Fin n) :
      OuterSide (orientSide i.val (w.pairHigh i j.castSucc) (.pairA i j)).swap (.pairB i j)
  | pairB (i : Fin k) (j : Fin n) :
      OuterSide (orientSide i.val (w.pairLow i j.castSucc) (.pairB i j)) (w.pairHigh i j.castSucc)
  | moving (i : Fin k) (j : Fin n) :
      OuterSide (orientSide i.val (w.switchMoving i j.castSucc) (.moving i j)) (w.pivot i)
  | terminal : OuterSide (w.secondIndex (Fin.last k), w.firstIndex (Fin.last k))
      (w.switchMoving w.lastGroup (w.group w.lastGroup).lastIdx.castSucc)

variable {w}

theorem OuterSide.boundary (h : w.OuterSide s o) : w.BoundarySide s o := by
  cases h with
  | fan j => exact w.fan_boundary j
  | pairA i j => exact w.pairA_boundary i j
  | pairB i j => exact w.pairB_boundary i j
  | moving i j => exact w.moving_boundary i j
  | terminal => exact w.terminal_incidence

theorem PreviousSide.ne_seam {r : ℕ} (h : w.PreviousSide r s) : s ≠ (.fan 0, .base) := by
  rintro rfl
  rcases h with ⟨_, he⟩ | ⟨_, _, hf, _, hn⟩
  · cases he
  · exact w.first_face.not_new hf hn

theorem OuterSide.ne_seam (h : w.OuterSide s o) : s ≠ (.fan 0, .base) := by
  cases h with
  | fan j => simp
  | pairA i j | pairB i j | moving i j => unfold orientSide; split <;> simp
  | terminal => exact w.terminal_side.ne_seam

theorem BoundarySide.outer (h : w.BoundarySide s o) (hne : s ≠ (.fan 0, .base)) :
    w.OuterSide s o := by
  obtain ⟨e, v, hf, hc⟩ := h.1
  have hn := hc.cases_side.resolve_left (by
    rintro ⟨rfl, _⟩
    exact h.2 (hf.reverse_iff.mpr hne))
  obtain ⟨a, b, ht, rfl⟩ := hf
  rcases (newSide_orient_iff ..).mp hn with rfl | rfl
  · obtain rfl := h.1.unique ht.new_incidents.1
    cases ht with
    | fan j =>
      rw [frame, orientSide_zero] at h
      exact (h.2 (w.fan_incoming j.succ)).elim
    | pairA i j => exact (h.2 (w.pair_outgoing_reverse i j)).elim
    | pairB i j => exact .pairB i j
    | moving i j => exact .moving i j
  · obtain rfl := h.1.unique ht.new_incidents.2
    cases ht with
    | fan j =>
      rw [frame, orientSide_zero]
      exact .fan j
    | pairA i j => exact .pairA i j
    | pairB i j => exact (h.2 (w.diagonal_incoming i j)).elim
    | moving i j =>
      have hr := w.switch_incoming_or_terminal i j.succ
      rw [w.switchMoving_succ] at hr
      have he := hr.resolve_left h.2
      rw [frame, he] at h ⊢
      rw [h.1.unique w.terminal_incidence.1]
      exact .terminal

variable (w)

theorem outerSide_iff (s : WordIndex n k × WordIndex n k) (o : WordIndex n k) :
    w.OuterSide s o ↔ w.BoundarySide s o ∧ s ≠ (.fan 0, .base) :=
  ⟨fun h => ⟨h.boundary, h.ne_seam⟩, fun h => h.1.outer h.2⟩

theorem boundarySide_iff (s : WordIndex n k × WordIndex n k) (o : WordIndex n k) :
    w.BoundarySide s o ↔
      (s = (.fan 0, .base) ∧ o = .fan w.firstFan.succ) ∨ w.OuterSide s o := by
  constructor
  · intro h
    by_cases he : s = (.fan 0, .base)
    · subst s
      exact .inl ⟨rfl, h.1.unique w.seam_incidence.1⟩
    · exact .inr (h.outer he)
  · rintro (⟨rfl, rfl⟩ | h)
    · exact w.seam_incidence
    · exact h.boundary

end GroupWord
end DelaunayDirect.StripConstruction
