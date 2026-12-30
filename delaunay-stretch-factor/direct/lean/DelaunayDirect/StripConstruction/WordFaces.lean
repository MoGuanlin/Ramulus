import DelaunayDirect.StripConstruction.WordHalf

noncomputable section
namespace DelaunayDirect.StripConstruction

namespace WordIndex

variable {n k : ℕ}

def frame : WordIndex n k → ℕ
  | .base | .fan _ => 0
  | .pairB i _ | .pairA i _ | .moving i _ => i.val

def orientSide (g : ℕ) (a b : WordIndex n k) : WordIndex n k × WordIndex n k :=
  if Even g then (a, b) else (b, a)

theorem orientSide_zero (a b : WordIndex n k) : orientSide 0 a b = (a, b) := by
  simp [orientSide]

theorem orientSide_swap (g : ℕ) (a b : WordIndex n k) :
    (orientSide g a b).swap = orientSide g b a := by
  unfold orientSide
  split <;> rfl

theorem orientSide_exchange (g : ℕ) (a b : WordIndex n k) :
    orientSide (g + 1) b a = orientSide g a b := by
  simp only [orientSide, Nat.even_add_one, ite_not]

def NewSide (e : WordIndex n k × WordIndex n k) (v : WordIndex n k)
    (s : WordIndex n k × WordIndex n k) : Prop :=
  s = (e.2, v) ∨ s = (v, e.1)

end WordIndex

namespace GroupWord

open WordIndex

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)
  {a b u v : WordIndex n k} {e d : WordIndex n k × WordIndex n k}

def HalfFace (e : WordIndex n k × WordIndex n k) (v : WordIndex n k) : Prop :=
  ∃ a b, w.Attachment a b v ∧ orientSide v.frame a b = e

def PreviousSide (r : ℕ) (s : WordIndex n k × WordIndex n k) : Prop :=
  (r = 2 ∧ s = (.base, .fan 0)) ∨
    ∃ d u, w.HalfFace d u ∧ u.rank + 1 = r ∧ NewSide d u s

private theorem orient_pos (g : ℕ) {A B V : Pt} (h : PositiveFace A B V)
    (ha : w.point a = toOriginal g A) (hb : w.point b = toOriginal g B)
    (hv : w.point v = toOriginal g V) :
    PositiveFace (w.point (orientSide g a b).1) (w.point (orientSide g a b).2) (w.point v) := by
  by_cases hg : Even g
  · simpa only [orientSide, hg, ite_true, ha, hb, hv, toOriginal] using h
  · simpa only [orientSide, hg, ite_false, ha, hb, hv, toOriginal] using h.cycle.conj_reverse

variable {w}

theorem Attachment.oriented (h : w.Attachment a b v) :
    w.HalfFace (orientSide v.frame a b) v := ⟨a, b, h, rfl⟩

theorem HalfFace.unique (h : w.HalfFace e v) (h' : w.HalfFace d v) : e = d := by
  obtain ⟨a, b, ha, rfl⟩ := h
  obtain ⟨c, f, hc, rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := ha.unique hc
  rfl

theorem HalfFace.local_order (h : w.HalfFace e v) :
    w.Attachment e.1 e.2 v ∨ w.Attachment e.2 e.1 v := by
  obtain ⟨a, b, ht, rfl⟩ := h
  unfold orientSide
  split
  · exact .inl ht
  · exact .inr ht

theorem HalfFace.fresh (h : w.HalfFace e v) : e.1.rank < v.rank ∧ e.2.rank < v.rank := by
  rcases h.local_order with ht | ht
  · exact ht.fresh
  · exact ht.fresh.symm

theorem HalfFace.positive (h : w.HalfFace e v) :
    PositiveFace (w.point e.1) (w.point e.2) (w.point v) := by
  obtain ⟨a, b, ht, rfl⟩ := h
  cases ht with
  | fan j =>
    rw [frame, orientSide_zero]
    exact w.faces_pos.1 _ j.isLt
  | pairB i j =>
    obtain ⟨⟨ha, _⟩, ⟨hb, _⟩⟩ := w.pair_data i j.castSucc
    exact w.orient_pos i.val (w.faces_pos.2.1 i j).1 ha hb rfl
  | pairA i j =>
    exact w.orient_pos i.val (w.faces_pos.2.1 i j).2 (w.pair_data i j.castSucc).1.1 rfl rfl
  | moving i j =>
    exact w.orient_pos i.val (w.faces_pos.2.2 i j) (w.pivot_data i).1
      (w.moving_data i j.castSucc).1 rfl

theorem Attachment.replace_high (h : w.Attachment a b v) :
    w.PreviousSide (v.rank + 1) (orientSide v.frame v b).swap := by
  refine .inr ⟨_, _, h.oriented, rfl, ?_⟩
  unfold orientSide
  split
  · exact .inl rfl
  · exact .inr rfl

theorem Attachment.replace_low (h : w.Attachment a b v) :
    w.PreviousSide (v.rank + 1) (orientSide v.frame a v).swap := by
  refine .inr ⟨_, _, h.oriented, rfl, ?_⟩
  unfold orientSide
  split
  · exact .inr rfl
  · exact .inl rfl

variable (w)

theorem fan_previous (j : Fin (n + 1)) :
    w.PreviousSide (j.val + 2) (.base, .fan j) := by
  cases j using Fin.cases with
  | zero => exact .inl ⟨rfl, rfl⟩
  | succ j =>
    have h := (Attachment.fan (w := w) j).replace_high
    rw [frame, orientSide_zero] at h
    exact h

theorem boundary_previous (j : Fin (k + 1)) :
    w.PreviousSide (offset n j.val)
      (orientSide j.val (w.boundaryHigh j) (w.boundaryLow j)).swap := by
  rw [← (w.boundary_ranks j).1]
  cases j using Fin.cases with
  | zero =>
    rw [Fin.val_zero, orientSide_zero]
    exact w.fan_previous (Fin.last n)
  | succ i =>
    obtain ⟨ha, hb⟩ := w.exchange_indices i
    rw [ha, hb, Fin.val_succ, orientSide_exchange, ← (w.group i).lastIdx_succ,
      w.switchMoving_succ]
    exact (Attachment.moving i (w.group i).lastIdx).replace_low

theorem pair_previous (i : Fin k) (j : Fin (n + 1)) :
    w.PreviousSide (offset n i.val + 2 * j.val)
      (orientSide i.val (w.pairHigh i j) (w.pairLow i j)).swap := by
  cases j using Fin.cases with
  | zero =>
    rw [Fin.val_zero, mul_zero, add_zero]
    exact w.boundary_previous i.castSucc
  | succ j =>
    rw [← (w.pair_ranks i j.succ).1, w.pairHigh_succ, w.pairLow_succ]
    exact (Attachment.pairA i j).replace_high

theorem switch_previous (i : Fin k) (j : Fin (n + 1)) :
    w.PreviousSide (offset n i.val + (2 * n + j.val))
      (orientSide i.val (w.pivot i) (w.switchMoving i j)).swap := by
  cases j using Fin.cases with
  | zero =>
    rw [Fin.val_zero, add_zero]
    exact w.pair_previous i (Fin.last n)
  | succ j =>
    rw [w.switchMoving_succ]
    exact (Attachment.moving i j).replace_low

theorem boundary_side (j : Fin (k + 1)) :
    w.PreviousSide (offset n j.val) (w.secondIndex j, w.firstIndex j) := by
  have h := w.boundary_previous j
  have he : orientSide j.val (w.boundaryHigh j) (w.boundaryLow j) =
      (w.firstIndex j, w.secondIndex j) := by
    unfold orientSide firstIndex secondIndex
    split <;> rfl
  rw [he, Prod.swap_prod_mk] at h
  exact h

theorem terminal_side :
    w.PreviousSide (Fintype.card (WordIndex n k))
      (w.secondIndex (Fin.last k), w.firstIndex (Fin.last k)) := by
  rw [card]
  exact w.boundary_side (Fin.last k)

def firstFan : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 4) w.fan.hn⟩

theorem first_face : w.HalfFace (.fan 0, .base) (.fan w.firstFan.succ) :=
  ⟨_, _, .fan w.firstFan, orientSide_zero ..⟩

variable {w}

theorem Attachment.incoming (h : w.Attachment a b v) :
    w.PreviousSide v.rank (orientSide v.frame a b).swap := by
  cases h with
  | fan j =>
    rw [frame, orientSide_zero]
    exact w.fan_previous j.castSucc
  | pairB i j => exact w.pair_previous i j.castSucc
  | pairA i j => exact (Attachment.pairB i j).replace_low
  | moving i j => exact w.switch_previous i j.castSucc

theorem HalfFace.incoming (h : w.HalfFace e v) : w.PreviousSide v.rank e.swap := by
  obtain ⟨a, b, ht, rfl⟩ := h
  exact ht.incoming

theorem PreviousSide.rank_eq {r : ℕ} (h : w.PreviousSide r e) :
    max e.1.rank e.2.rank + 1 = r := by
  rcases h with ⟨rfl, rfl⟩ | ⟨d, u, ht, rfl, rfl | rfl⟩
  · rfl
  · exact congrArg Nat.succ (max_eq_right ht.fresh.2.le)
  · exact congrArg Nat.succ (max_eq_left ht.fresh.1.le)

theorem HalfFace.rank_eq (h : w.HalfFace e v) :
    max e.1.rank e.2.rank + 1 = v.rank := by
  rw [max_comm]
  exact h.incoming.rank_eq

theorem HalfFace.seam_iff (h : w.HalfFace e v) : e = (.fan 0, .base) ↔ v.rank = 2 := by
  constructor
  · rintro rfl
    exact h.rank_eq.symm
  · intro hr
    have hv : v = .fan w.firstFan.succ := rank_injective hr
    subst v
    exact h.unique w.first_face

theorem HalfFace.previous (h : w.HalfFace e v) (hne : e ≠ (.fan 0, .base)) :
    ∃! u, u.rank + 1 = v.rank ∧ ∃ d, w.HalfFace d u ∧ NewSide d u e.swap := by
  rcases h.incoming with ⟨_, he⟩ | ⟨d, u, hd, hr, hs⟩
  · exact (hne (congrArg Prod.swap he)).elim
  · exact ⟨u, ⟨hr, d, hd, hs⟩, fun _ hy => rank_injective (Nat.succ.inj (hy.1.trans hr.symm))⟩

theorem HalfFace.incoming_unique (h : w.HalfFace e v) (h' : w.HalfFace d u)
    (he : d = e ∨ d = e.swap) : v = u := by
  apply rank_injective
  rw [← h.rank_eq, ← h'.rank_eq]
  rcases he with rfl | rfl
  · rfl
  · rw [max_comm]
    rfl

theorem HalfFace.new_sides (h : w.HalfFace e v) :
    w.halfGraph.Adj e.2 v ∧ w.halfGraph.Adj v e.1 := by
  rcases h.local_order with ht | ht
  · exact ⟨ht.new_sides.2, ht.new_sides.1.symm⟩
  · exact ⟨ht.new_sides.1, ht.new_sides.2.symm⟩

theorem PreviousSide.adj {r : ℕ} (h : w.PreviousSide r e) : w.halfGraph.Adj e.1 e.2 := by
  rcases h with ⟨_, rfl⟩ | ⟨d, u, ht, _, rfl | rfl⟩
  · exact w.halfGraph_seam.symm
  · exact ht.new_sides.1
  · exact ht.new_sides.2

theorem HalfFace.sides (h : w.HalfFace e v) :
    w.halfGraph.Adj e.1 e.2 ∧ w.halfGraph.Adj e.2 v ∧ w.halfGraph.Adj v e.1 :=
  ⟨h.incoming.adj.symm, h.new_sides⟩

theorem Attachment.sides (h : w.Attachment a b v) :
    w.halfGraph.Adj a b ∧ w.halfGraph.Adj b v ∧ w.halfGraph.Adj v a := by
  refine ⟨?_, h.new_sides.2, h.new_sides.1.symm⟩
  have ha := h.oriented.sides.1
  unfold orientSide at ha
  split at ha
  · exact ha
  · exact ha.symm

end GroupWord
end DelaunayDirect.StripConstruction
