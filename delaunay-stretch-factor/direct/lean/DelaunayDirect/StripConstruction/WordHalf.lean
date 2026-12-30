import DelaunayDirect.StripConstruction.IndexedMetric
import DelaunayDirect.StripConstruction.WordIndex

noncomputable section
namespace DelaunayDirect.StripConstruction.GroupWord

open WordIndex

variable {p : GroupProfile} {n k : ℕ}

inductive Attachment (w : GroupWord p n k) : WordIndex n k → WordIndex n k → WordIndex n k → Prop
  | fan (j : Fin n) : Attachment w (.fan j.castSucc) .base (.fan j.succ)
  | pairB (i : Fin k) (j : Fin n) :
      Attachment w (w.pairHigh i j.castSucc) (w.pairLow i j.castSucc) (.pairB i j)
  | pairA (i : Fin k) (j : Fin n) :
      Attachment w (w.pairHigh i j.castSucc) (.pairB i j) (.pairA i j)
  | moving (i : Fin k) (j : Fin n) :
      Attachment w (w.pivot i) (w.switchMoving i j.castSucc) (.moving i j)

variable {w : GroupWord p n k} {a b u v : WordIndex n k}

theorem Attachment.fresh (h : w.Attachment a b v) :
    a.rank < v.rank ∧ b.rank < v.rank := by
  cases h with
  | fan j =>
    obtain ⟨hb, ha⟩ := fan_fresh k j
    exact ⟨ha, hb.trans ha⟩
  | pairB i j =>
    obtain ⟨hl, hh, _⟩ := w.pair_fresh i j
    exact ⟨hh, hl.trans hh⟩
  | pairA i j =>
    obtain ⟨_, hh, hb⟩ := w.pair_fresh i j
    exact ⟨hh.trans hb, hb⟩
  | moving i j => exact w.switch_fresh i j

theorem Attachment.off_seam (h : w.Attachment a b v) : ¬(v = .fan 0 ∨ v = .base) := by
  cases h <;> simp

theorem Attachment.old_ne (h : w.Attachment a b v) : a ≠ b := by
  cases h with
  | fan => simp
  | pairB i j => exact fun he => (w.pair_fresh i j).1.ne (congrArg rank he.symm)
  | pairA i j => exact fun he => (w.pair_fresh i j).2.1.ne (congrArg rank he)
  | moving i j =>
    cases j.castSucc using Fin.cases <;>
      simp [pivot, switchMoving, ← (w.group i).lastIdx_succ, w.pairHigh_succ, w.pairLow_succ]

theorem Attachment.unique {c d : WordIndex n k} (h : w.Attachment a b v)
    (h' : w.Attachment c d v) : a = c ∧ b = d := by
  cases h with
  | fan j =>
    generalize he : j.succ = l at h'
    cases h'
    obtain rfl := Fin.succ_injective n he
    exact ⟨rfl, rfl⟩
  | _ => cases h'; exact ⟨rfl, rfl⟩

variable (w)

theorem exists_attachment (v : WordIndex n k) (hv : ¬(v = .fan 0 ∨ v = .base)) :
    ∃ a b, w.Attachment a b v := by
  cases v with
  | base => exact (hv (.inr rfl)).elim
  | fan j =>
    have hj : j ≠ 0 := fun h => hv (.inl (congrArg WordIndex.fan h))
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact ⟨_, _, .fan j⟩
  | pairB i j => exact ⟨_, _, .pairB i j⟩
  | pairA i j => exact ⟨_, _, .pairA i j⟩
  | moving i j => exact ⟨_, _, .moving i j⟩

def ForwardEdge (u v : WordIndex n k) : Prop :=
  (u = .base ∧ v = .fan 0) ∨ ∃ a b, w.Attachment a b v ∧ (u = a ∨ u = b)

theorem ForwardEdge.rank_lt {w : GroupWord p n k} (h : w.ForwardEdge u v) :
    u.rank < v.rank := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, b, ht, rfl | rfl⟩
  · exact Nat.zero_lt_succ _
  · exact ht.fresh.1
  · exact ht.fresh.2

def halfGraph : SimpleGraph (WordIndex n k) where
  Adj u v := w.ForwardEdge u v ∨ w.ForwardEdge v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => (lt_irrefl v.rank) (h.elim id id).rank_lt⟩

theorem halfGraph_adj (u v : WordIndex n k) :
    w.halfGraph.Adj u v ↔ w.ForwardEdge u v ∨ w.ForwardEdge v u := Iff.rfl

theorem halfGraph_seam : w.halfGraph.Adj (.fan 0) .base := .inr (.inl ⟨rfl, rfl⟩)

theorem Attachment.new_sides {w : GroupWord p n k} (h : w.Attachment a b v) :
    w.halfGraph.Adj a v ∧ w.halfGraph.Adj b v :=
  ⟨.inl (.inr ⟨a, b, h, .inl rfl⟩), .inl (.inr ⟨a, b, h, .inr rfl⟩)⟩

theorem Attachment.older_neighbors {w : GroupWord p n k} (h : w.Attachment a b v) :
    u.rank < v.rank ∧ w.halfGraph.Adj u v ↔ u = a ∨ u = b := by
  constructor
  · rintro ⟨hlt, hadj⟩
    have hf := ((w.halfGraph_adj u v).mp hadj).resolve_right (fun hr => hlt.not_ge hr.rank_lt.le)
    rcases hf with ⟨_, hv⟩ | ⟨c, d, h', hu⟩
    · exact (h.off_seam (.inl hv)).elim
    · obtain ⟨rfl, rfl⟩ := h.unique h'
      exact hu
  · rintro (rfl | rfl)
    · exact ⟨h.fresh.1, h.new_sides.1⟩
    · exact ⟨h.fresh.2, h.new_sides.2⟩

theorem seam_fixed (s : WordIndex n k) (hs : s = .fan 0 ∨ s = .base) :
    reflectPt (w.point s) = w.point s := by
  rcases hs with rfl | rfl
  · exact w.fan.reflect_zero
  · exact Fan.reflect_base

theorem seam_zero (s : WordIndex n k) (hs : s = .fan 0 ∨ s = .base) : w.label s = 0 := by
  rcases hs with rfl | rfl
  · exact w.fan.seam.2
  · rfl

def Feasible (u v : WordIndex n k) : Prop :=
  |w.label v - w.label u| ≤ dist (w.point u) (w.point v)

def Tight (u v : WordIndex n k) : Prop :=
  w.label v = w.label u + dist (w.point u) (w.point v)

theorem Tight.feasible {w : GroupWord p n k} (h : w.Tight u v) : w.Feasible u v := by
  unfold Tight at h
  rw [Feasible, h, add_sub_cancel_left, abs_of_nonneg dist_nonneg]

theorem Feasible.symm {w : GroupWord p n k} (h : w.Feasible u v) : w.Feasible v u := by
  rw [Feasible, abs_sub_comm, dist_comm]
  exact h

theorem fan_sides (j : Fin n) :
    w.Tight (.fan j.castSucc) (.fan j.succ) ∧ w.Feasible .base (.fan j.succ) := by
  constructor
  · rw [Tight, ← sub_eq_iff_eq_add', dist_comm]
    exact w.fan.step_tight j.val
  · rw [Feasible, dist_comm]
    exact w.fan.spoke_feasible j.isLt

theorem pair_sides (i : Fin k) (j : Fin n) :
    w.Feasible (w.pairHigh i j.castSucc) (.pairB i j) ∧
    w.Tight (w.pairLow i j.castSucc) (.pairB i j) ∧
    w.Tight (w.pairHigh i j.castSucc) (.pairA i j) ∧
    w.Tight (.pairB i j) (.pairA i j) := by
  obtain ⟨⟨ha, hL⟩, ⟨hb, hl⟩⟩ := w.pair_data i j.castSucc
  obtain ⟨⟨ha', hL'⟩, ⟨hb', hl'⟩⟩ := w.pair_data i j.succ
  rw [← w.pairLow_succ i j, ← w.pairHigh_succ i j]
  simp only [Feasible, Tight, ← sub_eq_iff_eq_add', ha, hL, hb, hl, ha', hL', hb', hl',
    toOriginal_dist, PairSchedule.state_succ]
  obtain ⟨hA, hB⟩ := ((w.group i).state j.castSucc).pair_tight ((w.group i).q j)
  refine ⟨?_, ?_, hA, ?_⟩
  · rw [abs_sub_comm]
    exact ActiveEdge.diagonal_feasible ..
  · rw [dist_comm]
    exact hB
  · rw [dist_comm]
    exact ActiveEdge.tight _

theorem switch_sides (i : Fin k) (j : Fin n) :
    w.Feasible (w.pivot i) (.moving i j) ∧
    w.Feasible (w.switchMoving i j.castSucc) (.moving i j) ∧
    (w.Tight (w.pivot i) (.moving i j) ∨ w.Tight (w.switchMoving i j.castSucc) (.moving i j)) := by
  obtain ⟨ha, hL⟩ := w.pivot_data i
  obtain ⟨hb, hf⟩ := w.moving_data i j.castSucc
  obtain ⟨hb', hf'⟩ := w.moving_data i j.succ
  rw [← w.switchMoving_succ i j]
  simp only [Feasible, Tight, ha, hL, hb, hf, hb', hf', toOriginal_dist, w.switch_succ]
  rw [dist_comm (w.switchState i j.castSucc).B]
  obtain ⟨hr, hs⟩ := (w.switchState i j.castSucc).edge_bounds (w.schedule.run.q j)
  exact ⟨hr, hs, ((w.switchState i j.castSucc).tight_predecessor (w.schedule.run.q j)).symm⟩

variable {w}

theorem Attachment.bounds (h : w.Attachment a b v) :
    w.Feasible a v ∧ w.Feasible b v ∧ (w.Tight a v ∨ w.Tight b v) := by
  cases h with
  | fan j =>
    obtain ⟨ht, hs⟩ := w.fan_sides j
    exact ⟨ht.feasible, hs, .inl ht⟩
  | pairB i j =>
    obtain ⟨hd, ht, _⟩ := w.pair_sides i j
    exact ⟨hd, ht.feasible, .inr ht⟩
  | pairA i j =>
    obtain ⟨_, _, ht, hc⟩ := w.pair_sides i j
    exact ⟨ht.feasible, hc.feasible, .inl ht⟩
  | moving i j => exact w.switch_sides i j

theorem ForwardEdge.feasible (h : w.ForwardEdge u v) : w.Feasible u v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, b, ht, rfl | rfl⟩
  · rw [Feasible, w.seam_zero _ (.inl rfl), w.seam_zero _ (.inr rfl), sub_zero, abs_zero]
    exact dist_nonneg
  · exact ht.bounds.1
  · exact ht.bounds.2.1

variable (w)

theorem halfGraph_feasible (u v : WordIndex n k) (h : w.halfGraph.Adj u v) :
    |w.label v - w.label u| ≤ dist (w.point u) (w.point v) := by
  rcases (w.halfGraph_adj u v).mp h with h | h
  · exact h.feasible
  · exact h.feasible.symm

theorem halfGraph_predecessor (v : WordIndex n k) (hv : ¬(v = .fan 0 ∨ v = .base)) :
    ∃ u, u.rank < v.rank ∧ w.halfGraph.Adj u v ∧
      w.label v = w.label u + dist (w.point u) (w.point v) := by
  obtain ⟨a, b, h⟩ := w.exists_attachment v hv
  rcases h.bounds.2.2 with ha | hb
  · exact ⟨a, h.fresh.1, h.new_sides.1, ha⟩
  · exact ⟨b, h.fresh.2, h.new_sides.2, hb⟩

def indexedHalf : IndexedHalf (WordIndex n k) where
  graph := w.halfGraph
  point := w.point
  label := w.label
  rank := WordIndex.rank
  top := .fan 0
  base := .base
  seam := w.halfGraph_seam
  fixed := w.seam_fixed
  zero := w.seam_zero
  feasible := w.halfGraph_feasible
  predecessor := w.halfGraph_predecessor

end DelaunayDirect.StripConstruction.GroupWord
