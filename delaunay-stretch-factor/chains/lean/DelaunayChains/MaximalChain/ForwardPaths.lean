module

public import DelaunayChains.MaximalChain.PathCuts
public import DelaunayChains.MaximalChain.StripWalk
import DelaunayChains.ChainReduction.LadderComparison

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n : ℕ} {a b : Tag n}

theorem stripGraph_le_graph (k l : Fin (n + 2)) : stripGraph k l ≤ graph n := by
  rintro (a | e) (b | f) h
  · cases h
  · exact h.2
  · exact h.2
  · cases h

section Crossing

variable (p : (graph n).Walk (.inl a) (.inl b)) (hp : p.IsPath)
  (i : Fin (n + 1)) (hl : tagLevel a ≤ i.castSucc) (hr : i.castSucc < tagLevel b)
include hp hl hr

private theorem first_crossing :
    ∃ (s : Side) (u : (stripGraph 0 i.castSucc).Walk (.inl a) (.inl (tag i.castSucc s)))
      (v : (graph n).Walk (.inl (tag i.succ s)) (.inl b)),
      p = (u.mapLe (stripGraph_le_graph ..)).append ((step (.rail i s)).append v) := by
  induction p using Ladder.walk_induction with
  | nil => exact (hr.not_ge hl).elim
  | cons a e c ha hc q ih =>
    have hor := (path_step hp).1
    by_cases h : tagLevel c ≤ i.castSucc
    · have hr' : tagLevel e.right ≤ i.castSucc := by
        rcases hor with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact h
        · exact hl
      have he : inStrip 0 i.castSucc e := by
        cases e with
        | rail k s => exact ⟨Fin.zero_le _, by simpa [Edge.right] using hr'⟩
        | rung j => exact ⟨Fin.zero_le _, hr'⟩
      obtain ⟨s, u, v, hq⟩ := ih hp.of_cons.of_cons h
      refine ⟨s, .cons (show (stripGraph 0 i.castSucc).Adj (.inl a) (.inr e) from ⟨he, ha⟩)
        (.cons (show (stripGraph 0 i.castSucc).Adj (.inr e) (.inl c) from ⟨he, hc⟩) u), v, ?_⟩
      rw [hq]
      rfl
    · have he : e ∈ railCut i := by
        apply (railCut_iff i e).mpr
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact fun he => h (he.mp hl)
        · exact fun he => h (he.mpr hl)
      obtain ⟨s, rfl⟩ := (mem_railCut i e).mp he
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨s, .nil, q, rfl⟩
      · exact (h (by simp [Edge.left])).elim

theorem forward_rail (s : Side) (hs : Sum.inr (.rail i s) ∈ p.support) :
    ∃ (u : (stripGraph 0 i.castSucc).Walk (.inl a) (.inl (tag i.castSucc s)))
      (v : (graph n).Walk (.inl (tag i.succ s)) (.inl b)),
      p = (u.mapLe (stripGraph_le_graph ..)).append ((step (.rail i s)).append v) := by
  obtain ⟨t, u, v, he⟩ := first_crossing p hp i hl hr
  have ht : Sum.inr (.rail i t) ∈ p.support := by
    erw [he, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff]
    exact .inr (.inl (.tail _ (.head _)))
  obtain rfl := (existsUnique_rail p hp i hl hr).unique hs ht
  exact ⟨u, v, he⟩

end Crossing

theorem terminal_unique_rail (p : (graph n).Path (.inl .source) (.inl .sink))
    (i : Fin (n + 1)) : ∃! s, Sum.inr (.rail i s) ∈ p.val.support :=
  existsUnique_rail p.val p.property i (Fin.zero_le _) (Fin.castSucc_lt_last i)

def pathSide (p : (graph n).Path (.inl .source) (.inl .sink)) (i : Fin (n + 1)) : Side :=
  (terminal_unique_rail p i).exists.choose

theorem path_rail_iff (p : (graph n).Path (.inl .source) (.inl .sink))
    (i : Fin (n + 1)) (s : Side) : Sum.inr (.rail i s) ∈ p.val.support ↔ pathSide p i = s := by
  have h : Sum.inr (.rail i (pathSide p i)) ∈ p.val.support :=
    (terminal_unique_rail p i).exists.choose_spec
  exact ⟨(terminal_unique_rail p i).unique h, fun he => he ▸ h⟩

theorem path_forward (p : (graph n).Path (.inl .source) (.inl .sink)) (i : Fin (n + 1)) :
    ∃ (u : (stripGraph 0 i.castSucc).Walk (.inl .source) (.inl (tag i.castSucc (pathSide p i))))
      (v : (graph n).Walk (.inl (tag i.succ (pathSide p i))) (.inl .sink)),
      p.val = (u.mapLe (stripGraph_le_graph ..)).append ((step (.rail i (pathSide p i))).append v) :=
  forward_rail p.val p.property i (Fin.zero_le _) (Fin.castSucc_lt_last i) _
    ((path_rail_iff ..).mpr rfl)

private theorem entry_eq_gate (i : Fin (n + 1)) (s : Side) (j : Fin n) :
    tag i.castSucc s = .gate j upper ↔ i = j.succ ∧ s = upper := by
  cases i using Fin.cases with
  | zero => simp [(Fin.succ_pos j).ne]
  | succ k => rw [Fin.castSucc_succ, tag_gate]; simp

private theorem exit_eq_gate (i : Fin (n + 1)) (s : Side) (j : Fin n) :
    tag i.succ s = .gate j upper ↔ i = j.castSucc ∧ s = upper := by
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last, tag_last]; simp [(Fin.castSucc_lt_last j).ne']
  | cast k => rw [tag_gate]; simp

private theorem upper_cut (j : Fin n) (e : Edge n) :
    e ∈ ({.rung j, .rail j.castSucc upper, .rail j.succ upper} : Finset (Edge n)) ↔
      ¬ (e.left = .gate j upper ↔ e.right = .gate j upper) := by
  cases e with
  | rung k => simp [Edge.left, Edge.right]
  | rail i s =>
    have hne := j.castSucc_lt_succ.ne
    simp [Edge.left, Edge.right, entry_eq_gate, exit_eq_gate]
    grind

theorem path_rung_iff (p : (graph n).Path (.inl .source) (.inl .sink)) (j : Fin n) :
    Sum.inr (.rung j) ∈ p.val.support ↔ pathSide p j.castSucc ≠ pathSide p j.succ := by
  have h := (path_cut_even_iff (· = .gate j upper) _ (upper_cut j) p.val p.property).mpr
    (by simp)
  simp only [Finset.inter_insert, Finset.singleton_inter, mem_pathEdges, path_rail_iff] at h
  cases hl : pathSide p j.castSucc <;> cases hr : pathSide p j.succ <;>
    by_cases hg : Sum.inr (.rung j) ∈ p.val.support <;>
    simp [hl, hr, hg, Finset.card_insert_of_notMem, j.castSucc_lt_succ.ne, Nat.even_iff] at h ⊢

theorem critical_rail_iff (w : Edge n → ℝ) (i : Fin (n + 1)) (s : Side) :
    Critical w (.rail i s) ↔ ∃ p : (graph n).Path (.inl .source) (.inl .sink),
      walkCost (cost w) p.val = Ladder.P w ∧ pathSide p i = s := by
  simp only [Critical, path_rail_iff]

theorem critical_rung_iff (w : Edge n → ℝ) (j : Fin n) :
    Critical w (.rung j) ↔ ∃ p : (graph n).Path (.inl .source) (.inl .sink),
      walkCost (cost w) p.val = Ladder.P w ∧ pathSide p j.castSucc ≠ pathSide p j.succ := by
  simp only [Critical, path_rung_iff]

end DelaunayChains.MaximalChain
