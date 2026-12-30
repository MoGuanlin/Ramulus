module

public import DelaunayChains.DiskChain.Ladder
import DelaunayChains.ChainReduction.LadderComparison
import Mathlib.Data.Finset.Lattice.Lemmas

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n : ℕ} {a b c : Tag n} {e : Edge n}

def tagLevel : Tag n → Fin (n + 2)
  | .source => 0
  | .gate j _ => j.castSucc.succ
  | .sink => Fin.last (n + 1)

@[simp] theorem tagLevel_tag (k : Fin (n + 2)) (s : Side) : tagLevel (tag k s) = k := by
  cases k using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last]; rfl
    | cast j => rw [tag_gate]; rfl

def pathEdges (p : (graph n).Walk (.inl a) (.inl b)) : Finset (Edge n) :=
  Finset.univ.filter fun e => Sum.inr e ∈ p.support

@[simp] theorem mem_pathEdges (p : (graph n).Walk (.inl a) (.inl b)) :
    e ∈ pathEdges p ↔ Sum.inr e ∈ p.support := by simp [pathEdges]

@[simp] theorem pathEdges_nil : pathEdges (n := n) (a := a) .nil = ∅ := by
  ext
  simp

variable {ha : (graph n).Adj (.inl a) (.inr e)} {hc : (graph n).Adj (.inr e) (.inl c)}
  {q : (graph n).Walk (.inl c) (.inl b)}

theorem pathEdges_cons :
    pathEdges (.cons ha (.cons hc q)) = insert e (pathEdges q) := by
  ext
  simp

theorem path_step (hp : (q.cons hc |>.cons ha).IsPath) :
    ((a = e.left ∧ c = e.right) ∨ (a = e.right ∧ c = e.left)) ∧ e ∉ pathEdges q := by
  have hne : a ≠ c := by
    rintro rfl
    exact ((SimpleGraph.Walk.cons_isPath_iff ..).mp hp).2
      (List.mem_cons_of_mem _ q.start_mem_support)
  refine ⟨?_, mt (mem_pathEdges q).mp ((SimpleGraph.Walk.cons_isPath_iff ..).mp hp.of_cons).2⟩
  obtain rfl | rfl := ha <;> obtain rfl | rfl := hc
  · exact (hne rfl).elim
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact (hne rfl).elim

theorem walkCost_eq_sum_pathEdges (w : Edge n → ℝ) (p : (graph n).Walk (.inl a) (.inl b))
    (hp : p.IsPath) : walkCost (cost w) p = ∑ e ∈ pathEdges p, w e := by
  induction p using Ladder.walk_induction with
  | nil => simp
  | cons a e c ha hc q ih =>
    rw [pathEdges_cons, Finset.sum_insert (path_step hp).2, walkCost_cons, walkCost_cons,
      ih hp.of_cons.of_cons, ← add_assoc, cost, cost, add_halves]

theorem path_cut_even_iff (U : Tag n → Prop) (F : Finset (Edge n))
    (hF : ∀ e, e ∈ F ↔ ¬ (U e.left ↔ U e.right))
    (p : (graph n).Walk (.inl a) (.inl b)) (hp : p.IsPath) :
    Even (F ∩ pathEdges p).card ↔ (U a ↔ U b) := by
  induction p using Ladder.walk_induction with
  | nil => simp
  | cons a e c ha hc q ih =>
    obtain ⟨hor, hfresh⟩ := path_step hp
    have hstep : e ∈ F ↔ ¬ (U a ↔ U c) := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hF e
      · exact (hF e).trans (not_congr iff_comm)
    rw [pathEdges_cons]
    by_cases he : e ∈ F
    · have hn : e ∉ F ∩ pathEdges q := fun h => hfresh (Finset.mem_inter.mp h).2
      rw [Finset.inter_insert_of_mem he, Finset.card_insert_of_notMem hn, Nat.even_add_one,
        ih hp.of_cons.of_cons]
      have hsep := hstep.mp he
      clear * - hsep
      tauto
    · rw [Finset.inter_insert_of_notMem he, ih hp.of_cons.of_cons]
      exact iff_congr (not_not.mp (mt hstep.mpr he)).symm Iff.rfl

def railCut (i : Fin (n + 1)) : Finset (Edge n) := {.rail i upper, .rail i lower}

theorem mem_railCut (i : Fin (n + 1)) (e : Edge n) :
    e ∈ railCut i ↔ ∃ s, e = .rail i s := by
  simp only [railCut, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨upper, rfl⟩
    · exact ⟨lower, rfl⟩
  · rintro ⟨s, rfl⟩
    cases s <;> simp

theorem railCut_iff (i : Fin (n + 1)) (e : Edge n) :
    e ∈ railCut i ↔ ¬ (tagLevel e.left ≤ i.castSucc ↔ tagLevel e.right ≤ i.castSucc) := by
  cases e with
  | rung j => simp [railCut, Edge.left, Edge.right, tagLevel]
  | rail k s =>
    simp [mem_railCut, Edge.left, Edge.right]
    omega

variable (p : (graph n).Walk (.inl a) (.inl b)) (hp : p.IsPath)
  (i : Fin (n + 1)) (hl : tagLevel a ≤ i.castSucc) (hr : i.castSucc < tagLevel b)
include hp hl hr

theorem card_railCut_eq_one : (railCut i ∩ pathEdges p).card = 1 := by
  have hodd := Nat.not_even_iff.mp (mt
    (path_cut_even_iff (fun t => tagLevel t ≤ i.castSucc) _ (railCut_iff i) p hp).mp
    (fun h => hr.not_ge (h.mp hl)))
  have hle : (railCut i ∩ pathEdges p).card ≤ (railCut i).card :=
    Finset.card_le_card Finset.inter_subset_left
  rw [show (railCut i).card = 2 by simp [railCut]] at hle
  omega

theorem existsUnique_rail : ∃! s, Sum.inr (.rail i s) ∈ p.support := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp (card_railCut_eq_one p hp i hl hr)
  have hm : e ∈ railCut i ∩ pathEdges p := he.symm ▸ Finset.mem_singleton_self e
  obtain ⟨s, rfl⟩ := (mem_railCut i e).mp (Finset.mem_inter.mp hm).1
  refine ⟨s, (mem_pathEdges p).mp (Finset.mem_inter.mp hm).2, ?_⟩
  intro t ht
  have ht' := Finset.mem_inter.mpr (And.intro ((mem_railCut i _).mpr ⟨t, rfl⟩)
    ((mem_pathEdges p).mpr ht))
  simpa [he] using ht'

end DelaunayChains.MaximalChain
