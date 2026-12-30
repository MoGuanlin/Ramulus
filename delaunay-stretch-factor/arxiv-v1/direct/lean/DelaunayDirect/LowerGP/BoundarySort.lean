module

public import DelaunayDirect.LowerGP.BoundaryTurns
import Mathlib.Data.List.Chain

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

namespace BoundarySort

def inversions : List ℝ → ℕ
  | [] => 0
  | α :: w => w.countP (fun β => decide (α < β)) + inversions w

theorem inversions_eq_zero_iff (w : List ℝ) :
    inversions w = 0 ↔ w.Pairwise (· ≥ ·) := by
  induction w with
  | nil => simp [inversions]
  | cons α w ih => simp [inversions, ih, List.pairwise_cons, ge_iff_le]

theorem inversions_swap (l r : List ℝ) {α β : ℝ} (hlt : α < β) :
    inversions (l ++ α :: β :: r) = inversions (l ++ β :: α :: r) + 1 := by
  induction l with
  | nil =>
    simp only [List.nil_append, inversions, List.countP_cons, decide_eq_true_eq,
      ite_eq_left hlt, ite_eq_right hlt.not_gt]
    omega
  | cons x l ih =>
    have hp := (List.Perm.swap β α r).append_left l
    rw [List.cons_append, List.cons_append, inversions, inversions, hp.countP_eq, ih,
      Nat.add_assoc]

variable {ι : Type*} {dir : ι → ℝ} {u v : List ι} {n : ℕ}

inductive Swap (dir : ι → ℝ) : List ι → List ι → Prop
  | adj (l r : List ι) {a b : ι} (hlt : dir a < dir b) :
      Swap dir (l ++ a :: b :: r) (l ++ b :: a :: r)

namespace Swap

theorem perm (s : Swap dir u v) : u.Perm v := by
  cases s with
  | adj l r _ => exact (List.Perm.swap _ _ r).append_left l

theorem directions (s : Swap dir u v) : Swap id (u.map dir) (v.map dir) := by
  cases s with
  | adj l r hlt =>
    simp only [List.map_append, List.map_cons]
    exact .adj _ _ hlt

theorem count (s : Swap dir u v) :
    inversions (u.map dir) = inversions (v.map dir) + 1 := by
  cases s with
  | adj l r hlt =>
    simp only [List.map_append, List.map_cons]
    exact inversions_swap _ _ hlt

theorem pairwise {P : ι → ι → Prop} (s : Swap dir u v) (hu : u.Pairwise P)
    (rev : ∀ a b, dir a < dir b → P b a) : v.Pairwise P := by
  cases s with
  | @adj l r a b hlt =>
    rw [List.pairwise_append, List.pairwise_cons_cons] at hu ⊢
    obtain ⟨hl, ⟨_, ha, hb⟩, cross⟩ := hu
    exact ⟨hl, ⟨rev a b hlt, hb, ha⟩, fun x hx y hy =>
      cross x hx y ((List.Perm.swap b a r).mem_iff.mpr hy)⟩

theorem rise (s : Swap dir u v) (hu : u.Pairwise (fun a b => dir b - dir a < π / 2)) :
    v.Pairwise (fun a b => dir b - dir a < π / 2) :=
  s.pairwise hu fun _ _ hlt => (sub_neg.mpr hlt).trans pi_div_two_pos

theorem cut (s : Swap dir u v) (hu : u.Pairwise (fun a b => dir b - dir a < π / 2)) :
    ∃ l r a b, u = l ++ a :: b :: r ∧ v = l ++ b :: a :: r ∧
      dir b - dir a ∈ Ioo 0 (π / 2) := by
  cases s with
  | @adj l r a b hlt =>
    rw [List.pairwise_append, List.pairwise_cons_cons] at hu
    exact ⟨l, r, a, b, rfl, rfl, sub_pos.mpr hlt, hu.2.1.1⟩

end Swap

theorem exists_swap (hu : ¬(u.map dir).Pairwise (· ≥ ·)) : ∃ v, Swap dir u v := by
  by_contra hn
  apply hu
  rw [← List.isChain_iff_pairwise, List.isChain_map,
    List.isChain_iff_forall_rel_of_append_cons_cons]
  rintro a b l r rfl
  exact le_of_not_gt fun hlt => hn ⟨_, .adj l r hlt⟩

inductive Steps (dir : ι → ℝ) : ℕ → List ι → List ι → Prop
  | nil (u : List ι) : Steps dir 0 u u
  | cons {u v w : List ι} {n : ℕ} (first : Swap dir u v)
      (bound : u.Pairwise (fun a b => dir b - dir a < π / 2)) (rest : Steps dir n v w) :
      Steps dir (n + 1) u w

namespace Steps

theorem perm (s : Steps dir n u v) : u.Perm v := by
  induction s with
  | nil => exact .refl _
  | cons first _ _ ih => exact first.perm.trans ih

theorem directions (s : Steps dir n u v) : Steps id n (u.map dir) (v.map dir) := by
  induction s with
  | nil => exact .nil _
  | cons first bound _ ih => exact .cons first.directions (List.pairwise_map.mpr bound) ih

theorem propagate {P : ℕ → List ι → Prop} (s : Steps dir n u v) (start : P 0 u)
    (step : ∀ i l r a b, dir b - dir a ∈ Ioo 0 (π / 2) →
      P i (l ++ a :: b :: r) → P (i + 1) (l ++ b :: a :: r)) : P n v := by
  induction s generalizing P with
  | nil => exact start
  | cons first bound _ ih =>
    obtain ⟨l, r, a, b, rfl, rfl, ht⟩ := first.cut bound
    exact ih (P := fun i => P (i + 1)) (step 0 l r a b ht start) (fun i => step (i + 1))

theorem original (s : Steps dir n u v) {a b : ι} (hab : [a, b].Sublist v)
    (hle : dir a ≤ dir b) : [a, b].Sublist u := by
  induction s with
  | nil => exact hab
  | @cons u v w n first _ _ ih =>
    have hu : u.Pairwise (fun x y => dir x ≤ dir y → [x, y].Sublist u) :=
      List.pairwise_iff_forall_sublist.mpr fun h _ => h
    exact (first.pairwise hu (fun _ _ hlt h => (hlt.not_ge h).elim)).forall_sublist
      (ih hab) hle

theorem index_order {w : List ℝ} {t : List (ℝ × ℕ)} (s : Steps Prod.fst n w.zipIdx t) :
    t.Pairwise (fun a b => a.1 ≤ b.1 → a.2 < b.2) := by
  have hi : w.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
    rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
    exact List.pairwise_lt_range' 1
  exact List.pairwise_iff_forall_sublist.mpr fun h hle => hi.forall_sublist (s.original h hle)

end Steps

theorem exists_sort (hu : u.Pairwise (fun a b => dir b - dir a < π / 2)) :
    ∃ v, Steps dir (inversions (u.map dir)) u v ∧ (v.map dir).Pairwise (· ≥ ·) := by
  generalize heq : inversions (u.map dir) = m
  induction m generalizing u with
  | zero => exact ⟨u, .nil _, (inversions_eq_zero_iff _).mp heq⟩
  | succ m ih =>
    have hn : ¬(u.map dir).Pairwise (· ≥ ·) := by
      rw [← inversions_eq_zero_iff, heq]
      exact Nat.succ_ne_zero _
    obtain ⟨v, first⟩ := exists_swap hn
    have hv : inversions (v.map dir) = m := Nat.succ.inj (first.count.symm.trans heq)
    obtain ⟨w, rest, sorted⟩ := ih (first.rise hu) hv
    exact ⟨w, .cons first hu rest, sorted⟩

theorem exists_stable_sort {w : List ℝ} (hw : w.Pairwise (fun α β => β - α < π / 2)) :
    ∃ t : List (ℝ × ℕ), Steps Prod.fst (inversions w) w.zipIdx t ∧
      (t.map Prod.fst).Pairwise (· ≥ ·) ∧ t.Pairwise (fun a b => a.1 = b.1 → a.2 < b.2) := by
  have hi : w.zipIdx.Pairwise (fun a b => b.1 - a.1 < π / 2) := by
    rw [← List.pairwise_map (f := Prod.fst) (R := fun α β => β - α < π / 2),
      List.zipIdx_map_fst]
    exact hw
  obtain ⟨t, s, sorted⟩ := exists_sort (dir := Prod.fst) hi
  rw [List.zipIdx_map_fst] at s
  exact ⟨t, s, sorted, s.index_order.imp fun h he => h he.le⟩

end BoundarySort

namespace FixedBlocks

open BoundarySort

variable {R : ODERootData} {h : ℝ} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}

theorem ForwardDirections.boundaryWord_sort (H : F.ForwardDirections he V) (hK : 0 < K) :
    let w := F.boundaryWord he V
    ∃ v, Steps id (inversions w) w v ∧ w.Perm v ∧ v.Pairwise (· ≥ ·) := by
  obtain ⟨t, s, sorted, _⟩ := exists_stable_sort (H.boundaryWord_pairwise hK)
  have hs := s.directions
  rw [List.zipIdx_map_fst] at hs
  exact ⟨_, hs, hs.perm, sorted⟩

end FixedBlocks

end DelaunayDirect.LowerGP
