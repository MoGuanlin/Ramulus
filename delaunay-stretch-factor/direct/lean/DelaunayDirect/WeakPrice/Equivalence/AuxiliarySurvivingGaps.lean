module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryMarkBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set Real

namespace BoundaryRun

theorem exists_mem_eq_of_eq_succ {m : ℕ} [NeZero m] {α : Type*} (v : Fin m → α)
    {s : Finset (Fin m)} (hs : s.Nonempty) (h : ∀ i, i ∉ s → v i = v (i + 1)) (x : Fin m) :
    ∃ y ∈ s, v y = v x := by
  cases m with
  | zero => exact Fin.elim0 x
  | succ m =>
    obtain ⟨z, hz⟩ := hs
    by_contra! hn
    have he (t : Fin (steps x z + 1)) : v (forward x z t) = v x := by
      induction t using Fin.induction with
      | zero => rw [forward_zero]
      | succ t ih =>
        have ht : forward x z t.castSucc ∉ s := fun hm => hn _ hm ih
        rw [forward_step, ← h _ ht, ih]
    exact hn z hz (by simpa only [forward_last] using he (Fin.last _))

end BoundaryRun

namespace CellLimits

variable {M B n : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

def positiveGaps (k : Fin (n + 1)) : Finset (D.boundary.CellVertex k) :=
  Finset.univ.filter fun x => 0 < C.gap k x

@[simp] theorem mem_positiveGaps (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    x ∈ C.positiveGaps k ↔ 0 < C.gap k x := by
  simp [positiveGaps]

theorem notMem_positiveGaps (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    x ∉ C.positiveGaps k ↔ C.gap k x = 0 := by
  rw [C.mem_positiveGaps, (C.gap_mem k x).1.lt_iff_ne, not_not, eq_comm]

theorem mem_positiveGaps_iff_vertex_ne (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    x ∈ C.positiveGaps k ↔ C.vertex k x ≠ C.vertex k (x + 1) := by
  rw [Ne, C.vertex_eq_succ_iff, ← C.notMem_positiveGaps, not_not]

theorem positiveGaps_nonempty (k : Fin (n + 1)) : (C.positiveGaps k).Nonempty := by
  obtain ⟨x, hx⟩ := C.exists_gap_mem_Ioo k
  exact ⟨x, (C.mem_positiveGaps k x).mpr hx.1⟩

theorem sum_positiveGaps (k : Fin (n + 1)) :
    ∑ x ∈ C.positiveGaps k, C.gap k x = 2 * π := by
  rw [← C.sum_gap k]
  exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => (C.notMem_positiveGaps k x).mp hx

theorem exists_mem_positiveGaps_vertex_eq (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    ∃ y ∈ C.positiveGaps k, C.vertex k y = C.vertex k x :=
  BoundaryRun.exists_mem_eq_of_eq_succ (C.vertex k) (C.positiveGaps_nonempty k)
    (fun i hi => (C.vertex_eq_succ_iff k i).mpr ((C.notMem_positiveGaps k i).mp hi)) x

theorem entry_mem_positiveGaps {k : Fin (n + 1)} (hk : k ≠ 0) :
    C.entry k ∈ C.positiveGaps k := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk
  exact (C.mem_positiveGaps _ _).mpr (C.separator_gaps_mem j).2.1

theorem exit_mem_positiveGaps {k : Fin (n + 1)} (hk : k ≠ Fin.last n) :
    C.exit k ∈ C.positiveGaps k := by
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
  exact (C.mem_positiveGaps _ _).mpr (C.separator_gaps_mem j).1.1

theorem survivingCell_entry_mem_positiveGaps (b : Fin D.blockCount) :
    C.entry (D.survivingCell b.succ) ∈ C.positiveGaps (D.survivingCell b.succ) := by
  rw [D.survivingCell_succ]
  exact C.entry_mem_positiveGaps (Fin.succ_ne_zero _)

theorem survivingCell_exit_mem_positiveGaps (b : Fin D.blockCount) :
    C.exit (D.survivingCell b.castSucc) ∈ C.positiveGaps (D.survivingCell b.castSucc) := by
  rw [D.survivingCell_castSucc]
  exact C.exit_mem_positiveGaps (Fin.castSucc_ne_last _)

theorem positiveGaps_of_notMem {k : Fin (n + 1)} (hk : k ∉ range D.survivingCell) :
    C.positiveGaps k = {C.entry k, C.exit k} := by
  have he := C.entry_mem_positiveGaps (k := k) fun h =>
    hk ⟨_, D.survivingCell_zero.trans h.symm⟩
  have hx := C.exit_mem_positiveGaps (k := k) fun h =>
    hk ⟨_, D.survivingCell_last.trans h.symm⟩
  ext x
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_contra! hn
    exact (C.notMem_positiveGaps k x).mpr (C.zero_outer_gaps_of_notMem hk x hn.1 hn.2) h
  · rintro (rfl | rfl)
    exacts [he, hx]

theorem card_positiveGaps_of_notMem {k : Fin (n + 1)} (hk : k ∉ range D.survivingCell) :
    (C.positiveGaps k).card = 2 := by
  rw [C.positiveGaps_of_notMem hk, Finset.card_pair (C.entry_ne_exit k)]

theorem three_le_card_positiveGaps_of_notMem_line {k : Fin (n + 1)}
    {a t : D.boundary.CellVertex k} (ha : a ∈ C.positiveGaps k)
    (ht : C.vertex k t ∉ line[ℝ, C.vertex k a, C.vertex k (a + 1)]) :
    3 ≤ (C.positiveGaps k).card := by
  obtain ⟨b, hb, eb⟩ := C.exists_mem_positiveGaps_vertex_eq k (a + 1)
  obtain ⟨c, hc, ec⟩ := C.exists_mem_positiveGaps_vertex_eq k t
  have hab := (C.mem_positiveGaps_iff_vertex_ne k a).mp ha
  rw [← eb] at hab
  rw [C.vertex_mem_chord_line_iff, Sym2.mem_iff, not_or, ← eb, ← ec] at ht
  exact Finset.two_lt_card_iff.mpr ⟨c, a, b, hc, ha, hb,
    fun h => ht.1 (congrArg _ h), fun h => ht.2 (congrArg _ h), fun h => hab (congrArg _ h)⟩

theorem three_le_card_positiveGaps_zero : 3 ≤ (C.positiveGaps 0).card := by
  have hn : Fin.last n ≠ 0 := Fin.val_ne_zero_iff.mp D.pos.ne'
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hn.symm
  have he := C.exit_endpoints j
  rw [hj] at he
  apply C.three_le_card_positiveGaps_of_notMem_line (t := C.entry 0)
    (C.exit_mem_positiveGaps hn.symm)
  rw [C.source_eq, he.1, he.2]
  exact (D.separator j).terminals_notMem.1

theorem three_le_card_positiveGaps_last : 3 ≤ (C.positiveGaps (Fin.last n)).card := by
  have hn : Fin.last n ≠ 0 := Fin.val_ne_zero_iff.mp D.pos.ne'
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hn
  have he := C.entry_endpoints j
  rw [hj] at he
  apply C.three_le_card_positiveGaps_of_notMem_line (t := C.exit (Fin.last n))
    (C.entry_mem_positiveGaps hn)
  rw [C.target_eq, he.1, he.2, AffineSubspace.affineSpan_pair_comm]
  exact (D.separator j).terminals_notMem.2

theorem three_le_card_positiveGaps_survivingCell (k : Fin (D.blockCount + 1)) :
    3 ≤ (C.positiveGaps (D.survivingCell k)).card := by
  by_cases hs : k = 0
  · rw [hs, D.survivingCell_zero]
    exact C.three_le_card_positiveGaps_zero
  by_cases ht : k = Fin.last _
  · rw [ht, D.survivingCell_last]
    exact C.three_le_card_positiveGaps_last
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hs
  obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.mpr ht
  have he := C.survivingCell_exit_mem_positiveGaps b
  rw [hb] at he
  obtain ⟨x, hxa, hxb, hx⟩ := C.survivingCell_pos_outer_gap hb.symm
  exact Finset.two_lt_card_iff.mpr ⟨x, _, _, (C.mem_positiveGaps _ _).mpr hx,
    C.survivingCell_entry_mem_positiveGaps a, he, hxa, hxb, C.entry_ne_exit _⟩

theorem three_le_card_positiveGaps_iff (k : Fin (n + 1)) :
    3 ≤ (C.positiveGaps k).card ↔ k ∈ range D.survivingCell := by
  constructor
  · intro h
    by_contra hn
    rw [C.card_positiveGaps_of_notMem hn] at h
    exact Nat.not_succ_le_self _ h
  · rintro ⟨i, rfl⟩
    exact C.three_le_card_positiveGaps_survivingCell i

end CellLimits

end DelaunayDirect.SaturatedPrice
