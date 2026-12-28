module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTriangleScore

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set

variable {V : Type*} {G : DevelopedGraph V} {p q : V} {S T : ℂ} {n N : ℕ}

namespace TrianglePath.InGraph

variable {P : TrianglePath S T n} (I : P.InGraph G p q)

def third (j : Fin n) : V := I.index j.succ (P.entryOrder j 2)

def Fresh : Prop := ∀ j, I.third j ∉ ⋃ i < j.succ, range (I.index i)

theorem index_injective (i : Fin (n + 1)) : Function.Injective (I.index i) := by
  intro k l h
  exact by_contra fun hkl => (I.edge i k l hkl).ne h

theorem range_retained :
    range (Sum.elim (I.index 0) I.third) = ⋃ i, range (I.index i) := by
  rw [Set.Sum.elim_range]
  apply Subset.antisymm
  · rintro _ (⟨k, rfl⟩ | ⟨j, rfl⟩)
    · exact mem_iUnion.mpr ⟨0, k, rfl⟩
    · exact mem_iUnion.mpr ⟨j.succ, P.entryOrder j 2, rfl⟩
  · refine iUnion_subset fun i => ?_
    induction i using Fin.induction with
    | zero => exact subset_union_left
    | succ j ih =>
      rintro _ ⟨k, rfl⟩
      obtain ⟨l, rfl⟩ := (P.entryOrder j).surjective k
      by_cases hl : l = 2
      · subst l
        exact .inr ⟨j, rfl⟩
      · rw [I.compatible j l hl]
        exact ih (mem_range_self _)

variable {I}

theorem Fresh.ne_third (hf : I.Fresh) {i : Fin (n + 1)} {j : Fin n}
    (hi : i < j.succ) (k : Fin 3) : I.index i k ≠ I.third j :=
  fun he => hf j (mem_iUnion₂_of_mem hi ⟨k, he⟩)

theorem Fresh.third_injective (hf : I.Fresh) : Function.Injective I.third := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (hf.ne_third (Fin.succ_lt_succ_iff.mpr h) (P.entryOrder i 2) he).elim
  · exact h
  · exact (hf.ne_third (Fin.succ_lt_succ_iff.mpr h) (P.entryOrder j 2) he.symm).elim

theorem Fresh.retained_injective (hf : I.Fresh) :
    Function.Injective (Sum.elim (I.index 0) I.third) :=
  (I.index_injective 0).sumElim hf.third_injective fun k j => hf.ne_third j.succ_pos k

theorem Fresh.ncard_retained (hf : I.Fresh) :
    (⋃ i, range (I.index i)).ncard = n + 3 := by
  rw [← I.range_retained, ncard_range_of_injective hf.retained_injective,
    Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.add_comm]

theorem Fresh.size_le_card [Finite V] (hf : I.Fresh) : n + 3 ≤ Nat.card V :=
  hf.ncard_retained.symm.trans_le (ncard_le_card _)

end TrianglePath.InGraph

namespace DevelopedGraph

def StraightLiftCases (G : DevelopedGraph V) (p q : V) : Prop :=
  G.graph.Adj p q ∨
    ∃ (n : ℕ) (P : TrianglePath (G.point p) (G.point q) n) (I : P.InGraph G p q),
      P.Legal ∧ I.Fresh

namespace StraightLiftCases

variable [Finite V] (h : G.StraightLiftCases p q)
include h

theorem score_le_auxiliarySupremum (hne : G.point p ≠ G.point q) (hN : Nat.card V ≤ N)
    (hw : weakPrices.Nonempty) (M : ℕ) :
    G.score p q ≤ auxiliarySupremum M ((6 * M + 1) * N) := by
  rcases h with e | ⟨_, _, I, hl, hf⟩
  · exact G.score_le_auxiliarySupremum_of_adj hne e hw M _
  · exact I.score_le_auxiliarySupremum hl (hf.size_le_card.trans hN) hw M

end StraightLiftCases

end DevelopedGraph

def polygonScale (j : ℕ) : ℕ := 2 ^ (2 ^ (10 * j))

def initialBudget (j M : ℕ) : ℕ := (6 * M + 1) * polygonScale j ^ 9

theorem polygonScale_pos (j : ℕ) : 0 < polygonScale j :=
  pow_pos (by decide) _

theorem ne_of_polygon_cutoff {j : ℕ} {x y : ℂ}
    (h : (polygonScale j : ℝ) / 100 ≤ dist x y) : x ≠ y :=
  dist_pos.mp ((div_pos (Nat.cast_pos.mpr (polygonScale_pos j)) (by norm_num)).trans_le h)

def HasScoreLifts (j : ℕ) (scores : Set ℝ) : Prop :=
  ∀ a ∈ scores, ∃ (V : Type) (_ : Finite V) (G : DevelopedGraph V) (p q : V),
    Nat.card V ≤ polygonScale j ^ 9 ∧
    (polygonScale j : ℝ) / 100 ≤ dist (G.point p) (G.point q) ∧
    G.StraightLiftCases p q ∧ G.score p q = a

namespace HasScoreLifts

variable {j : ℕ} {scores : Set ℝ} (h : HasScoreLifts j scores)
include h

theorem mem_upperBounds (hw : weakPrices.Nonempty) (M : ℕ) :
    auxiliarySupremum M (initialBudget j M) ∈ upperBounds (insert 1 scores) := by
  rintro a (rfl | ha)
  · exact one_le_auxiliarySupremum (bddAbove_auxiliaryDistances hw M _)
  obtain ⟨V, hV, G, p, q, hN, hD, hl, rfl⟩ := h a ha
  exact hl.score_le_auxiliarySupremum (ne_of_polygon_cutoff hD) hN hw M

theorem sSup_le_auxiliarySupremum (hw : weakPrices.Nonempty) (M : ℕ) :
    sSup (insert 1 scores) ≤ auxiliarySupremum M (initialBudget j M) :=
  csSup_le (insert_nonempty _ _) (h.mem_upperBounds hw M)

end HasScoreLifts

variable {W : ℕ → ℝ} {scores : ℕ → Set ℝ} {j : ℕ}

theorem level_le_auxiliarySupremum
    (hW : ∀ j ≥ 32, W j = sSup (insert 1 (scores j)))
    (hlift : ∀ j ≥ 32, HasScoreLifts j (scores j))
    (hw : weakPrices.Nonempty) (hj : 32 ≤ j) (M : ℕ) :
    W j ≤ auxiliarySupremum M (initialBudget j M) :=
  (hW j hj).trans_le ((hlift j hj).sSup_le_auxiliarySupremum hw M)

end DelaunayDirect.SaturatedPrice
