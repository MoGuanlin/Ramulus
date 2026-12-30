import DelaunayDirect.SaturatedTrials.PatternSymmetry

namespace DelaunayDirect.SaturatedTrials

open DirectModel

namespace Pattern.Strict

variable {m : ℕ} {P : Pattern m} (h : P.Strict)
  (hs : ∀ j : Fin m, (P j.castSucc).dst.IsSaturated ∧ (P j.succ).src.IsSaturated)

include h hs

theorem face_priced (f : Fin (m + 1)) :
    (P f).src.IsPriced ∧ (P f).dst.IsPriced := by
  constructor
  · cases f using Fin.cases with
    | zero => exact Or.inl h.isEntry
    | succ j => exact Or.inr (Or.inr (hs j).2)
  · cases f using Fin.lastCases with
    | last => exact Or.inr (Or.inl h.isExit)
    | cast j => exact Or.inr (Or.inr (hs j).1)

theorem isReduced_of_saturated {U : PhysWord} (hm : P.moves = U.moves) :
    U.IsReduced := by
  rw [PhysWord.IsReduced, ← hm]
  refine ⟨P.shape.2, P.forall_moves ?_ ?_⟩
  · exact fun f => ⟨h.decrease f, (h.faces f).residual, h.face_priced hs f⟩
  · exact fun j => ⟨h.increase j, hs j⟩

end Pattern.Strict

structure ReducedAttainment (V : ℝ) (U : PhysWord) : Prop where
  reduced : U.IsReduced
  above : V < ratio U
  minimal : IsLeast {n | ∃ W : PhysWord, faceCount W.moves = n ∧ ¬W.PassesAt V}
    (faceCount U.moves)
  greatest : IsGreatest {r | ∃ W : PhysWord, faceCount W.moves ≤ faceCount U.moves ∧ ratio W = r}
    (ratio U)

variable {V v : ℝ} {U W : PhysWord}

theorem Attainment.toReducedAttainment {k : ℕ} {P : Pattern (k - 1)}
    (h : Attainment V k v P U) (hr : U.IsReduced) : ReducedAttainment V U := by
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [h.ratio_eq]
    exact h.first.levels.1
  · rw [h.count]
    exact h.first.minimal
  · rw [h.count, h.ratio_eq]
    exact h.greatest_ratio

namespace ReducedAttainment

variable (h : ReducedAttainment V U)
include h

theorem fails : ¬U.PassesAt V :=
  mt (ratio_le_iff U).mpr h.above.not_ge

theorem sSup_eq :
    sSup {r | ∃ W : PhysWord, faceCount W.moves ≤ faceCount U.moves ∧ ratio W = r} =
      ratio U :=
  h.greatest.csSup_eq

theorem count_le_of_fails (hf : ¬W.PassesAt V) : faceCount U.moves ≤ faceCount W.moves :=
  h.minimal.2 ⟨W, rfl, hf⟩

theorem minimal_reduced :
    IsLeast {n | ∃ W : PhysWord, faceCount W.moves = n ∧ W.IsReduced ∧ ¬W.PassesAt V}
      (faceCount U.moves) := by
  refine ⟨⟨U, rfl, h.reduced, h.fails⟩, ?_⟩
  rintro _ ⟨W, rfl, _, hf⟩
  exact h.count_le_of_fails hf

end ReducedAttainment

theorem passes_of_faceCount_le_one (lo : 159 / 100 ≤ V) (hc : faceCount W.moves ≤ 1) :
    W.PassesAt V := by
  by_contra hf
  exact Nat.not_succ_le_self 1 ((two_le_faceCount lo hf).trans hc)

end DelaunayDirect.SaturatedTrials
