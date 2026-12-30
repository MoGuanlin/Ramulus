module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryJourneyGraph
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySupremum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j : Fin (n + 1)}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex} (P : D.TransversePortion i j p x y)

local notation "m" => (j.val - i.val)
local notation "ends" => ({0, Fin.last m} : Finset (Fin (m + 1)))

theorem entry_indices {k : Fin (m + 1)} (hk : k ≠ 0) :
    (P.development.cell k).entry = (D.cell (P.cellIndex k)).entry ∧
    (P.development.cell k).lowerStart = (D.cell (P.cellIndex k)).lowerStart := by
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
  refine ⟨P.entry_internal r, ?_⟩
  simp only [P.cellIndex_succ, AuxiliaryCell.lowerStart, ← Fin.succ_castSucc,
    d_internal, Option.elim_some]
  exact congrArg (· + 1) (P.entry_internal r)

theorem exit_indices {k : Fin (m + 1)} (hk : k ≠ Fin.last m) :
    (P.development.cell k).exit = (D.cell (P.cellIndex k)).exit ∧
    (P.development.cell k).upperEnd = (D.cell (P.cellIndex k)).upperEnd := by
  obtain ⟨r, rfl⟩ := Fin.eq_castSucc_of_ne_last hk
  refine ⟨P.exit_internal r, ?_⟩
  simp only [P.cellIndex_castSucc, AuxiliaryCell.upperEnd, d_internal, Option.elim_some]
  exact congrArg (· + 1) (P.exit_internal r)

theorem steps_internal {k : Fin (m + 1)} (hl : k ≠ 0) (hr : k ≠ Fin.last m) :
    P.development.boundary.lowerSteps k = D.boundary.lowerSteps (P.cellIndex k) ∧
    P.development.boundary.upperSteps k = D.boundary.upperSteps (P.cellIndex k) := by
  obtain ⟨he, hL⟩ := P.entry_indices hl
  obtain ⟨hx, hU⟩ := P.exit_indices hr
  exact ⟨congrArg₂ BoundaryRun.steps hL hx, congrArg₂ BoundaryRun.steps hU he⟩

theorem chargeAt_internal (M : ℕ) {k : Fin (m + 1)} (hl : k ≠ 0) (hr : k ≠ Fin.last m) :
    P.development.boundary.chargeAt M k = D.boundary.chargeAt M (P.cellIndex k) := by
  obtain ⟨hL, hU⟩ := P.steps_internal hl hr
  exact congrArg₂ (BoundaryLists.cellCharge M) hL hU

private theorem entry_count (k : Fin (m + 1)) :
    (D.d (P.cellIndex k).castSucc).isSome.toNat =
      (P.development.d k.castSucc).isSome.toNat +
        (if k = 0 then (D.d i.castSucc).isSome.toNat else 0) := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
  · simp
  · simp [d_internal]

private theorem exit_count (k : Fin (m + 1)) :
    (D.d (P.cellIndex k).succ).isSome.toNat =
      (P.development.d k.succ).isSome.toNat +
        (if k = Fin.last m then (D.d j.succ).isSome.toNat else 0) := by
  rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
  · simp [d_internal]
  · simp

theorem steps_total (k : Fin (m + 1)) :
    P.development.boundary.lowerSteps k + P.development.boundary.upperSteps k =
      D.boundary.lowerSteps (P.cellIndex k) + D.boundary.upperSteps (P.cellIndex k) +
        (if k = 0 then (D.d i.castSucc).isSome.toNat else 0) +
        (if k = Fin.last m then (D.d j.succ).isSome.toNat else 0) := by
  have h := (P.development.cell k).steps_total
  change _ = (D.cell (P.cellIndex k)).n + 1 at h
  rw [← (D.cell (P.cellIndex k)).steps_total, AuxiliaryCell.separatorCount,
    AuxiliaryCell.separatorCount, P.entry_count, P.exit_count] at h
  dsimp only [boundary]
  omega

theorem sum_steps_eq (s : Finset (Fin (m + 1))) (hl : 0 ∈ s) (hr : Fin.last m ∈ s) :
    (∑ k ∈ s, (P.development.boundary.lowerSteps k + P.development.boundary.upperSteps k)) =
      (∑ k ∈ s, (D.boundary.lowerSteps (P.cellIndex k) +
        D.boundary.upperSteps (P.cellIndex k))) +
        AuxiliaryCell.separatorCount (D.d i.castSucc) (D.d j.succ) := by
  simp only [P.steps_total, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hl,
    ite_eq_left hr, AuxiliaryCell.separatorCount, add_assoc]

theorem end_steps_le :
    (∑ k ∈ ends, (P.development.boundary.lowerSteps k + P.development.boundary.upperSteps k)) ≤
      (∑ k ∈ ends, (D.boundary.lowerSteps (P.cellIndex k) +
        D.boundary.upperSteps (P.cellIndex k))) + 2 := by
  rw [P.sum_steps_eq ends (by simp) (by simp)]
  refine add_le_add le_rfl ?_
  cases D.d i.castSucc <;> cases D.d j.succ <;> simp [AuxiliaryCell.separatorCount]

variable {M B' : ℕ}

theorem charge_lt_of_proper_block (hM : 3 ≤ M) (hm : m < n) :
    P.development.boundary.charge M < D.boundary.charge M := by
  refine D.boundary.charge_lt_of_proper_block P.development.boundary hM hm
    P.cellIndex.toEmbedding ends Finset.card_le_two P.end_steps_le ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact (P.chargeAt_internal M hk.1 hk.2).le

theorem test_charge_le_pred (h : D.StrictlyLegal) (hM : 3 ≤ M) (hm : m < n)
    (hB : D.boundary.charge M ≤ B') : (P.test h).boundary.charge M ≤ B' - 1 :=
  Nat.le_sub_one_of_lt ((P.charge_lt_of_proper_block hM hm).trans_le hB)

theorem test_distance_le_auxiliarySupremum_pred (h : D.StrictlyLegal) (hM : 3 ≤ M)
    (hm : m < n) (hB : D.boundary.charge M ≤ B')
    (hb : BddAbove (auxiliaryDistances M (B' - 1))) :
    (P.test h).distance ≤ auxiliarySupremum M (B' - 1) :=
  (P.test h).distance_le_auxiliarySupremum (P.test_charge_le_pred h hM hm hB) hb

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion
