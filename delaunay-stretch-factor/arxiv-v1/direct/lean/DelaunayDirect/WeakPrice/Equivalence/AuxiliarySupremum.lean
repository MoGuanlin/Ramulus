module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTieSuppression
import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set

variable {M b B n N : ℕ} {r U : ℝ}

def auxiliaryDistances (M b : ℕ) : Set ℝ :=
  insert 1 {d | ∃ (n : ℕ) (T : AuxiliaryTest n), T.boundary.charge M ≤ b ∧ T.distance = d}

def auxiliarySupremum (M b : ℕ) : ℝ := sSup (auxiliaryDistances M b)

@[simp] theorem one_mem_auxiliaryDistances (M b : ℕ) : 1 ∈ auxiliaryDistances M b :=
  .inl rfl

theorem auxiliaryDistances_nonempty (M b : ℕ) : (auxiliaryDistances M b).Nonempty :=
  ⟨1, one_mem_auxiliaryDistances M b⟩

theorem AuxiliaryTest.distance_mem_auxiliaryDistances (T : AuxiliaryTest n)
    (h : T.boundary.charge M ≤ b) : T.distance ∈ auxiliaryDistances M b :=
  .inr ⟨n, T, h, rfl⟩

@[simp] theorem auxiliaryDistances_zero (M : ℕ) : auxiliaryDistances M 0 = {1} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr (one_mem_auxiliaryDistances M 0))
  rintro _ (rfl | ⟨_, T, h, _⟩)
  · exact rfl
  · exact absurd h (T.boundary.charge_pos M).not_ge

@[simp] theorem auxiliarySupremum_zero (M : ℕ) : auxiliarySupremum M 0 = 1 := by
  rw [auxiliarySupremum, auxiliaryDistances_zero, csSup_singleton]

theorem auxiliaryDistances_mono (M : ℕ) : Monotone (auxiliaryDistances M) := by
  rintro b B hb _ (rfl | ⟨_, T, h, rfl⟩)
  · exact one_mem_auxiliaryDistances M B
  · exact T.distance_mem_auxiliaryDistances (h.trans hb)

theorem mem_upperBounds_auxiliaryDistances_iff :
    U ∈ upperBounds (auxiliaryDistances M b) ↔
      1 ≤ U ∧ ∀ {n : ℕ} (T : AuxiliaryTest n), T.boundary.charge M ≤ b → T.distance ≤ U := by
  constructor
  · intro h
    exact ⟨h (one_mem_auxiliaryDistances M b), fun T hT =>
      h (T.distance_mem_auxiliaryDistances hT)⟩
  · rintro ⟨h₁, h⟩ _ (rfl | ⟨_, T, hT, rfl⟩)
    · exact h₁
    · exact h T hT

theorem isLUB_auxiliarySupremum (hb : BddAbove (auxiliaryDistances M b)) :
    IsLUB (auxiliaryDistances M b) (auxiliarySupremum M b) :=
  isLUB_csSup (auxiliaryDistances_nonempty M b) hb

theorem one_le_auxiliarySupremum (hb : BddAbove (auxiliaryDistances M b)) :
    1 ≤ auxiliarySupremum M b :=
  le_csSup hb (one_mem_auxiliaryDistances M b)

theorem AuxiliaryTest.distance_le_auxiliarySupremum (T : AuxiliaryTest n)
    (h : T.boundary.charge M ≤ b) (hb : BddAbove (auxiliaryDistances M b)) :
    T.distance ≤ auxiliarySupremum M b :=
  le_csSup hb (T.distance_mem_auxiliaryDistances h)

theorem auxiliarySupremum_mono (h : b ≤ B) (hB : BddAbove (auxiliaryDistances M B)) :
    auxiliarySupremum M b ≤ auxiliarySupremum M B :=
  csSup_le_csSup hB (auxiliaryDistances_nonempty M b) (auxiliaryDistances_mono M h)

theorem exists_test_of_lt_auxiliarySupremum (hr : 1 ≤ r) (hlt : r < auxiliarySupremum M b) :
    ∃ (n : ℕ) (T : AuxiliaryTest n), T.boundary.charge M ≤ b ∧ r < T.distance := by
  obtain ⟨d, hd, hrd⟩ := exists_lt_of_lt_csSup (auxiliaryDistances_nonempty M b) hlt
  rcases hd with rfl | ⟨n, T, hT, rfl⟩
  · exact absurd hrd hr.not_gt
  · exact ⟨n, T, hT, hrd⟩

theorem isLUB_testDistances_ge (hb : BddAbove (auxiliaryDistances M b))
    (hr : 1 ≤ r) (hlt : r < auxiliarySupremum M b) :
    IsLUB {d | ∃ (n : ℕ) (T : AuxiliaryTest n),
      T.boundary.charge M ≤ b ∧ r ≤ T.distance ∧ T.distance = d} (auxiliarySupremum M b) := by
  obtain ⟨n, T, hT, ht⟩ := exists_test_of_lt_auxiliarySupremum hr hlt
  refine (isLUB_auxiliarySupremum hb).of_isCofinalFor ?_ ?_
  · rintro _ ⟨_, A, hA, _, rfl⟩
    exact A.distance_mem_auxiliaryDistances hA
  · intro d hd
    rcases le_or_gt d r with h | h
    · exact ⟨_, ⟨n, T, hT, ht.le, rfl⟩, h.trans ht.le⟩
    rcases hd with rfl | ⟨m, A, hA, rfl⟩
    · exact absurd h hr.not_gt
    · exact ⟨_, ⟨m, A, hA, h.le, rfl⟩, le_rfl⟩

def AuxiliaryDevelopment.WeaklyLegal (D : AuxiliaryDevelopment n) : Prop :=
  ∀ i, D.exitAngle i + D.entryAngle i ≤ π

def weaklyLegalDistances (M b : ℕ) : Set ℝ :=
  insert 1 {d | ∃ (n : ℕ) (D : AuxiliaryDevelopment n), D.WeaklyLegal ∧
    D.boundary.charge M ≤ b ∧ D.boundary.terminalDistance D.develop = d}

theorem auxiliaryDistances_subset_weaklyLegalDistances (M b : ℕ) :
    auxiliaryDistances M b ⊆ weaklyLegalDistances M b := by
  rintro _ (rfl | ⟨n, T, hT, rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨n, T.toAuxiliaryDevelopment, fun i => (T.strictlyLegal i).le, hT, rfl⟩

theorem isCofinalFor_auxiliaryDistances (M b : ℕ) :
    IsCofinalFor (weaklyLegalDistances M b) (auxiliaryDistances M b) := by
  rintro _ (rfl | ⟨_, D, h, hD, rfl⟩)
  · exact ⟨1, one_mem_auxiliaryDistances M b, le_rfl⟩
  · obtain ⟨_, _, T, ⟨s⟩⟩ := D.exists_tieSuppression h
    exact ⟨_, T.distance_mem_auxiliaryDistances ((s.charge_le M).trans hD), s.terminalDistance_le⟩

theorem upperBounds_weaklyLegalDistances (M b : ℕ) :
    upperBounds (weaklyLegalDistances M b) = upperBounds (auxiliaryDistances M b) :=
  Set.Subset.antisymm (upperBounds_mono_set (auxiliaryDistances_subset_weaklyLegalDistances M b))
    (upperBounds_mono_of_isCofinalFor (isCofinalFor_auxiliaryDistances M b))

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem terminalDistance_le_auxiliarySupremum (h : D.WeaklyLegal)
    (hD : D.boundary.charge M ≤ b) (hb : BddAbove (auxiliaryDistances M b)) :
    D.boundary.terminalDistance D.develop ≤ auxiliarySupremum M b := by
  have hu := (isLUB_auxiliarySupremum hb).1
  rw [← upperBounds_weaklyLegalDistances] at hu
  exact hu (.inr ⟨n, D, h, hD, rfl⟩)

theorem terminalDistance_le_auxiliarySupremum_of_size (h : D.WeaklyLegal)
    (hs : D.boundary.L + D.boundary.U ≤ N)
    (hb : BddAbove (auxiliaryDistances M ((6 * M + 1) * N))) :
    D.boundary.terminalDistance D.develop ≤ auxiliarySupremum M ((6 * M + 1) * N) :=
  D.terminalDistance_le_auxiliarySupremum h
    (D.boundary.charge_le_budget M (D.boundary.cells_le_steps.trans hs) hs) hb

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
