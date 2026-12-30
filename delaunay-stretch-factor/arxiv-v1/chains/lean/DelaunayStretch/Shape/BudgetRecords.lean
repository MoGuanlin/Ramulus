module

public import DelaunayStretch.Criticality.SignedRestriction
public import DelaunayStretch.Transfer
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter
open scoped Real Topology

variable {m n k : ℕ}

namespace DiskChain.Admissible

variable {C : DiskChain n} {marks : Finset (Fin (n + 1))} (h : C.Admissible m marks)
include h

theorem mono (hm : m ≤ k) : C.Admissible k marks :=
  ⟨h.eligible, h.ordinary.trans hm, h.marked⟩

theorem first_ordinary : 0 ∉ marks := fun hi => (h.eligible 0 hi).1 rfl

theorem last_ordinary : Fin.last n ∉ marks := fun hi => (h.eligible _ hi).2.1 rfl

theorem one_le_budget : 1 ≤ m :=
  (Finset.one_le_card.mpr ⟨0, Finset.mem_compl.mpr h.first_ordinary⟩).trans h.ordinary

theorem ratio_mem_budgetRatios : C.P / C.L ∈ budgetRatios m := ⟨n, C, marks, h, rfl⟩

end DiskChain.Admissible

theorem chainRatios_subset_budgetRatios (m : ℕ) : chainRatios m ⊆ budgetRatios m := by
  rintro _ ⟨n, C, hn, rfl⟩
  exact (C.admissible_empty.mono hn).ratio_mem_budgetRatios

theorem budgetRatios_subset_chainRatios (m : ℕ) : budgetRatios m ⊆ chainRatios (m + 2) := by
  rintro _ ⟨n, C, marks, h, rfl⟩
  exact C.ratio_mem_chainRatios h.count_le

theorem bddAbove_budgetRatios (m : ℕ) : BddAbove (budgetRatios m) :=
  (bddAbove_chainRatios (m + 2)).mono (budgetRatios_subset_chainRatios m)

theorem pi_div_two_mem_budgetRatios (hm : 1 ≤ m) : π / 2 ∈ budgetRatios m :=
  chainRatios_subset_budgetRatios m (pi_div_two_mem_chainRatios hm)

theorem isLUB_budgetRatios (hm : 1 ≤ m) : IsLUB (budgetRatios m) (B_m m) :=
  isLUB_csSup ⟨_, pi_div_two_mem_budgetRatios hm⟩ (bddAbove_budgetRatios m)

theorem R_n_le_B_m (hm : 1 ≤ m) : R_n m ≤ B_m m :=
  (isLUB_chainRatios hm).mono (isLUB_budgetRatios hm) (chainRatios_subset_budgetRatios m)

theorem DiskChain.Admissible.P_le_B_m_mul_L {C : DiskChain n} {marks : Finset (Fin (n + 1))}
    (h : C.Admissible m marks) : C.P ≤ B_m m * C.L :=
  (div_le_iff₀ C.L_pos).mp ((isLUB_budgetRatios h.one_le_budget).1 h.ratio_mem_budgetRatios)

def cappedBudgetRatios (m k : ℕ) : Set ℝ :=
  {r | ∃ (n : ℕ) (C : DiskChain n) (marks : Finset (Fin (n + 1))),
    C.Admissible m marks ∧ n + 1 ≤ k ∧ C.P / C.L = r}

def cappedBudget (m k : ℕ) : ℝ := sSup (cappedBudgetRatios m k)

theorem DiskChain.Admissible.ratio_mem_cappedBudgetRatios {C : DiskChain n}
    {marks : Finset (Fin (n + 1))} (h : C.Admissible m marks) (hk : n + 1 ≤ k) :
    C.P / C.L ∈ cappedBudgetRatios m k := ⟨n, C, marks, h, hk, rfl⟩

theorem cappedBudgetRatios_subset (m k : ℕ) : cappedBudgetRatios m k ⊆ budgetRatios m := by
  rintro _ ⟨n, C, marks, h, _, rfl⟩
  exact h.ratio_mem_budgetRatios

theorem bddAbove_cappedBudgetRatios (m k : ℕ) : BddAbove (cappedBudgetRatios m k) :=
  (bddAbove_budgetRatios m).mono (cappedBudgetRatios_subset m k)

theorem monotone_cappedBudgetRatios (m : ℕ) : Monotone (cappedBudgetRatios m) := by
  rintro i j hij _ ⟨n, C, marks, h, hi, rfl⟩
  exact h.ratio_mem_cappedBudgetRatios (hi.trans hij)

theorem cappedBudgetRatios_eq_budgetRatios (hk : m + 2 ≤ k) :
    cappedBudgetRatios m k = budgetRatios m := by
  refine Set.Subset.antisymm (cappedBudgetRatios_subset m k) ?_
  rintro _ ⟨n, C, marks, h, rfl⟩
  exact h.ratio_mem_cappedBudgetRatios (h.count_le.trans hk)

theorem cappedBudgetRatios_eq_chainRatios (hk : k ≤ m) :
    cappedBudgetRatios m k = chainRatios k := by
  ext r
  constructor
  · rintro ⟨n, C, marks, _, hn, rfl⟩
    exact C.ratio_mem_chainRatios hn
  · rintro ⟨n, C, hn, rfl⟩
    exact (C.admissible_empty.mono (hn.trans hk)).ratio_mem_cappedBudgetRatios hn

theorem cappedBudget_eq_R_n (hk : k ≤ m) : cappedBudget m k = R_n k := by
  rw [cappedBudget, cappedBudgetRatios_eq_chainRatios hk, R_n]

@[simp] theorem cappedBudget_zero (m : ℕ) : cappedBudget m 0 = 0 := by
  rw [cappedBudget_eq_R_n (Nat.zero_le m), R_n_zero]

theorem cappedBudget_one (hm : 1 ≤ m) : cappedBudget m 1 = π / 2 := by
  rw [cappedBudget_eq_R_n hm, R_n_one]

theorem pi_div_two_mem_cappedBudgetRatios (hm : 1 ≤ m) (hk : 1 ≤ k) :
    π / 2 ∈ cappedBudgetRatios m k := by
  apply monotone_cappedBudgetRatios m hk
  rw [cappedBudgetRatios_eq_chainRatios hm]
  exact isGreatest_chainRatios_one.1

theorem isLUB_cappedBudgetRatios (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsLUB (cappedBudgetRatios m k) (cappedBudget m k) :=
  isLUB_csSup ⟨_, pi_div_two_mem_cappedBudgetRatios hm hk⟩ (bddAbove_cappedBudgetRatios m k)

theorem cappedBudget_nonneg (m k : ℕ) : 0 ≤ cappedBudget m k := by
  apply Real.sSup_nonneg
  rintro _ ⟨n, C, marks, _, _, rfl⟩
  exact div_nonneg (C.L_pos.le.trans C.L_le_P) C.L_pos.le

theorem monotone_cappedBudget (m : ℕ) : Monotone (cappedBudget m) :=
  fun _ j hij => Real.sSup_le (fun _ hr =>
    le_csSup (bddAbove_cappedBudgetRatios m j) (monotone_cappedBudgetRatios m hij hr))
    (cappedBudget_nonneg m j)

theorem cappedBudget_eq_B_m_of_le (hk : m + 2 ≤ k) : cappedBudget m k = B_m m := by
  rw [cappedBudget, cappedBudgetRatios_eq_budgetRatios hk, B_m]

theorem cappedBudget_le_B_m (m k : ℕ) : cappedBudget m k ≤ B_m m :=
  (monotone_cappedBudget m (le_max_left k (m + 2))).trans_eq
    (cappedBudget_eq_B_m_of_le (le_max_right _ _))

theorem DiskChain.Admissible.P_le_cappedBudget_mul_L {C : DiskChain n}
    {marks : Finset (Fin (n + 1))} (h : C.Admissible m marks) (hk : n + 1 ≤ k) :
    C.P ≤ cappedBudget m k * C.L :=
  (div_le_iff₀ C.L_pos).mp (le_csSup (bddAbove_cappedBudgetRatios m k)
    (h.ratio_mem_cappedBudgetRatios hk))

def budgetCap (m : ℕ) : ℕ := sInf {k | cappedBudget m k = B_m m}

theorem isLeast_budgetCap (m : ℕ) :
    IsLeast {k | cappedBudget m k = B_m m} (budgetCap m) :=
  isLeast_csInf ⟨m + 2, cappedBudget_eq_B_m_of_le le_rfl⟩

theorem cappedBudget_budgetCap (m : ℕ) : cappedBudget m (budgetCap m) = B_m m :=
  (isLeast_budgetCap m).1

theorem cappedBudget_eq_B_m_iff : cappedBudget m k = B_m m ↔ budgetCap m ≤ k :=
  ⟨fun he => (isLeast_budgetCap m).2 he, fun hk =>
    (cappedBudget_le_B_m m k).antisymm
      ((cappedBudget_budgetCap m).symm.trans_le (monotone_cappedBudget m hk))⟩

theorem cappedBudget_lt_B_m_iff : cappedBudget m k < B_m m ↔ k < budgetCap m := by
  rw [lt_iff_le_and_ne, and_iff_right (cappedBudget_le_B_m m k),
    ne_eq, cappedBudget_eq_B_m_iff, not_le]

theorem DiskChain.Admissible.full_count_of_lt_cappedBudget {C : DiskChain n}
    {marks : Finset (Fin (n + 1))} (h : C.Admissible m marks) (hk : n + 1 ≤ k)
    (hr : cappedBudget m (k - 1) < C.P / C.L) : n + 1 = k := by
  refine hk.eq_or_lt.resolve_right fun hlt => hr.not_ge ?_
  exact (div_le_iff₀ C.L_pos).mpr (h.P_le_cappedBudget_mul_L (by omega))

theorem DiskChain.Admissible.budgetCap_le_count {C : DiskChain n}
    {marks : Finset (Fin (n + 1))} (h : C.Admissible m marks) (hr : B_m m ≤ C.P / C.L) :
    budgetCap m ≤ n + 1 :=
  cappedBudget_eq_B_m_iff.mp ((cappedBudget_le_B_m m _).antisymm
    (hr.trans ((div_le_iff₀ C.L_pos).mpr (h.P_le_cappedBudget_mul_L le_rfl))))

theorem mem_cappedBudgetRatios_iff_full_count {r : ℝ} (hr : cappedBudget m n < r) :
    r ∈ cappedBudgetRatios m (n + 1) ↔
      ∃ (C : DiskChain n) (marks : Finset (Fin (n + 1))), C.Admissible m marks ∧ C.P / C.L = r := by
  constructor
  · rintro ⟨k, C, marks, ha, hk, rfl⟩
    have he := Nat.succ.inj (ha.full_count_of_lt_cappedBudget hk hr)
    subst k
    exact ⟨C, marks, ha, rfl⟩
  · rintro ⟨C, marks, ha, rfl⟩
    exact ha.ratio_mem_cappedBudgetRatios le_rfl

theorem exists_budget_maximizing (hm : 1 ≤ m) (hcap : n + 1 = budgetCap m) :
    ∃ (C : ℕ → DiskChain n) (marks : ℕ → Finset (Fin (n + 1))),
      (∀ i, (C i).Admissible m (marks i)) ∧ (∀ i, cappedBudget m n < (C i).P / (C i).L) ∧
      Monotone (fun i => (C i).P / (C i).L) ∧
      Tendsto (fun i => (C i).P / (C i).L) atTop (𝓝 (B_m m)) := by
  have hs := isLUB_cappedBudgetRatios hm (Nat.succ_pos n)
  rw [cappedBudget_eq_B_m_iff.mpr hcap.ge] at hs
  obtain ⟨a, ha, h₀⟩ := (lt_isLUB_iff hs).mp (cappedBudget_lt_B_m_iff.mpr hcap.le)
  obtain ⟨u, hu, _, ht, hmem⟩ :=
    (hs.inter_Ici_of_mem ha).exists_seq_monotone_tendsto ⟨a, ha, le_rfl⟩
  have habove (i : ℕ) : cappedBudget m n < u i := h₀.trans_le (hmem i).2
  choose C marks hadm he using fun i =>
    (mem_cappedBudgetRatios_iff_full_count (habove i)).mp (hmem i).1
  refine ⟨C, marks, hadm, fun i => (habove i).trans_eq (he i).symm, ?_⟩
  rw [funext he]
  exact ⟨hu, ht⟩

end DelaunayStretch
