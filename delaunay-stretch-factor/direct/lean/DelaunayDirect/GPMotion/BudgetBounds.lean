module

public import DelaunayDirect.GPMotion.BudgetSquare
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Choose

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Filter
open scoped Topology

variable {N : ℕ}

theorem sub_one_mem_upperBounds_budgetRatios (N : ℕ) :
    (N : ℝ) - 1 ∈ upperBounds (budgetRatios N) := by
  rintro _ ⟨S, D, s, t, _, hN, hne, rfl⟩
  have h := (div_le_iff₀ (dist_pos.mpr hne)).mpr (d_D_le_card_sub_one_mul_dist D s t)
  exact h.trans (sub_le_sub (Nat.cast_le.mpr hN) le_rfl)

theorem budgetRatios_bddAbove (N : ℕ) : BddAbove (budgetRatios N) :=
  ⟨_, sub_one_mem_upperBounds_budgetRatios N⟩

theorem forcedBudgetRatios_bddAbove (N : ℕ) : BddAbove (forcedBudgetRatios N) :=
  (budgetRatios_bddAbove N).mono (forcedBudgetRatios_subset_budgetRatios N)

open BudgetSquare in
theorem sqrt_two_mem_budgetRatios (hN : 4 ≤ N) : √2 ∈ budgetRatios N := by
  obtain ⟨D, _, _, _, hd⟩ := exists_refinement
  refine ⟨sites, D, east, west, by rw [card_sites]; decide, card_sites.trans_le hN,
    east_ne_west, ?_⟩
  rw [hd, diagonal_lengths.1, add_self_div_two]

open BudgetSquare in
theorem sqrt_two_mem_forcedBudgetRatios (hN : 4 ≤ N) : √2 ∈ forcedBudgetRatios N := by
  refine ⟨sites, east, west, noncollinear, by rw [card_sites]; decide, card_sites.trans_le hN,
    east_ne_west, ?_⟩
  rw [forced_distance, diagonal_lengths.1, add_self_div_two]

theorem forcedBudgetRatios_nonempty (hN : 4 ≤ N) : (forcedBudgetRatios N).Nonempty :=
  ⟨_, sqrt_two_mem_forcedBudgetRatios hN⟩

theorem C_N_le_sub_one (hN : 4 ≤ N) : C_N N ≤ (N : ℝ) - 1 :=
  csSup_le ⟨_, sqrt_two_mem_budgetRatios hN⟩ fun _ hr => sub_one_mem_upperBounds_budgetRatios N hr

theorem sqrt_two_le_C_N (hN : 4 ≤ N) : √2 ≤ C_N N :=
  le_csSup (budgetRatios_bddAbove N) (sqrt_two_mem_budgetRatios hN)

theorem one_lt_C_N (hN : 4 ≤ N) : 1 < C_N N :=
  Real.one_lt_sqrt_two.trans_le (sqrt_two_le_C_N hN)

theorem isLUB_forcedBudgetRatios (hN : 4 ≤ N) : IsLUB (forcedBudgetRatios N) (C_N N) := by
  rw [C_N_eq_sSup_forcedBudgetRatios]
  exact isLUB_csSup (forcedBudgetRatios_nonempty hN) (forcedBudgetRatios_bddAbove N)

structure ForcedQuery (N : ℕ) where
  sites : Finset Pt
  s : sites
  t : sites
  noncollinear : ¬Collinear ℝ (sites : Set Pt)
  card_ge : 3 ≤ sites.card
  card_le : sites.card ≤ N
  ne : s ≠ t

def ForcedQuery.ratio (q : ForcedQuery N) : ℝ :=
  forcedDist Subtype.val q.s q.t / dist q.s q.t

theorem ForcedQuery.ratio_mem (q : ForcedQuery N) : q.ratio ∈ forcedBudgetRatios N :=
  ⟨q.sites, q.s, q.t, q.noncollinear, q.card_ge, q.card_le, q.ne, rfl⟩

theorem ForcedQuery.ratio_le_C_N (q : ForcedQuery N) : q.ratio ≤ C_N N := by
  rw [C_N_eq_sSup_forcedBudgetRatios]
  exact le_csSup (forcedBudgetRatios_bddAbove N) q.ratio_mem

theorem forcedBudgetRatios_eq_range (N : ℕ) :
    forcedBudgetRatios N = Set.range (ForcedQuery.ratio (N := N)) := by
  ext r
  constructor
  · rintro ⟨S, s, t, hnc, h3, hN, hne, hr⟩
    exact ⟨⟨S, s, t, hnc, h3, hN, hne⟩, hr⟩
  · rintro ⟨q, rfl⟩
    exact q.ratio_mem

theorem exists_forcedQuery_seq (hN : 4 ≤ N) :
    ∃ q : ℕ → ForcedQuery N, Monotone (fun n => (q n).ratio) ∧
      Tendsto (fun n => (q n).ratio) atTop (𝓝 (C_N N)) := by
  obtain ⟨r, hm, _, ht, hr⟩ := (isLUB_forcedBudgetRatios hN).exists_seq_monotone_tendsto
    (forcedBudgetRatios_nonempty hN)
  have hw : ∀ n, ∃ q : ForcedQuery N, q.ratio = r n :=
    fun n => (forcedBudgetRatios_eq_range N).subset (hr n)
  choose q hq using hw
  refine ⟨q, ?_⟩
  rw [show (fun n => (q n).ratio) = r from funext hq]
  exact ⟨hm, ht⟩

end DelaunayDirect.GPMotion
