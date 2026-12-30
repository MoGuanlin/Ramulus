module

public import DelaunayStretch.Transfer
public import DelaunayStretch.UpperBound.Projections.BudgetBound
public import DelaunayStretch.UpperBound.Projections.WingSelection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch.UpperClosure

def AttainedWithShape (m : ℕ) (ρ : ℝ) : Prop :=
  ∃ (n : ℕ) (A : DiskChain n) (marks : Finset (Fin (n + 1))),
    A.Admissible m marks ∧ A.P / A.L = ρ ∧
    A.d (Fin.last (n + 1)) = 0 ∧
    (∀ j : Fin n, |A.d j.castSucc.succ| ≤ A.g j.castSucc.succ) ∧
    (∀ j : Fin n, j.castSucc ∉ marks → j.succ ∉ marks →
      |A.d j.castSucc.succ| = A.g j.castSucc.succ) ∧
    TwoAcuteContraction A

def HasShapedMaximizers : Prop :=
  ∀ m : ℕ, 1 ≤ m → (∃ r ∈ budgetRatios m, 159 / 100 < r) →
    ∃ ρ, IsGreatest (budgetRatios m) ρ ∧ AttainedWithShape m ρ

variable {m : ℕ} {ρ : ℝ}

theorem AttainedWithShape.mem (h : AttainedWithShape m ρ) : ρ ∈ budgetRatios m := by
  obtain ⟨n, A, marks, ha, he, _⟩ := h
  exact ⟨n, A, marks, ha, he⟩

theorem pi_div_two_mem_budgetRatios (hm : 1 ≤ m) : Real.pi / 2 ∈ budgetRatios m :=
  chainRatios_subset_budgetRatios m
    ⟨0, DiskChain.unitDiameter, hm, by rw [DiskChain.unitDiameter_P, DiskChain.unitDiameter_L]⟩

theorem isGreatest_budgetRatios_one : IsGreatest (budgetRatios 1) (Real.pi / 2) := by
  refine ⟨pi_div_two_mem_budgetRatios le_rfl, ?_⟩
  rintro _ ⟨n, A, marks, ha, rfl⟩
  have h₀ : 0 ∈ marksᶜ := Finset.mem_compl.mpr fun hi => (ha.eligible _ hi).1 rfl
  have hN : Fin.last n ∈ marksᶜ :=
    Finset.mem_compl.mpr fun hi => (ha.eligible _ hi).2.1 rfl
  have he := Finset.card_le_one_iff.mp ha.ordinary h₀ hN
  have hn : n = 0 := (congrArg Fin.val he).symm
  subst n
  exact (div_le_iff₀ A.L_pos).mpr A.P_one_le

theorem B_m_one : B_m 1 = Real.pi / 2 :=
  isGreatest_budgetRatios_one.csSup_eq

theorem isLUB_budgetRatios (hm : 1 ≤ m) : IsLUB (budgetRatios m) (B_m m) :=
  isLUB_csSup ⟨_, pi_div_two_mem_budgetRatios hm⟩ (bddAbove_budgetRatios m)

namespace HasShapedMaximizers

variable (H : HasShapedMaximizers)
include H

theorem bddAbove (m : ℕ) (hm : 1 ≤ m) : BddAbove (budgetRatios m) := by
  by_cases hi : ∃ r ∈ budgetRatios m, 159 / 100 < r
  · obtain ⟨_, hmax, _⟩ := H m hm hi
    exact hmax.bddAbove
  · exact ⟨159 / 100, fun r hr => le_of_not_gt fun h => hi ⟨r, hr, h⟩⟩

theorem attains (hm : 1 ≤ m) (hρ : 159 / 100 < B_m m) :
    AttainedWithShape m (B_m m) := by
  obtain ⟨ρ, hmax, ha⟩ := H m hm ((lt_isLUB_iff (isLUB_budgetRatios hm)).mp hρ)
  rwa [B_m, hmax.csSup_eq]

end HasShapedMaximizers

theorem hasShapedMaximizers_iff :
    HasShapedMaximizers ↔ ∀ m : ℕ, 1 ≤ m → BddAbove (budgetRatios m) ∧
      (159 / 100 < B_m m → AttainedWithShape m (B_m m)) := by
  constructor
  · exact fun H m hm => ⟨H.bddAbove m hm, H.attains hm⟩
  · rintro h m hm ⟨r, hr, ht⟩
    obtain ⟨hb, ha⟩ := h m hm
    have hs := ha (ht.trans_le (le_csSup hb hr))
    exact ⟨B_m m, ⟨hs.mem, fun _ hq => le_csSup hb hq⟩, hs⟩

theorem HasShapedMaximizers.of_two_le (h : ∀ m : ℕ, 2 ≤ m → BddAbove (budgetRatios m) ∧
    (159 / 100 < B_m m → AttainedWithShape m (B_m m))) : HasShapedMaximizers := by
  apply hasShapedMaximizers_iff.mpr
  intro m hm
  rcases hm.eq_or_lt with rfl | h₂
  · refine ⟨isGreatest_budgetRatios_one.bddAbove, fun ht => ?_⟩
    rw [B_m_one] at ht
    linarith only [ht, Real.pi_lt_d2]
  · exact h m h₂

theorem hasShapedMaximizers_iff_attainment :
    HasShapedMaximizers ↔ ∀ m : ℕ, 2 ≤ m → 159 / 100 < B_m m → AttainedWithShape m (B_m m) :=
  ⟨fun H _ hm => H.attains (one_le_two.trans hm),
    fun h => HasShapedMaximizers.of_two_le fun m hm => ⟨bddAbove_budgetRatios m, h m hm⟩⟩

variable {R : ODERootData} (C : UpperNumericCertificate R) (H : HasShapedMaximizers)
include C H

theorem budget_lt (m : ℕ) (hm : 1 ≤ m) : B_m m < R.U_star := by
  have hu : 159 / 100 < R.U_star := lt_trans (by norm_num) R.U_bracket.1
  apply lt_of_not_ge
  intro hρ
  obtain ⟨_, _, _, ha, hmax, hend, hg, hs, h⟩ := H.attains hm (hu.trans_le hρ)
  exact hρ.not_gt (budget_lt_of_maximizer C ha hmax hend hg hs h)

theorem strict_chain {n : ℕ} (A : DiskChain n) : A.P < R.U_star * A.L :=
  strict_chain_of_budgets (fun m _ => bddAbove_budgetRatios m) (budget_lt C H) A

theorem chain_inequality : ChainInequality R.U_star :=
  fun _ A => (strict_chain C H A).le

theorem delaunay_upper_bound : DelaunayUpperBound R.U_star :=
  (chain_inequality C H).delaunayUpperBound

omit H in
theorem delaunay_upper_bound_of_attainment
    (h : ∀ m : ℕ, 2 ≤ m → 159 / 100 < B_m m → AttainedWithShape m (B_m m)) :
    DelaunayUpperBound R.U_star :=
  delaunay_upper_bound C (hasShapedMaximizers_iff_attainment.mpr h)

end DelaunayStretch.UpperClosure
