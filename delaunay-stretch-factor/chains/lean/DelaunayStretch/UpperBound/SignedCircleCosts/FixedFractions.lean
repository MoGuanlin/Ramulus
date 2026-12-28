module

public import DelaunayStretch.UpperBound.SignedCircleCosts.MidpointProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Side

variable {n : ℕ} {A : DiskChain n} {i : Fin (n + 1)} {e : Fin (n + 2) → ℝ}

section

variable {a φ b ψ μ ν : ℝ}

theorem fraction_turn_reverse_iff :
    φ - ψ = ν * sin (π - b) - μ * sin (π - a) ↔
      ψ - φ = μ * sin a - ν * sin b := by
  rw [sin_pi_sub, sin_pi_sub, ← neg_sub ψ φ, ← neg_sub (μ * sin a) (ν * sin b), neg_inj]

theorem fraction_turn_reflect_iff :
    -ψ - -φ = -μ * sin a - -ν * sin b ↔ ψ - φ = μ * sin a - ν * sin b := by
  rw [neg_mul, neg_mul, neg_sub_neg, neg_sub_neg, ← neg_sub ψ φ,
    ← neg_sub (μ * sin a) (ν * sin b), neg_inj]

theorem fraction_turn_rotate_iff (τ : ℝ) :
    ψ + τ - (φ + τ) = μ * sin a - ν * sin b ↔ ψ - φ = μ * sin a - ν * sin b := by
  rw [add_sub_add_right_eq_sub]

theorem DiskGates.turn_iff_rail_difference (g : DiskGates A i a φ b ψ) :
    ψ - φ = μ * sin a - ν * sin b ↔
      A.rail i upper - A.rail i lower = 2 * A.h i.succ * ν - 2 * A.h i.castSucc * μ := by
  rw [g.rail_upper, g.rail_lower, ← g.entrance.width_eq, ← g.exit.width_eq,
    halfWidth, halfWidth]
  constructor
  · intro ht
    rw [ht]
    ring
  · intro hd
    apply mul_left_cancel₀ (A.disk i).radius_pos.ne'
    linarith only [hd]

end

def FractionTurns (A : DiskChain n) (e : Fin (n + 2) → ℝ) : Prop :=
  ∀ ⦃i a φ b ψ⦄, DiskGates A i a φ b ψ → ψ - φ = e i.castSucc * sin a - e i.succ * sin b

theorem fractionTurns_iff_prefix :
    FractionTurns A e ↔ ∀ j, A.d j = 2 * A.h j * e j := by
  constructor
  · intro ht j
    induction j using Fin.induction with
    | zero => simp [DiskChain.h]
    | succ i ih =>
      obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A i
      rw [A.d_succ, ih, g.turn_iff_rail_difference.mp (ht g), add_sub_cancel]
  · intro hd i a φ b ψ g
    apply g.turn_iff_rail_difference.mpr
    rw [← hd, ← hd, A.d_succ, add_sub_cancel_left]

theorem FractionTurns.terminal (ht : FractionTurns A e) :
    A.d (Fin.last (n + 1)) = 0 := by
  simpa [DiskChain.h] using fractionTurns_iff_prefix.mp ht (Fin.last (n + 1))

theorem FractionTurns.levelSign_eq (ht : FractionTurns A e) (k : Fin n) :
    levelSign A k.castSucc.succ = e k.castSucc.succ := by
  rw [levelSign, fractionTurns_iff_prefix.mp ht, DiskChain.h, mul_div_cancel₀ _ two_ne_zero,
    mul_div_cancel_left₀ _ (A.g_pos k).ne']

theorem fractionTurns_iff_levelSign (h₀ : e 0 = 0) (hN : e (Fin.last (n + 1)) = 0) :
    FractionTurns A e ↔ A.d (Fin.last (n + 1)) = 0 ∧ levelSign A = e := by
  constructor
  · intro ht
    refine ⟨ht.terminal, ?_⟩
    funext j
    cases j using Fin.cases with
    | zero => exact (levelSign_zero A).trans h₀.symm
    | succ i =>
      cases i using Fin.lastCases with
      | last => exact (levelSign_last A).trans hN.symm
      | cast k => exact ht.levelSign_eq k
  · rintro ⟨hend, rfl⟩ i a φ b ψ g
    exact g.turn hend

theorem abs_levelSign_le_one_iff (A : DiskChain n) (k : Fin n) :
    |levelSign A k.castSucc.succ| ≤ 1 ↔ |A.d k.castSucc.succ| ≤ A.g k.castSucc.succ := by
  rw [levelSign, DiskChain.h, mul_div_cancel₀ _ two_ne_zero, abs_div,
    abs_of_pos (A.g_pos k), div_le_one (A.g_pos k)]

theorem FractionTurns.gate_bound_iff (ht : FractionTurns A e) (k : Fin n) :
    |A.d k.castSucc.succ| ≤ A.g k.castSucc.succ ↔ |e k.castSucc.succ| ≤ 1 := by
  rw [← ht.levelSign_eq k, abs_levelSign_le_one_iff]

variable {a φ b ψ : Fin (n + 1) → ℝ} (g : ∀ i, DiskGates A i (a i) (φ i) (b i) (ψ i))
include g

theorem fractionTurns_iff_of_gates :
    FractionTurns A e ↔
      ∀ i, ψ i - φ i = e i.castSucc * sin (a i) - e i.succ * sin (b i) := by
  refine ⟨fun ht i => ht (g i), ?_⟩
  intro h i a' φ' b' ψ' g'
  exact g'.turn_iff_rail_difference.mpr ((g i).turn_iff_rail_difference.mp (h i))

theorem fractionTurns_iff_outward (j : Fin (n + 2)) :
    FractionTurns A e ↔
      (∀ i : Fin (n + 1), i.castSucc < j →
        φ i - ψ i = e i.succ * sin (π - b i) - e i.castSucc * sin (π - a i)) ∧
      (∀ i : Fin (n + 1), j < i.succ →
        ψ i - φ i = e i.castSucc * sin (a i) - e i.succ * sin (b i)) := by
  rw [fractionTurns_iff_of_gates g]
  simp only [fraction_turn_reverse_iff]
  refine ⟨fun ht => ⟨fun i _ => ht i, fun i _ => ht i⟩, ?_⟩
  rintro ⟨hl, hr⟩ i
  rcases lt_or_ge i.castSucc j with hi | hi
  · exact hl i hi
  · exact hr i (Fin.le_castSucc_iff.mp hi)

theorem FractionTurns.P_eq_sum_means (ht : FractionTurns A e)
    (he : ∀ k : Fin n, |e k.castSucc.succ| ≤ 1) :
    A.P = ∑ i, (A.disk i).radius * (b i - a i) :=
  SignedCircleCosts.P_eq_sum_means ht.terminal (fun k => (ht.gate_bound_iff k).mpr (he k)) g

theorem FractionTurns.P_eq_outward_means (ht : FractionTurns A e)
    (he : ∀ k : Fin n, |e k.castSucc.succ| ≤ 1) (j : Fin (n + 2)) :
    A.P = (∑ i : Fin (n + 1) with i.castSucc < j,
      (A.disk i).radius * (π - a i - (π - b i))) +
      ∑ i : Fin (n + 1) with j < i.succ, (A.disk i).radius * (b i - a i) := by
  rw [ht.P_eq_sum_means g he, sum_disk_terms_split _ j]
  simp only [sub_sub_sub_cancel_left]

end DelaunayStretch.SignedCircleCosts
