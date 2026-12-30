module

public import DelaunayChains.MaximalChain.PrefixDistances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n k : ℕ} {C : DiskChain n} {i : Fin (n + 1)} {s : Side}

theorem gate_lt_of_rail_zero (hz : C.rail i s = 0) :
    C.g i.castSucc < C.g i.succ + C.rail i (oppositeSide s) := by
  have hp : 0 < C.rail i (oppositeSide s) := by
    refine lt_of_le_of_ne (C.weight_nonneg (.rail i (oppositeSide s))) fun he => ?_
    apply not_both_rails_zero C i
    cases s
    · exact ⟨hz, he.symm⟩
    · exact ⟨he.symm, hz⟩
  have ht := dist_triangle (C.pos (tag i.castSucc s)) (C.pos (tag i.succ (oppositeSide s)))
    (C.pos (tag i.castSucc (oppositeSide s)))
  rw [dist_tag_opposite, (C.rail_eq_zero_iff i s).mp hz, dist_tag_opposite, dist_comm] at ht
  exact ht.trans_lt (add_lt_add_of_le_of_lt le_rfl (dist_lt_rail hp))

theorem prefixDist_succ_of_zero (hz : C.rail i s = 0) :
    prefixDist C i.succ s = prefixDist C i.castSucc s := by
  have hlt : prefixDist C i.castSucc s <
      prefixDist C i.castSucc (oppositeSide s) + C.rail i (oppositeSide s) + C.g i.succ := by
    linarith only [prefixDist_le_switch C i.castSucc s, gate_lt_of_rail_zero hz]
  rw [prefixDist_succ, hz, add_zero, min_eq_left hlt.le]

private theorem railSum_succ (C : DiskChain n) (i : Fin (n + 1)) (s : Side) :
    railSum C.weight s i.succ = railSum C.weight s i.castSucc + C.rail i s :=
  Fin.partialSum_succ _ i

theorem prefixDist_eq_railSum_of_maximizer (hk : n + 1 ≤ k) (hmax : C.P = R_n k * C.L)
    (l : Fin (n + 2)) (s : Side) : prefixDist C l s = railSum C.weight s l := by
  induction l using Fin.induction with
  | zero => simp [railSum]
  | succ i ih =>
    rw [railSum_succ, ← ih]
    have hn : 0 ≤ C.rail i s := C.weight_nonneg (.rail i s)
    rcases hn.eq_or_lt with hz | hp
    · rw [prefixDist_succ_of_zero hz.symm, ← hz, add_zero]
    · exact prefixDist_succ_of_pos i s hk hmax hp

def turnPolytope (m : Fin (n + 1) → ℝ) (h : Fin (n + 2) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {w | (∀ i, |w i| ≤ m i) ∧
    (∀ j : Fin n, |Fin.partialSum w j.castSucc.succ| ≤ h j.castSucc.succ) ∧
    Fin.partialSum w (Fin.last (n + 1)) = 0}

variable (C)

def railMean (i : Fin (n + 1)) : ℝ := (C.rail i upper + C.rail i lower) / 2

def railHalfDiff (i : Fin (n + 1)) : ℝ := (C.rail i upper - C.rail i lower) / 2

theorem abs_railHalfDiff_le (i : Fin (n + 1)) : |railHalfDiff C i| ≤ railMean C i := by
  have hu : 0 ≤ C.rail i upper := C.weight_nonneg (.rail i upper)
  have hl : 0 ≤ C.rail i lower := C.weight_nonneg (.rail i lower)
  rw [abs_le, railHalfDiff, railMean]
  constructor <;> linarith only [hu, hl]

theorem d_eq_two_mul_partialSum (l : Fin (n + 2)) :
    C.d l = 2 * Fin.partialSum (railHalfDiff C) l := by
  induction l using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [C.d_succ, ih, Fin.partialSum_succ, railHalfDiff]
    ring

theorem railHalfDiff_mem_iff :
    railHalfDiff C ∈ turnPolytope (railMean C) C.h ↔ ∀ l, |C.d l| ≤ C.g l := by
  have gate (l) : |C.d l| ≤ C.g l ↔ |Fin.partialSum (railHalfDiff C) l| ≤ C.h l := by
    rw [d_eq_two_mul_partialSum, abs_mul, abs_of_pos zero_lt_two, DiskChain.h]
    constructor <;> intro h <;> linarith only [h]
  have last : |C.d (Fin.last (n + 1))| ≤ C.g (Fin.last (n + 1)) ↔
      Fin.partialSum (railHalfDiff C) (Fin.last (n + 1)) = 0 := by
    rw [C.g_last, abs_nonpos_iff, d_eq_two_mul_partialSum]
    simp
  constructor
  · rintro ⟨_, hg, he⟩ l
    cases l using Fin.cases with
    | zero => simp
    | succ i =>
      cases i using Fin.lastCases with
      | last => rw [Fin.succ_last]; exact last.mpr he
      | cast j => exact (gate _).mpr (hg j)
  · exact fun h => ⟨abs_railHalfDiff_le C, fun j => (gate _).mp (h _), last.mp (h _)⟩

theorem railHalfDiff_mem_iff_prefixDist :
    railHalfDiff C ∈ turnPolytope (railMean C) C.h ↔
      ∀ l s, prefixDist C l s = railSum C.weight s l := by
  rw [railHalfDiff_mem_iff]
  constructor
  · intro h l
    induction l using Fin.induction with
    | zero => simp [railSum]
    | succ i ih =>
      intro s
      rw [prefixDist_succ, ih, ih, ← railSum_succ, ← railSum_succ]
      have hs := h i.succ
      rw [DiskChain.d, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add'] at hs
      apply min_eq_left
      cases s
      · exact hs.1
      · exact hs.2
  · intro h l
    rw [DiskChain.d, ← h, ← h, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
    exact ⟨prefixDist_le_switch C l upper, prefixDist_le_switch C l lower⟩

variable {C}

theorem railHalfDiff_mem_of_maximizer (hk : n + 1 ≤ k) (hmax : C.P = R_n k * C.L) :
    railHalfDiff C ∈ turnPolytope (railMean C) C.h :=
  (railHalfDiff_mem_iff_prefixDist C).mpr (prefixDist_eq_railSum_of_maximizer hk hmax)

theorem balance_of_maximizer (hk : n + 1 ≤ k) (hmax : C.P = R_n k * C.L) :
    C.d (Fin.last (n + 1)) = 0 ∧ ∀ i : Fin (n + 1), |C.d i.castSucc| ≤ 2 * C.h i.castSucc := by
  have h := (railHalfDiff_mem_iff C).mp (railHalfDiff_mem_of_maximizer hk hmax)
  refine ⟨by simpa using h (Fin.last (n + 1)), fun i => ?_⟩
  rw [DiskChain.h, two_mul, add_halves]
  exact h _

variable (hz : railHalfDiff C ∈ turnPolytope (railMean C) C.h)
include hz

theorem prefixDist_sub (l : Fin (n + 2)) :
    prefixDist C l upper - prefixDist C l lower = 2 * Fin.partialSum (railHalfDiff C) l := by
  have h := (railHalfDiff_mem_iff_prefixDist C).mp hz
  rw [h, h, ← d_eq_two_mul_partialSum]
  rfl

theorem P_eq_sum_rail (s : Side) : C.P = ∑ i, C.rail i s := by
  have h := (railHalfDiff_mem_iff_prefixDist C).mp hz (Fin.last (n + 1)) s
  rw [prefixDist_last, railSum_last] at h
  exact h

theorem P_eq_sum_railMean : C.P = ∑ i, railMean C i := by
  simp only [railMean, ← Finset.sum_div, Finset.sum_add_distrib, ← P_eq_sum_rail hz upper,
    ← P_eq_sum_rail hz lower, add_self_div_two]

end DelaunayChains.MaximalChain
