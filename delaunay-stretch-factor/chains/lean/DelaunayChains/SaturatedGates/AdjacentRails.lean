import DelaunayChains.SaturatedGates.RadialConvexity
import DelaunayChains.SaturatedGates.RadialSwitch
import DelaunayChains.SaturatedGates.ReflectedGate

noncomputable section
namespace DelaunayChains.SaturatedGates
open Interfaces Ladder Side

variable {n N : ℕ} {C A : DiskChain n} {j : Fin n}

theorem railSum_last_sub_of_eq_off_pair {s : Side}
    (hoff : ∀ k, k ≠ j.castSucc → k ≠ j.succ → A.rail k s = C.rail k s) :
    railSum A.weight s (Fin.last (n + 1)) - railSum C.weight s (Fin.last (n + 1)) =
      (A.rail j.castSucc s + A.rail j.succ s) - (C.rail j.castSucc s + C.rail j.succ s) := by
  rw [railSum_last, railSum_last, ← Finset.sum_sub_distrib, add_sub_add_comm]
  exact Fintype.sum_eq_add _ _ j.castSucc_lt_succ.ne fun k hk =>
    sub_eq_zero.mpr (hoff k hk.1 hk.2)

theorem Balanced.P_eq_of_fixed_upper (h : Balanced C)
    (hu : ∀ k, A.rail k upper = C.rail k upper) (hp : C.P ≤ A.P) : A.P = C.P := by
  refine le_antisymm ((P_le_railSum _ A.weight_nonneg upper).trans_eq ?_) hp
  simp only [h.P_eq upper, railSum_last, DiskChain.weight, hu]

theorem lower_pair_eq_of_fixed_upper (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (hL : A.L = C.L) (hp : C.P ≤ A.P)
    (hu : ∀ k, A.rail k upper = C.rail k upper)
    (hl : ∀ k, k ≠ j.castSucc → k ≠ j.succ → A.rail k lower = C.rail k lower) :
    A.rail j.castSucc lower + A.rail j.succ lower =
      C.rail j.castSucc lower + C.rail j.succ lower := by
  have hc := balanced_of_maximal B hn hmax
  have he := hc.P_eq_of_fixed_upper hu hp
  have hm : A.P = B.K_cap N * A.L := by rw [he, hL, hmax]
  have ha := balanced_of_maximal B hn hm
  apply sub_eq_zero.mp
  rw [← railSum_last_sub_of_eq_off_pair hl, ← ha.P_eq lower, ← hc.P_eq lower, he, sub_self]

theorem no_adjacent_upper_zeros_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (j : Fin n) :
    ¬(C.rail j.castSucc upper = 0 ∧ C.rail j.succ upper = 0) := by
  rintro ⟨hl, hr⟩
  obtain ⟨t, A, hA, hinc⟩ := exists_radial_competitor_increase (j := j)
    ((wedge_iff C _ upper).mpr hl) ((wedge_iff C _ upper).mpr hr)
  have hp := hA.P_le_of_lower_pair_le hinc.le
  exact hinc.ne' (lower_pair_eq_of_fixed_upper B hn hmax hA.separation hp hA.upper_rail
    (j := j) (fun _ hi hk => hA.rail_of_ne hi hk lower))

theorem no_adjacent_zeros_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (j : Fin n) (s : Side) :
    ¬(C.rail j.castSucc s = 0 ∧ C.rail j.succ s = 0) := by
  cases s with
  | upper => exact no_adjacent_upper_zeros_of_maximal B hn hmax j
  | lower =>
    have hm := (reflect_maximal_iff C _).mpr hmax
    simpa only [reflect_rail, opposite] using no_adjacent_upper_zeros_of_maximal B hn hm j

theorem adjacent_rails_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (j : Fin n) :
    0 < C.rail j.castSucc upper + C.rail j.succ upper ∧
    0 < C.rail j.castSucc lower + C.rail j.succ lower := by
  have pos (s : Side) : 0 < C.rail j.castSucc s + C.rail j.succ s := by
    have hl : 0 ≤ C.rail j.castSucc s := C.weight_nonneg (.rail _ s)
    have hr : 0 ≤ C.rail j.succ s := C.weight_nonneg (.rail _ s)
    exact lt_of_le_of_ne' (add_nonneg hl hr) fun he =>
      no_adjacent_zeros_of_maximal B hn hmax j s ((add_eq_zero_iff_of_nonneg hl hr).mp he)
  exact ⟨pos upper, pos lower⟩

end DelaunayChains.SaturatedGates
