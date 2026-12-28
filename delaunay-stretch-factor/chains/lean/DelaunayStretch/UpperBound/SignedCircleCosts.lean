module

public import DelaunayStretch.UpperBound.SignedCircleCosts.SwitchTails
public import DelaunayStretch.UpperBound.SignedCircleCosts.FixedFractions
public import DelaunayStretch.UpperBound.SignedCircleCosts.WedgeMotion
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Finset

variable {n : ℕ} {A : DiskChain n} {R : ODERootData}

theorem sum_diskExcess_split (R : ODERootData) (A : DiskChain n) (j : Fin (n + 2)) :
    ∑ i, diskExcess R A i =
      (∑ i : Fin (n + 1) with i.castSucc < j, diskExcess R A i) +
      ∑ i : Fin (n + 1) with j < i.succ, diskExcess R A i :=
  sum_disk_terms_split (diskExcess R A) j

theorem sum_diskExcess_center (R : ODERootData) (A : DiskChain n) (c : Fin (n + 1)) :
    ∑ i, diskExcess R A i =
      (∑ i : Fin (n + 1) with i.castSucc < c.castSucc, diskExcess R A i) +
      diskExcess R A c + ∑ i : Fin (n + 1) with c.succ < i.succ, diskExcess R A i :=
  sum_disk_terms_center (diskExcess R A) c

variable (C : UpperNumericCertificate R) (hs : A.IsSigned)
include C hs

theorem left_wing_sum (j : Fin (n + 2))
    (hl : ∀ i : Fin (n + 1), i.castSucc < j → LeftWingDisk A i) :
    (∑ i : Fin (n + 1) with i.castSucc < j, diskExcess R A i) ≤
      levelPrice R A j (-levelSign A j) ∧
    (0 < j → (∑ i : Fin (n + 1) with i.castSucc < j, diskExcess R A i) <
      levelPrice R A j (-levelSign A j)) := by
  obtain ⟨hle, hlt⟩ := left_wing_sum_of_saturated C hs.1 j
    (fun i _ => SaturatedGates.of_isSigned hs i) hl
  exact ⟨hle, hlt.mpr⟩

theorem right_wing_sum (j : Fin (n + 2))
    (hr : ∀ i : Fin (n + 1), j < i.succ → RightWingDisk A i) :
    (∑ i : Fin (n + 1) with j < i.succ, diskExcess R A i) ≤
      levelPrice R A j (levelSign A j) ∧
    (j < Fin.last (n + 1) → (∑ i : Fin (n + 1) with j < i.succ, diskExcess R A i) <
      levelPrice R A j (levelSign A j)) := by
  obtain ⟨hle, hlt⟩ := right_wing_sum_of_saturated C hs.1 j
    (fun i _ => SaturatedGates.of_isSigned hs i) hr
  exact ⟨hle, hlt.mpr⟩

theorem peak_excess_lt (k : Fin n)
    (hl : ∀ i, i ≤ k.castSucc → LeftWingDisk A i)
    (hr : ∀ i, k.succ ≤ i → RightWingDisk A i) :
    A.P - R.U_star * A.L < -A.h k.castSucc.succ / 2000 := by
  have hL := (left_wing_sum C hs k.castSucc.succ fun i hi =>
    hl i (Fin.castSucc_lt_succ_iff.mp hi)).1
  have hR := (right_wing_sum C hs k.castSucc.succ fun i hi =>
    hr i (by rwa [← Fin.castSucc_succ, Fin.castSucc_lt_succ_iff] at hi)).1
  obtain ⟨b, a, φ, gL, gR⟩ := exists_adjacent_gates A k
  have hp := gL.peak_price_sum C gR (abs_levelSign hs k)
  rw [gL.reversed_price_eq, gR.price_eq] at hp
  rw [← sum_diskExcess R hs, sum_diskExcess_split R A k.castSucc.succ]
  exact (add_le_add hL hR).trans_lt hp

theorem strict_chain_of_peak (k : Fin n)
    (hl : ∀ i, i ≤ k.castSucc → LeftWingDisk A i)
    (hr : ∀ i, k.succ ≤ i → RightWingDisk A i) :
    A.P < R.U_star * A.L := by
  have hw : 0 < A.h k.castSucc.succ := half_pos (A.g_pos k)
  exact sub_neg.mp ((peak_excess_lt C hs k hl hr).trans
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hw) (by norm_num)))

theorem strict_chain_of_center (c : Fin (n + 1))
    (hl : ∀ i, i < c → LeftWingDisk A i)
    (hr : ∀ i, c < i → RightWingDisk A i) :
    A.P < R.U_star * A.L := by
  obtain ⟨hL, hL'⟩ := left_wing_sum C hs c.castSucc fun i hi =>
    hl i (Fin.castSucc_lt_castSucc_iff.mp hi)
  have hR := (right_wing_sum C hs c.succ fun i hi => hr i (Fin.succ_lt_succ_iff.mp hi)).1
  rw [← sub_neg, ← sum_diskExcess R hs, sum_diskExcess_center R A c]
  rcases (Fin.zero_le c).eq_or_lt with h₀ | h₀
  · linarith only [hL, hR, disk_center_cost_lt_of_terminal C hs (.inl h₀.symm)]
  · linarith only [hL' (Fin.castSucc_pos h₀), hR, disk_center_cost C hs c]

end DelaunayStretch.SignedCircleCosts
