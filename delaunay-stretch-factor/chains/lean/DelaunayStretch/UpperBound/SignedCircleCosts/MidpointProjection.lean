module

public import DelaunayStretch.UpperBound.SignedCircleCosts.WingGeometry
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Finset Side

variable {n : ℕ} {A : DiskChain n} {i : Fin (n + 1)} {j k : Fin (n + 2)}

namespace DiskGates

variable {a φ b ψ : ℝ} (g : DiskGates A i a φ b ψ)
include g

theorem midpoint_displacement :
    levelMidpoint A i.succ - levelMidpoint A i.castSucc =
      (A.disk i).radius • (cos a • (!₂[cos φ, sin φ] : Pt) -
        cos b • (!₂[cos ψ, sin ψ] : Pt)) := by
  rw [g.exit.midpoint_eq_sub, g.entrance.midpoint_eq_sub, sub_sub_sub_cancel_left,
    smul_sub, smul_smul, smul_smul]

end DiskGates

theorem sum_level_differences (f : Fin (n + 2) → ℝ) (h : j ≤ k) :
    ∑ i : Fin (n + 1) with j < i.succ ∧ i.castSucc < k, (f i.succ - f i.castSucc) =
      f k - f j := by
  rcases h.eq_or_lt with rfl | h
  · rw [filter_eq_empty_iff.mpr (fun _ _ hi => (Fin.le_castSucc_iff.mpr hi.1).not_gt hi.2),
      sum_empty, sub_self]
  obtain ⟨p, rfl⟩ := j.eq_castSucc_of_ne_last (h.trans_le (Fin.le_last k)).ne
  obtain ⟨q, rfl⟩ := k.eq_succ_of_ne_zero ((Fin.zero_le _).trans_lt h).ne'
  have hf : (univ.filter fun i : Fin (n + 1) => p.castSucc < i.succ ∧ i.castSucc < q.succ) =
      Icc p q := by ext i; simp
  rw [hf, Fin.sum_Icc_sub (Fin.castSucc_lt_succ_iff.mp h)]

theorem sum_disk_terms_split (f : Fin (n + 1) → ℝ) (j : Fin (n + 2)) :
    ∑ i, f i = (∑ i with i.castSucc < j, f i) + ∑ i with j < i.succ, f i := by
  have h : (univ.filter fun i : Fin (n + 1) => j < i.succ) =
      univ.filter fun i : Fin (n + 1) => ¬ i.castSucc < j := by
    ext i
    simp only [mem_filter, not_lt, Fin.le_castSucc_iff]
  rw [h, sum_filter_add_sum_filter_not]

theorem sum_disk_terms_center (f : Fin (n + 1) → ℝ) (c : Fin (n + 1)) :
    ∑ i, f i = (∑ i with i.castSucc < c.castSucc, f i) + f c +
      ∑ i with c.succ < i.succ, f i := by
  have h : (univ.filter fun i : Fin (n + 1) => c.castSucc < i.succ) =
      insert c (univ.filter fun i : Fin (n + 1) => c.succ < i.succ) := by
    ext i
    simp [le_iff_eq_or_lt, eq_comm]
  rw [sum_disk_terms_split f c.castSucc, h, sum_insert (by simp)]
  exact (add_assoc _ _ _).symm

end DelaunayStretch.SignedCircleCosts
