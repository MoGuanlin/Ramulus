module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates

variable {n : ℕ} {p q : Fin (n + 1)}

theorem partialSum_eq_sum_disks (x : Fin n → ℝ) (k : Fin (n + 1)) :
    Fin.partialSum x k = ∑ i : Fin n with i.succ ≤ k, x i := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hs : (Finset.univ.filter fun i : Fin n => i.succ ≤ j.succ) =
        insert j (Finset.univ.filter fun i : Fin n => i.succ ≤ j.castSucc) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff]
      exact le_iff_eq_or_lt
    rw [Fin.partialSum_succ, ih, hs, Finset.sum_insert (by simp), add_comm]

theorem partialSum_smul_add (a b : ℝ) (x y : Fin n → ℝ) (k : Fin (n + 1)) :
    Fin.partialSum (a • x + b • y) k =
      a * Fin.partialSum x k + b * Fin.partialSum y k := by
  simp only [partialSum_eq_sum_disks, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem sum_disks_eq_sub (x : Fin n → ℝ) (hpq : p ≤ q) :
    ∑ i : Fin n with p ≤ i.castSucc ∧ i.succ ≤ q, x i =
      Fin.partialSum x q - Fin.partialSum x p := by
  have hsub : (Finset.univ.filter fun i : Fin n => i.succ ≤ p) ⊆
      (Finset.univ.filter fun i : Fin n => i.succ ≤ q) :=
    Finset.monotone_filter_right _ fun _ _ hi => hi.trans hpq
  rw [partialSum_eq_sum_disks, partialSum_eq_sum_disks, ← Finset.sum_sdiff_eq_sub hsub]
  apply Finset.sum_congr _ fun _ _ => rfl
  ext i
  simp [Fin.le_castSucc_iff, and_comm]

theorem eq_of_cut_sums_of_eq_except {x y : Fin n → ℝ} {i : Fin n}
    (hpi : p ≤ i.castSucc) (hiq : i.succ ≤ q)
    (hp : Fin.partialSum x p = Fin.partialSum y p)
    (hq : Fin.partialSum x q = Fin.partialSum y q)
    (h : ∀ j, p ≤ j.castSucc → j.succ ≤ q → j ≠ i → x j = y j) :
    x i = y i := by
  have hpq := (Fin.le_castSucc_iff.mp hpi).le.trans hiq
  have hsum : ∑ j : Fin n with p ≤ j.castSucc ∧ j.succ ≤ q, (x j - y j) = 0 := by
    rw [Finset.sum_sub_distrib, sum_disks_eq_sub x hpq, sum_disks_eq_sub y hpq, hp, hq,
      sub_self]
  rw [Finset.sum_eq_single_of_mem i (by simp [hpi, hiq]) (by
    intro j hj hji
    obtain ⟨_, hpj, hjq⟩ := Finset.mem_filter.mp hj
    exact sub_eq_zero.mpr (h j hpj hjq hji))] at hsum
  exact sub_eq_zero.mp hsum

end DelaunayChains.SaturatedGates
