import DelaunayChains.SignedCriterion.TerminalMoves
import DelaunayChains.SignedCriterion.Pencil

noncomputable section

namespace DelaunayChains.SignedCriterion
open Side Interfaces

variable {n : ℕ} {U : ℝ}

section Accounting
variable (C : DiskChain n)

def diskExcess (U : ℝ) (i : Fin (n + 1)) : ℝ :=
  (C.rail i upper + C.rail i lower) / 2 -
    U * (x (C.contact i.succ) - x (C.contact i.castSucc))

theorem sum_progress :
    ∑ i : Fin (n + 1), (x (C.contact i.succ) - x (C.contact i.castSucc)) = C.L := by
  rw [Finset.sum_sub_distrib, C.L_eq, ← C.finish, ← C.start, sub_eq_sub_iff_add_eq_add,
    add_comm, add_comm (x (C.contact (Fin.last (n + 1))))]
  exact (Fin.sum_univ_succ (fun i => x (C.contact i))).symm.trans
    (Fin.sum_univ_castSucc (fun i => x (C.contact i)))

theorem sum_diskExcess (hs : C.IsSigned) (U : ℝ) :
    ∑ i, diskExcess C U i = C.P - U * C.L := by
  unfold diskExcess
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_progress, hs.P_eq_mean]

end Accounting

variable (crit : SignedPotentialCriterion U)

section Potentials
variable (C : DiskChain n)

def entranceW : Fin (n + 1) → ℝ :=
  Fin.cons 0 fun j : Fin n =>
    (Gate.ofChain C j).W U crit.H (C.disk j.succ) (Gate.prefixSign C j)

def exitW : Fin (n + 1) → ℝ :=
  Fin.snoc (fun j : Fin n =>
    (Gate.ofChain C j).W U crit.H (C.disk j.castSucc) (Gate.prefixSign C j)) 0

theorem entranceW_zero : entranceW crit C 0 = 0 := by
  rw [entranceW, Fin.cons_zero]

theorem entranceW_succ (j : Fin n) :
    entranceW crit C j.succ =
      (Gate.ofChain C j).W U crit.H (C.disk j.succ) (Gate.prefixSign C j) := by
  rw [entranceW, Fin.cons_succ]

theorem exitW_last : exitW crit C (Fin.last n) = 0 := by
  rw [exitW, Fin.snoc_last]

theorem exitW_castSucc (j : Fin n) :
    exitW crit C j.castSucc =
      (Gate.ofChain C j).W U crit.H (C.disk j.castSucc) (Gate.prefixSign C j) := by
  rw [exitW, Fin.snoc_castSucc]

theorem sum_potential_drop :
    ∑ i, (entranceW crit C i - exitW crit C i) =
      ∑ j : Fin n, (entranceW crit C j.succ - exitW crit C j.castSucc) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Fin.sum_univ_succ (entranceW crit C),
    Fin.sum_univ_castSucc (exitW crit C), entranceW_zero, exitW_last, zero_add, add_zero]

theorem sum_potential_drop_nonpos :
    ∑ i, (entranceW crit C i - exitW crit C i) ≤ 0 := by
  rw [sum_potential_drop]
  refine Finset.sum_nonpos fun j _ => sub_nonpos.mpr ?_
  rw [entranceW_succ, exitW_castSucc]
  exact Gate.chain_pencil_le crit C j

end Potentials

variable (C : DiskChain (n + 1)) (hs : C.IsSigned)
include crit hs

theorem diskExcess_le_drop (i : Fin (n + 2)) :
    diskExcess C U i ≤ entranceW crit C i - exitW crit C i := by
  apply le_sub_iff_add_le.mpr
  cases i using Fin.cases with
  | zero =>
    rw [entranceW_zero, ← Fin.castSucc_zero, exitW_castSucc]
    exact Gate.chain_in_move_le crit C hs
  | succ j =>
    rw [entranceW_succ]
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, exitW_last, add_zero]
      exact Gate.chain_out_move_le crit C hs
    | cast k =>
      rw [Fin.succ_castSucc, exitW_castSucc]
      exact Gate.chain_move_le crit C hs k.castSucc k.succ (Fin.succ_castSucc k)

theorem signed_chain_le : C.P ≤ U * C.L := by
  apply sub_nonpos.mp
  calc
    C.P - U * C.L = ∑ i, diskExcess C U i := (sum_diskExcess C hs U).symm
    _ ≤ ∑ i, (entranceW crit C i - exitW crit C i) :=
      Finset.sum_le_sum fun i _ => diskExcess_le_drop crit C hs i
    _ ≤ 0 := sum_potential_drop_nonpos crit C

end DelaunayChains.SignedCriterion
