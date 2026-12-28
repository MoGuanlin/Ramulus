module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedDevelopment
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.CellLimits

open Filter Real Set
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n}
  (C : CellLimits D) {i j : Fin n}

theorem exitAngle_add_entryAngle_le (i : Fin n) :
    C.exitAngle i + C.entryAngle i ≤ π :=
  le_of_tendsto' ((C.tendsto_exitAngle i).add (C.tendsto_entryAngle i))
    fun t => ((D.test t).strictlyLegal i).le

def hingeDeficit (i : Fin n) : ℝ := π - (C.exitAngle i + C.entryAngle i)

theorem hingeDeficit_nonneg (i : Fin n) : 0 ≤ C.hingeDeficit i :=
  sub_nonneg.mpr (C.exitAngle_add_entryAngle_le i)

theorem entryAngle_add_exitAngle_eq_pi_iff (hij : i.succ = j.castSucc) :
    C.entryAngle i + C.exitAngle j = π ↔ D.u i = D.u j := by
  rw [C.u_eq_iff_gap_add_eq_two_pi hij, entryAngle, exitAngle, ← add_div,
    div_eq_iff two_ne_zero, mul_comm π]

theorem sum_hingeDeficit_of_u_eq (hij : i ≤ j) (hu : D.u i = D.u j) :
    ∑ k ∈ Finset.Icc i j, C.hingeDeficit k = π - (C.exitAngle i + C.entryAngle j) := by
  induction j using Fin.strong_induction_on with
  | _ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · simp [hingeDeficit]
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr
      (i.succ_pos.trans_le (Fin.succ_le_castSucc_iff.mpr hlt)).ne'
    have hik := Fin.succ_le_succ_iff.mp ((Fin.succ_le_castSucc_iff.mpr hlt).trans_eq hk.symm)
    have hkj := Fin.succ_le_castSucc_iff.mp hk.le
    have he := D.monotone_u.eq_of_ge_of_le hu hik hkj.le
    have hsum := (C.entryAngle_add_exitAngle_eq_pi_iff hk).mpr (he.trans hu)
    have hs : Finset.Icc i j = insert j (Finset.Icc i k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      have hstep : k.val + 1 = j.val := congrArg Fin.val hk
      omega
    rw [hs, Finset.sum_insert (fun h => hkj.not_ge (Finset.mem_Icc.mp h).2),
      ih k hkj hik he.symm, hingeDeficit]
    linarith only [hsum]

theorem contractedDevelopment_deficit (b : Fin D.blockCount) :
    π - (C.contractedDevelopment.exitAngle b + C.contractedDevelopment.entryAngle b) =
      ∑ i ∈ Finset.Icc (D.blockFirst b) (D.blockLast b), C.hingeDeficit i := by
  rw [C.contractedDevelopment_exitAngle, C.contractedDevelopment_entryAngle]
  exact (C.sum_hingeDeficit_of_u_eq (D.blockFirst_le_last b)
    ((D.u_blockFirst b).trans (D.u_blockLast b).symm)).symm

theorem contractedDevelopment_weaklyLegal : C.contractedDevelopment.WeaklyLegal := by
  intro b
  rw [← sub_nonneg, C.contractedDevelopment_deficit]
  exact Finset.sum_nonneg fun i _ => C.hingeDeficit_nonneg i

end DelaunayDirect.SaturatedPrice.CellLimits
