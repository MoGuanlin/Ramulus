module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates

variable {n : ℕ} (z : Fin n → ℝ) {i j : Fin n}

def blockPerturbation (i j : Fin n) (t : ℝ) (k : Fin n) : ℝ :=
  z k + (if k = i then t else 0) - (if k = j then t else 0)

theorem blockPerturbation_left (hij : i < j) (t : ℝ) :
    blockPerturbation z i j t i = z i + t := by
  simp [blockPerturbation, hij.ne]

theorem blockPerturbation_right (hij : i < j) (t : ℝ) :
    blockPerturbation z i j t j = z j - t := by
  simp [blockPerturbation, hij.ne']

theorem blockPerturbation_other {k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) (t : ℝ) :
    blockPerturbation z i j t k = z k := by
  simp [blockPerturbation, hki, hkj]

theorem partialSum_blockPerturbation (hij : i < j) (t : ℝ) (k : Fin (n + 1)) :
    Fin.partialSum (blockPerturbation z i j t) k =
      Fin.partialSum z k + if i.succ ≤ k ∧ k ≤ j.castSucc then t else 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [Fin.partialSum_succ, ih, Fin.partialSum_succ]
    simp only [Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff, Fin.succ_le_succ_iff]
    rcases eq_or_ne k i with rfl | hki
    · simp [blockPerturbation_left z hij, hij, add_assoc]
    rcases eq_or_ne k j with rfl | hkj
    · simp [blockPerturbation_right z hij, hij]
    simp only [blockPerturbation_other z hki hkj, hki.symm.le_iff_lt, hkj.le_iff_lt]
    exact add_right_comm _ _ _

theorem partialSum_blockPerturbation_last (hij : i < j) (t : ℝ) :
    Fin.partialSum (blockPerturbation z i j t) (Fin.last n) = Fin.partialSum z (Fin.last n) := by
  rw [partialSum_blockPerturbation z hij, ite_eq_right (fun h => j.castSucc_lt_last.not_ge h.2),
    add_zero]

theorem midpoint_blockPerturbation (i j : Fin n) (t : ℝ) :
    midpoint ℝ (blockPerturbation z i j t) (blockPerturbation z i j (-t)) = z := by
  rw [midpoint_eq_iff, AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, blockPerturbation]
  split_ifs <;> abel

theorem not_mem_extremePoints_of_blockPerturbation {z : Fin n → ℝ} {S : Set (Fin n → ℝ)}
    (hij : i < j) {t : ℝ} (ht : 0 < t) (hp : blockPerturbation z i j t ∈ S)
    (hm : blockPerturbation z i j (-t) ∈ S) : z ∉ S.extremePoints ℝ := by
  intro he
  have hmid := midpoint_mem_openSegment (𝕜 := ℝ)
    (blockPerturbation z i j t) (blockPerturbation z i j (-t))
  rw [midpoint_blockPerturbation] at hmid
  have heq := congrFun ((mem_extremePoints_iff_left.mp he).2 _ hp _ hm hmid) i
  rw [blockPerturbation_left z hij] at heq
  exact (lt_add_of_pos_right _ ht).ne' heq

end DelaunayChains.SaturatedGates
