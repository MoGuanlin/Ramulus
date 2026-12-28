module

public import DelaunayDirect.NumericInterface.UpperWallCapTaylorBounds
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set ODE.TaylorGrid

namespace ODERootData

variable (R : ODERootData)

def forwardStep : ℝ := (R.D - 0.2838) / 512

def forwardNode (j : Fin 513) : ℝ := min R.p (-R.D + j.val * R.forwardStep)

theorem forwardStep_pos : 0 < R.forwardStep := by
  unfold forwardStep
  linarith only [R.D_bracket.1]

theorem forward_last_bracket :
    -R.D + 511 * R.forwardStep < R.p ∧ R.p < -0.2838 := by
  unfold forwardStep
  constructor <;> linarith only [R.D_bracket, abs_le.mp R.box.2.2.1]

theorem forwardNode_zero : R.forwardNode 0 = -R.D := by
  simp [forwardNode, min_eq_right R.p_mem.1]

theorem forwardNode_last : R.forwardNode (Fin.last 512) = R.p := by
  rw [forwardNode, min_eq_left]
  norm_num [forwardStep]
  linarith only [R.forward_last_bracket.2]

theorem forwardNode_castSucc (i : Fin 512) :
    R.forwardNode i.castSucc = -R.D + i.val * R.forwardStep := by
  have hi : (i.val : ℝ) ≤ 511 := by exact_mod_cast (show i.val ≤ 511 by omega)
  exact min_eq_right ((add_le_add_right (mul_le_mul_of_nonneg_right hi
    R.forwardStep_pos.le) _).trans R.forward_last_bracket.1.le)

theorem forwardNode_sub_of_lt {i : Fin 512} (hi : i.val < 511) :
    R.forwardNode i.succ - R.forwardNode i.castSucc = R.forwardStep := by
  have he : i.succ = (⟨i.val + 1, Nat.succ_lt_succ hi⟩ : Fin 512).castSucc := rfl
  rw [he, R.forwardNode_castSucc, R.forwardNode_castSucc]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

theorem forwardNode_sub_last :
    R.forwardNode (Fin.last 512) - R.forwardNode (Fin.last 511).castSucc =
      R.forwardStep - (-0.2838 - R.p) := by
  rw [R.forwardNode_last, R.forwardNode_castSucc]
  norm_num [forwardStep]
  ring

theorem forwardNode_sub_mem (i : Fin 512) :
    R.forwardNode i.succ - R.forwardNode i.castSucc ∈ Ioc 0 R.forwardStep := by
  by_cases hi : i.val < 511
  · rw [R.forwardNode_sub_of_lt hi]
    exact ⟨R.forwardStep_pos, le_rfl⟩
  have he : i = Fin.last 511 := by
    apply Fin.ext
    change i.val = 511
    omega
  subst i
  change R.forwardNode (Fin.last 512) - R.forwardNode (Fin.last 511).castSucc ∈ _
  constructor
  · rw [sub_pos, R.forwardNode_last, R.forwardNode_castSucc]
    simpa using R.forward_last_bracket.1
  · rw [R.forwardNode_sub_last]
    exact sub_le_self _ (sub_nonneg.mpr R.forward_last_bracket.2.le)

theorem strictMono_forwardNode : StrictMono R.forwardNode :=
  Fin.strictMono_iff_lt_succ.mpr fun i => sub_pos.mp (R.forwardNode_sub_mem i).1

end ODERootData

namespace ODE.TaylorGrid

structure ForwardData where
  lo : Fin 513 → ℝ
  hi : Fin 513 → ℝ
  m : Fin 512 → ℝ
  M : Fin 512 → ℝ
  coeff : Fin 512 → Fin 14 → ℝ × ℝ

namespace ForwardData

variable (B : ForwardData)

def lower (i : Fin 512) (k : ℕ) : ℝ := if h : k < 14 then (B.coeff i ⟨k, h⟩).1 else 0

def upper (i : Fin 512) (k : ℕ) : ℝ := if h : k < 14 then (B.coeff i ⟨k, h⟩).2 else 0

end ForwardData

end ODE.TaylorGrid

structure UpperWallCapTaylorCert (R : ODERootData) (B : ForwardData) : Prop where
  initial : B.lo 0 ≤ 0.87683692369486865 - 1 / 10 ^ 11 ∧
    0.87683692369486865 + 1 / 10 ^ 11 ≤ B.hi 0
  tests : Tests R.U_star R.forwardNode B.lo B.hi B.m B.M B.lower B.upper

namespace UpperWallCapTaylorCert

variable {R : ODERootData} {B : ForwardData} (C : UpperWallCapTaylorCert R B)
  {l r x L H : ℝ}
include C

theorem sigma_0_mem : R.sigma_0 ∈ Icc (B.lo 0) (B.hi 0) :=
  Icc_subset_Icc C.initial.1 C.initial.2 R.sigma_0_mem_rootBox

theorem sigma_mapsTo_of_cellTests
    (hb : ∀ i ∈ active R.forwardNode l r,
      CellTest R.forwardNode B.lo B.hi B.M B.lower B.upper l r i L H) :
    MapsTo R.sigma (Icc l r ∩ Icc (-R.D) R.p) (Icc L H) :=
  R.sigma_mapsTo_taylorGrid_query_of_cellTests R.strictMono_forwardNode.monotone
    R.forwardNode_zero R.forwardNode_last C.sigma_0_mem C.tests hb

end UpperWallCapTaylorCert

end DelaunayDirect
