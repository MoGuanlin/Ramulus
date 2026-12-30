module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedPolygon
import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set Filter
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

def blockCut : Fin (D.blockCount + 2) → Option Separator :=
  Fin.cons none (Fin.snoc (fun b => some (D.blockSeparator b)) none)

@[simp] theorem blockCut_zero : D.blockCut 0 = none := Fin.cons_zero _ _

@[simp] theorem blockCut_last : D.blockCut (Fin.last _) = none := by
  rw [blockCut, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

theorem blockCut_internal (b : Fin D.blockCount) :
    D.blockCut b.castSucc.succ = some (D.blockSeparator b) := by
  rw [blockCut, Fin.cons_succ, Fin.snoc_castSucc]

theorem blockCut_none_iff (a : Fin (D.blockCount + 2)) :
    D.blockCut a = none ↔ a = 0 ∨ a = Fin.last _ := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · simp
  rcases Fin.eq_castSucc_or_eq_last i with ⟨b, rfl⟩ | rfl
  · simp [D.blockCut_internal, Fin.succ_eq_last_succ]
  · simp [Fin.succ_last]

theorem blockCut_lt (a : Fin (D.blockCount + 1)) :
    (D.blockCut a.castSucc).elim 0 Separator.u < (D.blockCut a.succ).elim 1 Separator.u := by
  cases a using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, D.blockCut_zero, Option.elim_none]
    cases D.blockCut (0 : Fin (D.blockCount + 1)).succ with
    | none => exact zero_lt_one
    | some d => exact d.interior.1
  | succ b =>
    rw [← Fin.succ_castSucc, D.blockCut_internal, Option.elim_some]
    rcases Fin.eq_castSucc_or_eq_last b.succ with ⟨c, h⟩ | h
    · rw [h, D.blockCut_internal, Option.elim_some]
      exact D.strictMono_blockSeparator_u (Fin.succ_le_castSucc_iff.mp h.le)
    · rw [h, Fin.succ_last, D.blockCut_last, Option.elim_none]
      exact (D.blockSeparator b).interior.2

end SeparatorLimits

namespace CellLimits

open SeparatorLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

def contractedCell (a : Fin (D.blockCount + 1)) :
    AuxiliaryCell (D.blockCut a.castSucc) (D.blockCut a.succ) where
  n := C.contractedLast (D.survivingCell a)
  size := C.contracted_size a
  center := C.center (D.survivingCell a)
  radius := C.radius (D.survivingCell a)
  radius_pos := C.radius_pos _
  θ := C.contractedAngles (D.survivingCell a)
  ordered := C.contractedAngles_ordered _
  entry := C.contractedEntry (D.survivingCell a)
  exit := C.contractedExit (D.survivingCell a)
  entryAt := by
    cases a using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, D.blockCut_zero]
      exact C.contracted_source
    | succ b =>
      rw [← Fin.succ_castSucc, D.blockCut_internal]
      exact C.contracted_entrySide b
  exitAt := by
    cases a using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, D.blockCut_last]
      exact C.contracted_target
    | cast b =>
      rw [D.blockCut_internal]
      exact C.contracted_exitSide b
  lt := D.blockCut_lt a

def contractedDevelopment : AuxiliaryDevelopment D.blockCount where
  d := D.blockCut
  none_iff := D.blockCut_none_iff
  cell := C.contractedCell

@[simp] theorem contractedDevelopment_separator (b : Fin D.blockCount) :
    C.contractedDevelopment.separator b = D.blockSeparator b :=
  Option.some.inj ((C.contractedDevelopment.d_internal b).symm.trans (D.blockCut_internal b))

theorem contractedDevelopment_separator_blockIndex (i : Fin n) :
    C.contractedDevelopment.separator (D.blockIndex i) = D.separator i :=
  (C.contractedDevelopment_separator _).trans (C.blockSeparator_blockIndex i)

def contractedVertexMap (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) : C.contractedDevelopment.boundary.Vertex :=
  C.contractedDevelopment.vertexMap a (C.contractIndex (D.survivingCell a) x)

@[simp] theorem contractedVertexMap_retainedStart (a : Fin (D.blockCount + 1))
    (i : C.ContractedVertex (D.survivingCell a)) :
    C.contractedVertexMap a (C.retainedStart _ i) = C.contractedDevelopment.vertexMap a i := by
  rw [contractedVertexMap, C.contractIndex_retainedStart]

@[simp] theorem develop_contractedVertexMap (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) :
    C.contractedDevelopment.develop (C.contractedVertexMap a x) = C.vertex (D.survivingCell a) x :=
  (C.contractedDevelopment.develop_vertexMap a _).trans (C.circleMap_contractIndex _ x)

theorem contractedVertexMap_eq_iff (a : Fin (D.blockCount + 1))
    (x y : D.boundary.CellVertex (D.survivingCell a)) :
    C.contractedVertexMap a x = C.contractedVertexMap a y ↔
      C.vertex (D.survivingCell a) x = C.vertex (D.survivingCell a) y :=
  (C.contractedDevelopment.vertexMap_injective a).eq_iff.trans
    (C.vertex_eq_iff_contractIndex_eq _ x y).symm

theorem contractedVertexMap_eq_succ_iff (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) :
    C.contractedVertexMap a x = C.contractedVertexMap a (x + 1) ↔
      C.gap (D.survivingCell a) x = 0 :=
  (C.contractedVertexMap_eq_iff a x _).trans (C.vertex_eq_succ_iff _ x)

@[simp] theorem contractedVertexMap_source :
    C.contractedVertexMap 0 (C.entry _) = C.contractedDevelopment.boundary.source :=
  C.contractedDevelopment.vertexMap_source

@[simp] theorem contractedVertexMap_target :
    C.contractedVertexMap (Fin.last _) (C.exit _) = C.contractedDevelopment.boundary.target :=
  C.contractedDevelopment.vertexMap_target

theorem contractedVertexMap_exit_endpoints (b : Fin D.blockCount) :
    let k := D.survivingCell b.castSucc
    C.contractedVertexMap b.castSucc (C.exit k) = C.contractedDevelopment.boundary.joinLower b ∧
      C.contractedVertexMap b.castSucc (C.exit k + 1) =
        C.contractedDevelopment.boundary.joinUpper b := by
  have hx := (C.mem_positiveGaps _ _).mp (C.survivingCell_exit_mem_positiveGaps b)
  dsimp only [contractedVertexMap]
  rw [C.contractIndex_add_one_of_pos _ hx]
  exact C.contractedDevelopment.vertexMap_exit_endpoints b

theorem contractedVertexMap_entry_endpoints (b : Fin D.blockCount) :
    let k := D.survivingCell b.succ
    C.contractedVertexMap b.succ (C.entry k) = C.contractedDevelopment.boundary.joinUpper b ∧
      C.contractedVertexMap b.succ (C.entry k + 1) =
        C.contractedDevelopment.boundary.joinLower b := by
  have hx := (C.mem_positiveGaps _ _).mp (C.survivingCell_entry_mem_positiveGaps b)
  dsimp only [contractedVertexMap]
  rw [C.contractIndex_add_one_of_pos _ hx]
  exact C.contractedDevelopment.vertexMap_entry_endpoints b

theorem contractedDevelopment_exitAngle (b : Fin D.blockCount) :
    C.contractedDevelopment.exitAngle b = C.exitAngle (D.blockFirst b) :=
  C.oppositeAngle_contractedExit b

theorem contractedDevelopment_entryAngle (b : Fin D.blockCount) :
    C.contractedDevelopment.entryAngle b = C.entryAngle (D.blockLast b) :=
  C.oppositeAngle_contractedEntry b

end CellLimits

end DelaunayDirect.SaturatedPrice
