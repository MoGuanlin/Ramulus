module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryCyclicContraction
import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section

namespace DelaunayDirect

namespace TerminalRefinement

open Real

variable {m : ℕ} (x : ℝ) (g : Fin (m + 1) → ℝ)

def anglesOfGaps (i : Fin (m + 1)) : ℝ :=
  x + Fin.partialSum (fun j : Fin m => g j.castSucc) i

@[simp] theorem anglesOfGaps_zero : anglesOfGaps x g 0 = x := by
  rw [anglesOfGaps, Fin.partialSum_zero, add_zero]

theorem anglesOfGaps_succ (i : Fin m) :
    anglesOfGaps x g i.succ = anglesOfGaps x g i.castSucc + g i.castSucc := by
  rw [anglesOfGaps, Fin.partialSum_succ, anglesOfGaps, add_assoc]

theorem anglesOfGaps_last (hs : ∑ i, g i = 2 * π) :
    anglesOfGaps x g (Fin.last m) = x + (2 * π - g (Fin.last m)) := by
  rw [Fin.sum_univ_castSucc] at hs
  rw [anglesOfGaps, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
    Fin.sum_ofFn, eq_sub_of_add_eq hs]

theorem anglesOfGaps_ordered (hp : ∀ i, 0 < g i) (hs : ∑ i, g i = 2 * π) :
    Ordered (anglesOfGaps x g) := by
  constructor
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    rw [anglesOfGaps_succ]
    exact lt_add_of_pos_right _ (hp _)
  · rw [anglesOfGaps_last x g hs, anglesOfGaps_zero]
    exact add_lt_add_right (sub_lt_self _ (hp _)) _

theorem gap_anglesOfGaps (hs : ∑ i, g i = 2 * π) (i : Fin (m + 1)) :
    gap (anglesOfGaps x g) i = g i := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [gap, ite_eq_right j.castSucc_ne_last, Fin.coeSucc_eq_succ,
      anglesOfGaps_succ, add_sub_cancel_left]
  · rw [gap, ite_eq_left rfl, anglesOfGaps_zero, anglesOfGaps_last x g hs,
      add_sub_add_left_eq_sub, sub_sub_cancel]

theorem circleMap_anglesOfGaps {c : ℂ} {ρ : ℝ} {v : Fin (m + 1) → ℂ}
    (h₀ : circleMap c ρ x = v 0)
    (hrot : ∀ i, circleMap 0 1 (g i) * (v i - c) = v (i + 1) - c)
    (i : Fin (m + 1)) : circleMap c ρ (anglesOfGaps x g i) = v i := by
  induction i using Fin.induction with
  | zero => rw [anglesOfGaps_zero, h₀]
  | succ j ih =>
    rw [anglesOfGaps_succ, ← sub_left_inj (a := c), ← Fin.coeSucc_eq_succ, ← hrot,
      ← ih, circleMap_sub_center, circleMap_sub_center, circleMap_zero_mul, one_mul, add_comm]

end TerminalRefinement

namespace SaturatedPrice.CellLimits

open Real Set TerminalRefinement EuclideanGeometry Filter
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n} (C : CellLimits D)
  (k : Fin (n + 1))

def contractedAngles : C.ContractedVertex k → ℝ :=
  anglesOfGaps (C.contractedVertex k 0 - C.center k).arg (C.contractedGap k)

theorem contractedAngles_ordered : Ordered (C.contractedAngles k) :=
  anglesOfGaps_ordered _ _ (fun i => (C.contractedGap_mem k i).1) (C.sum_contractedGap k)

theorem circleMap_contractedAngles (i : C.ContractedVertex k) :
    circleMap (C.center k) (C.radius k) (C.contractedAngles k i) = C.contractedVertex k i := by
  refine circleMap_anglesOfGaps _ _ ?_ (C.rotate_contractedGap k) i
  have hr : ‖C.contractedVertex k 0 - C.center k‖ = C.radius k :=
    (dist_eq_norm _ _).symm.trans (C.dist_vertex_center k _)
  rw [← sub_left_inj (a := C.center k), circleMap_sub_center, ← hr, circleMap_zero_norm_arg]

theorem circleMap_contractIndex (x : D.boundary.CellVertex k) :
    circleMap (C.center k) (C.radius k) (C.contractedAngles k (C.contractIndex k x)) =
      C.vertex k x := by
  rw [C.circleMap_contractedAngles, C.contractedVertex_contractIndex]

theorem gap_contractedAngles (i : C.ContractedVertex k) :
    TerminalRefinement.gap (C.contractedAngles k) i = C.contractedGap k i :=
  gap_anglesOfGaps _ _ (C.sum_contractedGap k) i

theorem oppositeAngle_contractedAngles (i : C.ContractedVertex k) :
    oppositeAngle (C.contractedAngles k) i = C.contractedGap k i / 2 := by
  rw [oppositeAngle, C.gap_contractedAngles]

theorem oppositeAngle_contractIndex {x : D.boundary.CellVertex k} (hx : 0 < C.gap k x) :
    oppositeAngle (C.contractedAngles k) (C.contractIndex k x) = C.gap k x / 2 := by
  rw [C.oppositeAngle_contractedAngles, C.contractedGap_contractIndex k hx]

theorem contractedVertex_injective : Function.Injective (C.contractedVertex k) := by
  intro i j hij
  apply (C.contractedAngles_ordered k).vertices_injective (C.center k) (C.radius_pos k)
  simpa only [C.circleMap_contractedAngles] using hij

theorem vertex_eq_iff_contractIndex_eq (x y : D.boundary.CellVertex k) :
    C.vertex k x = C.vertex k y ↔ C.contractIndex k x = C.contractIndex k y := by
  rw [← (C.contractedVertex_injective k).eq_iff, C.contractedVertex_contractIndex,
    C.contractedVertex_contractIndex]

theorem range_contractedVertex : range (C.contractedVertex k) = range (C.vertex k) := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨C.retainedStart k i, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨C.contractIndex k x, C.contractedVertex_contractIndex k x⟩

theorem ncard_range_vertex : (range (C.vertex k)).ncard = (C.positiveGaps k).card := by
  rw [← C.range_contractedVertex, ncard_range_of_injective (C.contractedVertex_injective k),
    Nat.card_fin, C.contractedLast_add_one]

theorem three_le_ncard_range_vertex_iff :
    3 ≤ (range (C.vertex k)).ncard ↔ k ∈ range D.survivingCell := by
  rw [C.ncard_range_vertex, C.three_le_card_positiveGaps_iff]

theorem contracted_size (a : Fin (D.blockCount + 1)) :
    3 ≤ C.contractedLast (D.survivingCell a) + 1 := by
  rw [C.contractedLast_add_one]
  exact C.three_le_card_positiveGaps_survivingCell a

def contractedEntry : C.ContractedVertex k := C.contractIndex k (C.entry k)

def contractedExit : C.ContractedVertex k := C.contractIndex k (C.exit k)

theorem contracted_source :
    let j := D.survivingCell 0
    circleMap (C.center j) (C.radius j) (C.contractedAngles j (C.contractedEntry j)) = 0 := by
  dsimp only [contractedEntry]
  rw [C.circleMap_contractIndex, D.survivingCell_zero, C.source_eq]

theorem contracted_target :
    let j := D.survivingCell (Fin.last _)
    circleMap (C.center j) (C.radius j) (C.contractedAngles j (C.contractedExit j)) = 1 := by
  dsimp only [contractedExit]
  rw [C.circleMap_contractIndex, D.survivingCell_last, C.target_eq]

theorem contracted_exitSide (b : Fin D.blockCount) :
    let j := D.survivingCell b.castSucc
    (D.blockSeparator b).IsSide (C.center j) (C.radius j) (C.contractedAngles j)
      (C.contractedExit j) := by
  simp only [Separator.IsSide, C.circleMap_contractedAngles]
  exact Sym2.eq_iff.mpr (.inl (C.contracted_exit_endpoints b))

theorem contracted_entrySide (b : Fin D.blockCount) :
    let j := D.survivingCell b.succ
    (D.blockSeparator b).IsSide (C.center j) (C.radius j) (C.contractedAngles j)
      (C.contractedEntry j) := by
  simp only [Separator.IsSide, C.circleMap_contractedAngles]
  exact Sym2.eq_iff.mpr (.inr (C.contracted_entry_endpoints b))

def exitAngle (j : Fin n) : ℝ := C.gap j.castSucc (C.exit j.castSucc) / 2

def entryAngle (j : Fin n) : ℝ := C.gap j.succ (C.entry j.succ) / 2

theorem tendsto_exitAngle (j : Fin n) :
    Tendsto (fun t => (D.test t).exitAngle j) atTop (𝓝 (C.exitAngle j)) :=
  (C.tendsto_exit_gap j).div_const 2

theorem tendsto_entryAngle (j : Fin n) :
    Tendsto (fun t => (D.test t).entryAngle j) atTop (𝓝 (C.entryAngle j)) :=
  (C.tendsto_entry_gap j).div_const 2

theorem oppositeAngle_contractedExit (b : Fin D.blockCount) :
    let j := D.survivingCell b.castSucc
    oppositeAngle (C.contractedAngles j) (C.contractedExit j) = C.exitAngle (D.blockFirst b) := by
  have hp := (C.mem_positiveGaps _ _).mp (C.survivingCell_exit_mem_positiveGaps b)
  dsimp only [contractedExit]
  rw [C.oppositeAngle_contractIndex _ hp, D.survivingCell_castSucc]
  rfl

theorem oppositeAngle_contractedEntry (b : Fin D.blockCount) :
    let j := D.survivingCell b.succ
    oppositeAngle (C.contractedAngles j) (C.contractedEntry j) = C.entryAngle (D.blockLast b) := by
  have hp := (C.mem_positiveGaps _ _).mp (C.survivingCell_entry_mem_positiveGaps b)
  dsimp only [contractedEntry]
  rw [C.oppositeAngle_contractIndex _ hp, D.survivingCell_succ]
  rfl

end SaturatedPrice.CellLimits

end DelaunayDirect

end
