module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryNormalization
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryRunArcs
public import DelaunayDirect.WeakPrice.Equivalence.TraceMarks
import DelaunayDirect.WeakPrice.Equivalence.OppositeSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set AffineMap

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def exitHalfGap : ℝ := C.exitGap / 2

def entrySupplement : ℝ := π - C.entryGap / 2

def runRotation : ℝ := ((∑ x, C.lowerGap x) - ∑ y, C.upperGap y) / 2

@[simp] theorem exitHalfGap_eq_zero_iff : C.exitHalfGap = 0 ↔ b = none := by
  simp [exitHalfGap]

@[simp] theorem entrySupplement_eq_pi_iff : C.entrySupplement = π ↔ a = none := by
  simp [entrySupplement]

theorem exitHalfGap_nonneg : 0 ≤ C.exitHalfGap := div_nonneg C.exitGap_nonneg zero_le_two

theorem entrySupplement_le_pi : C.entrySupplement ≤ π :=
  sub_le_self _ (div_nonneg C.entryGap_nonneg zero_le_two)

theorem sum_runGaps :
    (∑ x, C.lowerGap x) + (∑ y, C.upperGap y) =
      2 * (C.entrySupplement - C.exitHalfGap) := by
  unfold entrySupplement exitHalfGap
  linarith only [C.runGaps_total]

theorem exitHalfGap_lt_entrySupplement : C.exitHalfGap < C.entrySupplement := by
  have hp : 0 < (∑ x, C.lowerGap x) + (∑ y, C.upperGap y) := by
    rcases C.advance with hl | hu
    · exact add_pos_of_pos_of_nonneg (C.sum_lowerGap_mem hl).1 C.sum_upperGap_mem_Ico.1
    · exact add_pos_of_nonneg_of_pos C.sum_lowerGap_mem_Ico.1 (C.sum_upperGap_mem hu).1
  rw [C.sum_runGaps] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp zero_le_two)

theorem sum_lowerGap_eq :
    ∑ x, C.lowerGap x = C.entrySupplement - C.exitHalfGap + C.runRotation := by
  unfold runRotation
  linarith only [C.sum_runGaps]

def exitMidpointAngle : ℝ := C.θ C.lowerStart + (∑ x, C.lowerGap x) + C.exitHalfGap

def unitFrame : ℂ →ᵃ[ℝ] ℂ :=
  SegmentNormalization.toUnit C.center (circleMap C.center C.radius C.exitMidpointAngle)

theorem unitFrame_circleMap (t : ℝ) :
    C.unitFrame (circleMap C.center C.radius t) = circleMap 0 1 (t - C.exitMidpointAngle) := by
  rw [unitFrame, SegmentNormalization.toUnit_apply, circleMap_sub_center, circleMap_sub_center,
    circleMap_zero_div, div_self C.radius_pos.ne']

theorem dist_unitFrame (z w : ℂ) :
    dist (C.unitFrame z) (C.unitFrame w) = dist z w / C.radius := by
  rw [unitFrame, SegmentNormalization.dist_toUnit, dist_comm C.center, dist_eq_norm _ C.center,
    circleMap_sub_center, norm_circleMap_zero, abs_of_pos C.radius_pos]

theorem dist_eq_radius_mul (z w : ℂ) :
    dist z w = C.radius * dist (C.unitFrame z) (C.unitFrame w) := by
  rw [C.dist_unitFrame, mul_div_cancel₀ _ C.radius_pos.ne']

private theorem lower_endpoint (φ α : ℝ) :
    circleMap 0 1 (-α - φ) = chordMark φ α (-1) := by
  rw [← circleMap_turn_sub_eq_chordMark, show 2 * π - α - φ = -α - φ + 2 * π by ring,
    periodic_circleMap]

theorem unitFrame_lowerExit :
    C.unitFrame (b.elim 1 Separator.L) = Z C.exitHalfGap (-1) := by
  rw [← C.circleMap_lowerExit C.circleMap_lowerStart, C.unitFrame_circleMap,
    ← chordMark_zero, ← lower_endpoint, exitMidpointAngle]
  congr 1
  ring

theorem unitFrame_upperExit :
    C.unitFrame (b.elim 1 Separator.U) = Z C.exitHalfGap 1 := by
  rw [← C.circleMap_upperExit (C.circleMap_upperEntry C.circleMap_lowerStart),
    C.unitFrame_circleMap, ← chordMark_zero, ← circleMap_sub_eq_chordMark]
  congr 1
  unfold exitMidpointAngle exitHalfGap
  linarith only [C.runGaps_total]

theorem unitFrame_lowerEntry :
    C.unitFrame (a.elim 0 Separator.L) = chordMark C.runRotation C.entrySupplement (-1) := by
  rw [← C.circleMap_lowerStart, C.unitFrame_circleMap, ← lower_endpoint, exitMidpointAngle,
    C.sum_lowerGap_eq]
  congr 1
  ring

theorem unitFrame_upperEntry :
    C.unitFrame (a.elim 0 Separator.U) = chordMark C.runRotation C.entrySupplement 1 := by
  rw [← C.circleMap_upperEntry C.circleMap_lowerStart, C.unitFrame_circleMap,
    ← circleMap_sub_eq_chordMark, exitMidpointAngle, C.sum_lowerGap_eq, entrySupplement]
  congr 1
  ring

private theorem dist_chord_endpoints (φ : ℝ) {α : ℝ} (ha : α ∈ Icc 0 π) :
    dist (chordMark φ α (-1)) (chordMark φ α 1) = 2 * sin α := by
  rw [dist_chordMark, sub_self, markDistance_self, abs_of_nonneg (sin_nonneg_of_mem_Icc ha),
    show |(-1 : ℝ) - 1| = 2 by norm_num, mul_comm]

theorem dist_exit_endpoints :
    dist (b.elim 1 Separator.L) (b.elim 1 Separator.U) = 2 * C.radius * sin C.exitHalfGap := by
  have he : C.exitHalfGap ∈ Icc 0 π :=
    ⟨C.exitHalfGap_nonneg, C.exitHalfGap_lt_entrySupplement.le.trans C.entrySupplement_le_pi⟩
  rw [C.dist_eq_radius_mul, C.unitFrame_lowerExit, C.unitFrame_upperExit,
    ← chordMark_zero, ← chordMark_zero _ 1, dist_chord_endpoints 0 he, mul_left_comm, mul_assoc]

theorem dist_entry_endpoints :
    dist (a.elim 0 Separator.L) (a.elim 0 Separator.U) = 2 * C.radius * sin C.entrySupplement := by
  have hb : C.entrySupplement ∈ Icc 0 π :=
    ⟨C.exitHalfGap_nonneg.trans C.exitHalfGap_lt_entrySupplement.le, C.entrySupplement_le_pi⟩
  rw [C.dist_eq_radius_mul, C.unitFrame_lowerEntry, C.unitFrame_upperEntry,
    dist_chord_endpoints _ hb, mul_left_comm, mul_assoc]

def cutPosition (d : Option Separator) : ℝ := d.elim 0 fun p => 2 * p.fraction - 1

theorem cutPosition_mem_Ioo (d : Option Separator) : cutPosition d ∈ Ioo (-1 : ℝ) 1 := by
  cases d with
  | none => exact ⟨neg_one_lt_zero, zero_lt_one⟩
  | some p =>
    rw [cutPosition, Option.elim_some]
    constructor <;> linarith only [p.fraction_mem.1, p.fraction_mem.2]

theorem cutPosition_mem (d : Option Separator) : cutPosition d ∈ Icc (-1 : ℝ) 1 :=
  Ioo_subset_Icc_self (cutPosition_mem_Ioo d)

theorem lineMap_cutPosition (d : Option Separator) (tip : ℝ) :
    lineMap (d.elim (tip : ℂ) Separator.L) (d.elim (tip : ℂ) Separator.U)
      ((1 + cutPosition d) / 2) = Complex.ofReal (d.elim tip Separator.u) := by
  cases d with
  | none => exact lineMap_same_apply _ _
  | some p =>
    simp only [cutPosition, Option.elim_some]
    rw [show (1 + (2 * p.fraction - 1)) / 2 = p.fraction by ring, p.lineMap_fraction]

private theorem unitFrame_mark (d : Option Separator) (tip φ α : ℝ)
    (hl : C.unitFrame (d.elim (tip : ℂ) Separator.L) = chordMark φ α (-1))
    (hu : C.unitFrame (d.elim (tip : ℂ) Separator.U) = chordMark φ α 1) :
    C.unitFrame (Complex.ofReal (d.elim tip Separator.u)) = chordMark φ α (cutPosition d) := by
  rw [← lineMap_cutPosition, apply_lineMap, hl, hu, ← circleMap_turn_sub_eq_chordMark,
    ← circleMap_sub_eq_chordMark, lineMap_traceChord]

theorem unitFrame_exitMark :
    C.unitFrame (Complex.ofReal (b.elim 1 Separator.u)) = Z C.exitHalfGap (cutPosition b) := by
  rw [← chordMark_zero]
  apply C.unitFrame_mark
  · rw [Complex.ofReal_one, C.unitFrame_lowerExit, chordMark_zero]
  · rw [Complex.ofReal_one, C.unitFrame_upperExit, chordMark_zero]

theorem unitFrame_entryMark :
    C.unitFrame (Complex.ofReal (a.elim 0 Separator.u)) =
      chordMark C.runRotation C.entrySupplement (cutPosition a) := by
  apply C.unitFrame_mark
  · rw [Complex.ofReal_zero, C.unitFrame_lowerEntry]
  · rw [Complex.ofReal_zero, C.unitFrame_upperEntry]

theorem piece_length_eq_markDistance :
    dist (Complex.ofReal (a.elim 0 Separator.u)) (Complex.ofReal (b.elim 1 Separator.u)) =
      C.radius * markDistance C.runRotation C.exitHalfGap C.entrySupplement
        (cutPosition b) (cutPosition a) := by
  rw [C.dist_eq_radius_mul, C.unitFrame_entryMark, C.unitFrame_exitMark, dist_comm, dist_eq_norm]
  rfl

end AuxiliaryCell

namespace AuxiliaryDevelopment

open AuxiliaryCell

variable {n : ℕ} (D : AuxiliaryDevelopment n)

theorem piece_length_eq_markDistance (i : Fin (n + 1)) :
    dist (D.mark i.castSucc : ℂ) (D.mark i.succ : ℂ) =
      (D.cell i).radius * markDistance (D.cell i).runRotation (D.cell i).exitHalfGap
        (D.cell i).entrySupplement (cutPosition (D.d i.succ)) (cutPosition (D.d i.castSucc)) := by
  rw [mark, D.atCut_castSucc, D.atCut_succ]
  exact (D.cell i).piece_length_eq_markDistance

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
