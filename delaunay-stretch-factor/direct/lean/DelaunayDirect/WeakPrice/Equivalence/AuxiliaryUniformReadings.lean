module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryUniformDeficits
import DelaunayDirect.WeakPrice.Equivalence.OppositeSign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set

variable {V : ℝ} {w : ℝ → ℝ → ℝ}

theorem norm_Z_le_one (b : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : ‖Z b s‖ ≤ 1 := by
  rw [← chordMark_zero, ← sq_le_one_iff₀ (norm_nonneg _), norm_chordMark_sq,
    ← le_sub_iff_add_le', ← sin_sq]
  exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one s).mpr (abs_le.mpr hs))

theorem dist_chordMark_rotation (θ δ b s : ℝ) :
    dist (chordMark θ b s) (chordMark δ b s) =
      ‖Complex.exp (Complex.I * ↑(θ - δ)) - 1‖ * ‖Z b s‖ := by
  rw [dist_chordMark, markDistance, neg_sub, norm_sub_rev, mul_comm Complex.I,
    ← norm_mul, sub_mul, one_mul]

theorem dist_chordMark_rotation_le (θ δ b : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    dist (chordMark θ b s) (chordMark δ b s) ≤ |θ - δ| := by
  rw [dist_chordMark_rotation]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_Z_le_one b hs)).trans
    (norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _))

theorem abs_markDistance_sub_le (θ δ e b r : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |markDistance θ e b r s - markDistance δ e b r s| ≤ |θ - δ| := by
  unfold markDistance
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]
  exact dist_chordMark_rotation_le θ δ b hs

theorem mul_markDistance_sub_le {θ δ η s : ℝ} (hV : 0 ≤ V) (e b r : ℝ)
    (hs : s ∈ Icc (-1 : ℝ) 1) (hθ : |θ - δ| ≤ η) :
    V * markDistance δ e b r s - η ≤ V * markDistance θ e b r s + (V - 1) * η := by
  have hd := (abs_sub_le_iff.mp ((abs_markDistance_sub_le θ δ e b r hs).trans hθ)).2
  calc
    _ ≤ V * (markDistance θ e b r s + η) - η :=
      sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp hd) hV) le_rfl
    _ = _ := by rw [mul_add, sub_mul, one_mul, add_sub_assoc]

namespace AuxiliaryDevelopment

open AuxiliaryCell

variable {n : ℕ} (D : AuxiliaryDevelopment n)

def signedCutPosition (a : Fin (n + 2)) : ℝ := D.cutSign a * cutPosition (D.d a)

theorem signedCutPosition_mem (a : Fin (n + 2)) : D.signedCutPosition a ∈ Icc (-1 : ℝ) 1 :=
  sign_mul_mem (D.abs_cutSign a) (cutPosition_mem _)

def normalizedExitReading (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  D.exitMean i + sin (D.cell i).exitHalfGap * w (D.cell i).exitHalfGap (D.signedCutPosition i.succ)

def normalizedEntryReading (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  D.entryMean i + sin (D.cell i).entrySupplement *
    w (D.cell i).entrySupplement (D.signedCutPosition i.castSucc)

@[simp] theorem normalizedExitReading_last (w : ℝ → ℝ → ℝ) :
    D.normalizedExitReading w (Fin.last n) = D.exitMean (Fin.last n) := by
  rw [normalizedExitReading, (D.cell (Fin.last n)).exitHalfGap_eq_zero_iff.mpr D.d_last,
    sin_zero, zero_mul, add_zero]

@[simp] theorem normalizedEntryReading_zero (w : ℝ → ℝ → ℝ) :
    D.normalizedEntryReading w 0 = D.entryMean 0 := by
  rw [normalizedEntryReading, (D.cell 0).entrySupplement_eq_pi_iff.mpr D.d_zero,
    sin_pi, zero_mul, add_zero]

theorem normalizedReading_increment_eq (hp : D.OuterPathsShortest) (w : ℝ → ℝ → ℝ)
    (i : Fin (n + 1)) :
    D.normalizedExitReading w i - D.normalizedEntryReading w i =
      J w (D.cutSign i.succ) (D.cell i).exitHalfGap (cutPosition (D.d i.succ)) -
      J w (D.cutSign i.castSucc) (D.cell i).entrySupplement (cutPosition (D.d i.castSucc)) -
      D.meanDeficit i := by
  rw [normalizedExitReading, normalizedEntryReading, add_sub_add_comm,
    D.exitMean_sub_entryMean_eq_span_sub_deficit hp, J, J, signedCutPosition, signedCutPosition]
  abel

theorem normalizedReading_increment_le_labelRotation (ht : D.SeparatorsTight)
    (hp : D.OuterPathsShortest) (hK : LocalComparison V w) (i : Fin (n + 1)) :
    D.normalizedExitReading w i - D.normalizedEntryReading w i ≤
      V * markDistance (D.labelRotation i) (D.cell i).exitHalfGap (D.cell i).entrySupplement
        (cutPosition (D.d i.succ)) (cutPosition (D.d i.castSucc)) - D.meanDeficit i := by
  rw [D.normalizedReading_increment_eq hp]
  exact sub_le_sub (hK (D.admissiblePair ht hp i) _ (cutPosition_mem _) _ (cutPosition_mem _))
    le_rfl

theorem normalizedReading_increment_le (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (hw : Passes V w) (i : Fin (n + 1)) :
    D.normalizedExitReading w i - D.normalizedEntryReading w i ≤
      V * markDistance (D.cell i).runRotation (D.cell i).exitHalfGap (D.cell i).entrySupplement
        (cutPosition (D.d i.succ)) (cutPosition (D.d i.castSucc)) + (V - 1) * D.meanDeficit i :=
  (D.normalizedReading_increment_le_labelRotation ht hp hw.localComparison i).trans
    (mul_markDistance_sub_le (zero_le_one.trans hw.price_mem.1) _ _ _ (cutPosition_mem _)
      (D.abs_runRotation_sub_labelRotation_le ht hp i))

def saturatedExitReading (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  (D.cell i).radius * D.normalizedExitReading w i

def saturatedEntryReading (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  (D.cell i).radius * D.normalizedEntryReading w i

theorem saturatedExitReading_eq (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) :
    D.saturatedExitReading w i = D.cutMean i.succ +
      D.cutHalfLength i.succ * w (D.cell i).exitHalfGap (D.signedCutPosition i.succ) := by
  rw [saturatedExitReading, normalizedExitReading, mul_add, D.radius_mul_exitMean,
    D.cutHalfLength_exit, mul_assoc]

theorem saturatedEntryReading_eq (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) :
    D.saturatedEntryReading w i = D.cutMean i.castSucc +
      D.cutHalfLength i.castSucc * w (D.cell i).entrySupplement (D.signedCutPosition i.castSucc) := by
  rw [saturatedEntryReading, normalizedEntryReading, mul_add, D.radius_mul_entryMean,
    D.cutHalfLength_entry, mul_assoc]

@[simp] theorem saturatedExitReading_last (w : ℝ → ℝ → ℝ) :
    D.saturatedExitReading w (Fin.last n) = D.boundary.terminalDistance D.develop := by
  rw [saturatedExitReading, D.normalizedExitReading_last, D.radius_mul_exitMean, Fin.succ_last,
    D.cutMean_last]

@[simp] theorem saturatedEntryReading_zero (w : ℝ → ℝ → ℝ) :
    D.saturatedEntryReading w 0 = 0 := by
  rw [saturatedEntryReading, D.normalizedEntryReading_zero, D.radius_mul_entryMean,
    Fin.castSucc_zero, D.cutMean_zero]

theorem saturatedReading_increment_le (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (hw : Passes V w) (i : Fin (n + 1)) :
    D.saturatedExitReading w i - D.saturatedEntryReading w i ≤
      V * dist (D.mark i.castSucc : ℂ) (D.mark i.succ : ℂ) +
        (V - 1) * ((D.cell i).radius * D.meanDeficit i) := by
  rw [saturatedExitReading, saturatedEntryReading, ← mul_sub, D.piece_length_eq_markDistance,
    mul_left_comm V, mul_left_comm (V - 1), ← mul_add]
  exact mul_le_mul_of_nonneg_left (D.normalizedReading_increment_le ht hp hw i)
    (D.cell i).radius_pos.le

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
