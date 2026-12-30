module

public import DelaunayChains.LabelExtension.NumericAux
public import DelaunayChains.LabelExtension.RunCoordinates
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

def periodMap (τ : Pt) (κ : ℝ) (l : ℕ) (z : Pt) : Pt :=
  τ + κ ^ l • (conjPt ^ l) (z - τ)

variable {τ d z : Pt} {κ r : ℝ} {l m : ℕ}

@[simp] theorem periodMap_zero (τ : Pt) (κ : ℝ) (z : Pt) : periodMap τ κ 0 z = z := by
  simp [periodMap]

@[simp] theorem periodMap_tip (τ : Pt) (κ : ℝ) (l : ℕ) : periodMap τ κ l τ = τ := by
  simp [periodMap]

theorem periodMap_one (τ : Pt) (κ : ℝ) (z : Pt) :
    periodMap τ κ 1 z = τ + κ • conjPt (z - τ) := by
  rw [periodMap, pow_one, pow_one]

theorem periodMap_one_of_fixed (h : τ = d + κ • conjPt τ) (z : Pt) :
    periodMap τ κ 1 z = d + κ • conjPt z := by
  rw [periodMap_one, map_sub, smul_sub, ← add_sub_assoc, add_sub_right_comm,
    sub_eq_iff_eq_add.mpr h]

theorem periodMap_add (τ : Pt) (κ : ℝ) (m l : ℕ) (z : Pt) :
    periodMap τ κ (m + l) z = periodMap τ κ m (periodMap τ κ l z) := by
  simp only [periodMap, pow_add, LinearIsometryEquiv.coe_mul, Function.comp_apply,
    add_sub_cancel_left, map_smul, smul_smul]

theorem dist_periodMap (hκ : 0 ≤ κ) (τ : Pt) (l : ℕ) (z w : Pt) :
    dist (periodMap τ κ l z) (periodMap τ κ l w) = κ ^ l * dist z w := by
  rw [dist_eq_norm, periodMap, periodMap, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub,
    sub_sub_sub_cancel_right, norm_smul, (conjPt ^ l).norm_map,
    Real.norm_of_nonneg (pow_nonneg hκ l), dist_eq_norm]

theorem dist_periodMap_tip (hκ : 0 ≤ κ) (τ : Pt) (l : ℕ) (z : Pt) :
    dist (periodMap τ κ l z) τ = κ ^ l * dist z τ := by
  simpa only [periodMap_tip] using dist_periodMap hκ τ l z τ

namespace PeriodScaleBounds

variable (h : PeriodScaleBounds κ)
include h

theorem pos : 0 < κ := lt_trans (by norm_num) h.lower

theorem lt_one : κ < 1 := h.upper.trans (by norm_num)

theorem dist_lt (hml : m ≤ l) (hz : dist z τ < r) :
    dist (periodMap τ κ l z) τ < κ ^ m * r := by
  rw [dist_periodMap_tip h.pos.le]
  exact (mul_lt_mul_of_pos_left hz (pow_pos h.pos l)).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.pos.le h.lt_one.le hml)
      (dist_nonneg.trans hz.le))

end PeriodScaleBounds
end DelaunayChains.LabelExtension
