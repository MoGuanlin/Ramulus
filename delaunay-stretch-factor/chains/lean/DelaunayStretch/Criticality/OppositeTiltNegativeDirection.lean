module

public import DelaunayStretch.Criticality.OppositeTiltStationarity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Real Set

namespace Wedge

variable {w A δ : ℝ}

theorem add_K_mul_tan_self (hw : w ∈ Ioo 0 (π / 2)) :
    w + K w * tan w = tan w := by
  have ht := tan_pos_of_pos_of_lt_pi_div_two hw.1 hw.2
  rw [K, sub_mul, one_mul, mul_assoc, ← tan_inv_eq_cot, inv_mul_cancel₀ ht.ne',
    mul_one, add_sub_cancel]

theorem strictMonoOn_tilt_arctan (hw : w ∈ Ioo 0 π) :
    StrictMonoOn (fun A => arctan (w + K w * tan A)) (Ioo (-(π / 2)) (π / 2)) := by
  intro A hA B hB h
  exact arctan_strictMono (add_lt_add_right
    (mul_lt_mul_of_pos_left (strictMonoOn_tan hA hB h) (K_pos hw)) w)

theorem lt_tilt_arctan_iff (hw : w ∈ Ioo 0 π) (hA : A ∈ Ioo (-(π / 2)) (π / 2)) :
    w < arctan (w + K w * tan A) ↔ w < A := by
  rcases lt_or_ge w (π / 2) with hu | hu
  · have hl := (neg_lt_zero.mpr pi_div_two_pos).trans hw.1
    have h := (strictMonoOn_tilt_arctan hw).lt_iff_lt ⟨hl, hu⟩ hA
    simpa only [add_K_mul_tan_self ⟨hw.1, hu⟩, arctan_tan hl hu] using h
  · exact iff_of_false ((arctan_lt_pi_div_two _).trans_le hu).not_gt (hA.2.trans_le hu).not_gt

theorem tilt_product_le (hw : 0 ≤ w) (hδ : 0 ≤ δ) (hle : δ ≤ A - w) (hA : A ≤ π / 2) :
    sin δ * sin (w + δ) ≤ sin (A - w) * sin A := by
  have hs := le_sub_iff_add_le'.mp hle
  have hd := (sub_le_self A hw).trans hA
  have hl := neg_nonpos.mpr pi_div_two_pos.le
  have hu := (half_lt_self pi_pos).le
  exact mul_le_mul
    (sin_le_sin_of_le_of_le_pi_div_two (hl.trans hδ) hd hle)
    (sin_le_sin_of_le_of_le_pi_div_two (hl.trans (add_nonneg hw hδ)) hA hs)
    (sin_nonneg_of_nonneg_of_le_pi (add_nonneg hw hδ) (hs.trans (hA.trans hu)))
    (sin_nonneg_of_nonneg_of_le_pi (hδ.trans hle) (hd.trans hu))

end Wedge

namespace DiskChain

variable {n : ℕ} {C : DiskChain n} {j : Fin n}

namespace IsWedge

variable (hw : C.IsWedge j.castSucc)
include hw

theorem D_neg_iff_oppositeTau_neg :
    Wedge.D (C.meanRailAngle j.castSucc) (C.thetaOut j.castSucc) < 0 ↔ C.oppositeTau j < 0 := by
  change y (C.oppositePartials j) < 0 ↔ _
  have hx : 0 < x (C.oppositePartials j) := hw.E_pos
  have hz : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨neg_lt_zero.mpr pi_div_two_pos, pi_div_two_pos⟩
  rw [hw.oppositePartials_y_eq]
  simpa only [tan_zero, mul_zero] using
    (mul_lt_mul_iff_right₀ hx).trans (strictMonoOn_tan.lt_iff_lt hw.oppositeTau_mem hz)

theorem opening_sub_oppositeA_mem :
    C.meanRailAngle j.castSucc - C.oppositeA j ∈ Ioo (-(π / 2)) (π / 2) := by
  obtain ⟨hl, h, hu⟩ := hw.chordAngles
  rw [meanRailAngle, oppositeA]
  constructor <;> linarith only [hl, h, hu]

theorem D_neg_iff_opening_lt_oppositeA :
    Wedge.D (C.meanRailAngle j.castSucc) (C.thetaOut j.castSucc) < 0 ↔
      C.meanRailAngle j.castSucc < C.oppositeA j := by
  have hz : (0 : ℝ) ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨neg_nonpos.mpr pi_div_two_pos.le, pi_div_two_pos.le⟩
  have hs := strictMonoOn_sin.lt_iff_lt (Ioo_subset_Icc_self hw.opening_sub_oppositeA_mem) hz
  rw [sin_zero, sub_neg] at hs
  rw [hw.partials.2.2, div_lt_iff₀ (sin_pos_of_mem_Ioo hw.angle_mem), zero_mul,
    ← sin_pi_div_two_sub, show π / 2 - (C.thetaOut j.castSucc - C.meanRailAngle j.castSucc) =
      C.meanRailAngle j.castSucc - C.oppositeA j by rw [oppositeA]; ring]
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hw.angle_mem.1).trans hs

theorem opening_lt_oppositeT_iff :
    C.meanRailAngle j.castSucc < C.oppositeT j ↔ C.meanRailAngle j.castSucc < C.oppositeA j := by
  rw [C.oppositeT_eq_arctan]
  exact Wedge.lt_tilt_arctan_iff hw.angle_mem (C.oppositeA_mem j)

theorem negative_direction_bounds (hτ : C.oppositeTau j < 0) :
    let w := C.meanRailAngle j.castSucc
    Wedge.D w (C.thetaOut j.castSucc) < 0 ∧ w < C.oppositeA j ∧ w < C.oppositeT j := by
  have hd := hw.D_neg_iff_oppositeTau_neg.mpr hτ
  have ha := hw.D_neg_iff_opening_lt_oppositeA.mp hd
  exact ⟨hd, ha, hw.opening_lt_oppositeT_iff.mpr ha⟩

theorem neg_k_mul_sin_eq :
    let w := C.meanRailAngle j.castSucc
    let A := C.oppositeA j
    (-Wedge.k (C.g j.castSucc.castSucc) (C.g j.castSucc.succ) w) * sin w =
      sin (A - w) * sin A := by
  dsimp only
  rw [hw.neg_k_eq_sin, div_mul_cancel₀ _ (sin_pos_of_mem_Ioo hw.angle_mem).ne',
    show π / 2 - C.thetaOut j.castSucc = -C.oppositeA j from (neg_sub _ _).symm,
    ← sub_eq_add_neg, ← neg_sub (C.oppositeA j), sin_neg, sin_neg, neg_mul_neg]

theorem tilt_product_le_neg_k {δ : ℝ} (hδ : 0 ≤ δ)
    (hle : δ ≤ C.oppositeA j - C.meanRailAngle j.castSucc) :
    let w := C.meanRailAngle j.castSucc
    sin δ * sin (w + δ) ≤ -Wedge.k (C.g j.castSucc.castSucc) (C.g j.castSucc.succ) w * sin w := by
  dsimp only
  rw [hw.neg_k_mul_sin_eq]
  exact Wedge.tilt_product_le hw.angle_mem.1.le hδ hle (C.oppositeA_mem j).2.le

theorem tiltBound_of_le_oppositeA_sub_opening {δ : ℝ} (hδ : 0 ≤ δ)
    (hle : δ ≤ C.oppositeA j - C.meanRailAngle j.castSucc) : C.TiltBound j δ := by
  have hκ := (mul_pos (by norm_num : (0 : ℝ) < 4 / 5) hw.angle_mem.1).trans hw.curvature_estimate.1
  refine (hw.tilt_product_le_neg_k hδ hle).trans_lt ?_
  rw [mul_comm (sin _)]
  exact mul_lt_mul_of_pos_right (neg_lt_iff_pos_add.mpr hκ) (sin_pos_of_mem_Ioo hw.angle_mem)

end IsWedge
end DiskChain
end DelaunayStretch
