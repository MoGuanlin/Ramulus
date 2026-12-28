module

public import DelaunayStretch.Criticality.OppositeTiltNegativeDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Real Set

namespace Wedge

variable {w δ A : ℝ}

theorem tilt_shift_bounds {B T T' Δ : ℝ} (hΔ : Δ = A + B) (hδ : T' - B ≤ -δ)
    (hT : Δ / 2 ≤ T) (hT' : Δ / 2 ≤ T') :
    δ + A ≤ Δ - T' ∧ δ + A ≤ T ∧ δ + A ≤ 2 * T - max T T' := by
  have h₁ : δ + A ≤ Δ - T' := by linarith only [hδ, hΔ]
  have h₂ := h₁.trans (show Δ - T' ≤ T by linarith only [hT, hT'])
  refine ⟨h₁, h₂, le_sub_comm.mpr (max_le ?_ ?_)⟩
  · linarith only [h₂]
  · linarith only [h₁, hT]

theorem tilt_product_shift (w δ A : ℝ) :
    sin δ * sin (w + δ) + sin A * sin (w - A) =
      sin (δ + A) * sin (w + δ - A) := by
  set z := w + δ - A
  rw [show w + δ = z + A from (sub_add_cancel _ _).symm,
    show w - A = z - δ by unfold z; ring, sin_add z, sin_sub z, sin_add δ]
  ring

theorem shifted_tilt_angles (hw : 0 < w) (hδ : δ ∈ Ioo 0 (π / 2))
    (hA : w - A < π / 2) (hv : δ + A ≤ w) :
    w + δ - A ∈ Ioo 0 π ∧ δ + A ∈ Ioc (-(π / 2)) w := by
  refine ⟨⟨?_, ?_⟩, ?_, hv⟩
  · linarith only [hδ.1, hv]
  · linarith only [hδ.2, hA]
  · linarith only [hw, hδ.1, hA]

end Wedge

namespace DiskChain

variable {n : ℕ} {C : DiskChain n} {j : Fin n}

def oppositeVStar (C : DiskChain n) (j : Fin n) : ℝ := -C.normalAngle j + C.oppositeA j

namespace IsWedge

variable (hw : C.IsWedge j.castSucc)
include hw

theorem nonnegative_direction_bounds (hτ : 0 ≤ C.oppositeTau j) :
    let w := C.meanRailAngle j.castSucc
    let A := C.oppositeA j
    0 ≤ Wedge.D w (C.thetaOut j.castSucc) ∧ w - π / 2 < A ∧ A ≤ w ∧ C.oppositeT j ≤ w := by
  have hd := (not_congr hw.D_neg_iff_oppositeTau_neg).mpr hτ.not_gt
  have ha := (not_congr hw.D_neg_iff_opening_lt_oppositeA).mp hd
  exact ⟨not_lt.mp hd, sub_lt_comm.mp hw.opening_sub_oppositeA_mem.2, not_lt.mp ha,
    not_lt.mp ((not_congr hw.opening_lt_oppositeT_iff).mpr ha)⟩

theorem k_mul_sin_eq :
    let w := C.meanRailAngle j.castSucc
    let A := C.oppositeA j
    Wedge.k (C.g j.castSucc.castSucc) (C.g j.castSucc.succ) w * sin w =
      sin A * sin (w - A) := by
  have he := hw.neg_k_mul_sin_eq
  dsimp only at he ⊢
  rw [← neg_sub (C.meanRailAngle j.castSucc) (C.oppositeA j), sin_neg,
    neg_mul, neg_mul, neg_inj, mul_comm (sin _)] at he
  exact he

theorem tilt_product_shift (δ : ℝ) :
    let w := C.meanRailAngle j.castSucc
    let k := Wedge.k (C.g j.castSucc.castSucc) (C.g j.castSucc.succ) w
    let A := C.oppositeA j
    sin δ * sin (w + δ) + k * sin w = sin (δ + A) * sin (w + δ - A) := by
  dsimp only
  rw [hw.k_mul_sin_eq, Wedge.tilt_product_shift]

theorem tiltBound_iff_shifted_product (δ : ℝ) :
    let w := C.meanRailAngle j.castSucc
    let k := Wedge.k (C.g j.castSucc.castSucc) (C.g j.castSucc.succ) w
    let A := C.oppositeA j
    C.TiltBound j δ ↔ sin (δ + A) * sin (w + δ - A) < sin w * (C.oppositeKappa j + k) := by
  dsimp only [TiltBound]
  rw [← hw.tilt_product_shift, mul_add, mul_comm (sin _) (Wedge.k _ _ _), add_lt_add_iff_right]

variable {δ : ℝ}

theorem tiltBound_of_shifted_product_le
    (hle : let w := C.meanRailAngle j.castSucc
           let A := C.oppositeA j
           sin (δ + A) * sin (w + δ - A) ≤ 4 / 5 * w * sin w) :
    C.TiltBound j δ := by
  apply (hw.tiltBound_iff_shifted_product δ).mpr
  refine hle.trans_lt ?_
  rw [mul_comm (sin _)]
  exact mul_lt_mul_of_pos_right hw.curvature_estimate.1 (sin_pos_of_mem_Ioo hw.angle_mem)

theorem tiltBound_of_shift_nonpos (hδ : δ ∈ Ioo 0 (π / 2)) (hv : δ + C.oppositeA j ≤ 0) :
    C.TiltBound j δ := by
  obtain ⟨hz, hl, _⟩ := Wedge.shifted_tilt_angles hw.angle_mem.1 hδ
    hw.opening_sub_oppositeA_mem.2 (hv.trans hw.angle_mem.1.le)
  have hs := sin_nonpos_of_nonpos_of_neg_pi_le hv
    ((neg_le_neg (half_lt_self pi_pos).le).trans hl.le)
  apply hw.tiltBound_of_shifted_product_le
  exact (mul_nonpos_of_nonpos_of_nonneg hs (sin_pos_of_mem_Ioo hz).le).trans
    (mul_nonneg (mul_nonneg (by norm_num) hw.angle_mem.1.le) (sin_pos_of_mem_Ioo hw.angle_mem).le)

theorem tiltBound_of_oppositeVStar_nonpos (hφ : C.normalAngle j < 0)
    (hv : C.oppositeVStar j ≤ 0) : C.TiltBound j (-C.normalAngle j) :=
  hw.tiltBound_of_shift_nonpos (C.neg_normalAngle_mem j hφ) hv

end IsWedge
end DiskChain
end DelaunayStretch
