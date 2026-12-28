module

public import DelaunayStretch.Criticality.OppositeTiltArctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Real Set Side

namespace Wedge

theorem projection_at_opening_pos_iff {w : ℝ} (hw : w ∈ Ioo 0 π) (δ κ : ℝ) :
    0 < κ + sin (-δ) * sin (w - (-δ)) / sin w ↔
      sin δ * sin (w + δ) < sin w * κ := by
  rw [sin_neg, sub_neg_eq_add, neg_mul, neg_div, ← sub_eq_add_neg, sub_pos,
    div_lt_iff₀ (sin_pos_of_mem_Ioo hw), mul_comm κ]

theorem projection_pos_of_tilt_bound {w η δ κ : ℝ} (hw : w ∈ Ioo 0 π)
    (hη : η ∈ Ioo 0 π) (hle : w ≤ η)
    (hb : sin δ * sin (w + δ) < sin w * κ) :
    0 < κ + sin (-δ) * sin (η - (-δ)) / sin η :=
  ((projection_at_opening_pos_iff hw δ κ).mpr hb).trans_le
    (add_le_add_right (monotoneOn_projection (-δ) hw hη hle) _)

theorem t_eq_add_mul_tan (w β : ℝ) : t w β = w + K w * tan (β - π / 2) := by
  rw [t, tan_eq_sin_div_cos, sin_sub_pi_div_two, cos_sub_pi_div_two, neg_div,
    mul_neg, cot_eq_cos_div_sin, sub_eq_add_neg]

theorem partials_eq_direction (w β : ℝ) :
    let T := arctan (t w β)
    let τ := T - (β - π / 2)
    E w β = cos τ / cos T ∧ D w β = sin τ / cos T := by
  intro T τ
  have hc : 0 < cos T := cos_arctan_pos _
  have hs : sin T = t w β * cos T := by
    rw [← div_eq_iff hc.ne', ← tan_eq_sin_div_cos]
    exact tan_arctan _
  unfold τ
  rw [eq_div_iff hc.ne', eq_div_iff hc.ne', cos_sub T, sin_sub T,
    sin_sub_pi_div_two, cos_sub_pi_div_two, hs, E, D]
  constructor <;> ring

end Wedge

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

theorem neg_normalAngle_mem (hφ : C.normalAngle j < 0) :
    -C.normalAngle j ∈ Ioo 0 (π / 2) :=
  ⟨neg_pos.mpr hφ, (neg_le_abs _).trans_lt (C.normalAngle_spec j).1⟩

def TiltBound (δ : ℝ) : Prop :=
  let w := C.meanRailAngle j.castSucc
  sin δ * sin (w + δ) < sin w * C.oppositeKappa j

theorem opposite_projection_pos_of_tilt_bound {δ : ℝ} (hz : C.rail j.castSucc upper = 0)
    (hφ : C.normalAngle j = -δ) (hb : C.TiltBound j δ) :
    let φ := C.normalAngle j
    let η := C.oppositeEta j
    0 < C.oppositeKappa j + sin φ * sin (η - φ) / sin η := by
  have hw : C.IsWedge j.castSucc := ⟨upper, hz⟩
  dsimp only
  rw [hφ]
  exact Wedge.projection_pos_of_tilt_bound hw.angle_mem (C.oppositeEta_mem j)
    (C.meanRailAngle_lt_oppositeEta j hz).le hb

theorem oppositeM_pos_of_tilt_bound {δ : ℝ} (hz : C.rail j.castSucc upper = 0)
    (hφ : C.normalAngle j = -δ) (hb : C.TiltBound j δ) : 0 < C.oppositeM j :=
  (C.opposite_projection_pos_of_tilt_bound j hz hφ hb).trans_le (C.oppositeM_ge_sin j)

theorem OppositeTies.oppositeM_pos_of_tilt_bounds {C : DiskChain n} {j : Fin n}
    (h : C.OppositeTies j) {δ : ℝ} (hφ : C.normalAngle j = -δ)
    (h₁ : C.TiltBound j δ) (h₂ : (C.symmetry .reverse).TiltBound j.rev δ) :
    0 < C.oppositeM j ∧ 0 < (C.symmetry .reverse).oppositeM j.rev :=
  ⟨C.oppositeM_pos_of_tilt_bound j h.left hφ h₁,
    (C.symmetry .reverse).oppositeM_pos_of_tilt_bound j.rev h.reverse.left
      ((C.reverse_normalAngle j).trans hφ) h₂⟩

def oppositeA : ℝ := C.thetaOut j.castSucc - π / 2

def oppositeT : ℝ := arctan (Wedge.t (C.meanRailAngle j.castSucc) (C.thetaOut j.castSucc))

def oppositeTau : ℝ := C.oppositeT j - C.oppositeA j

theorem oppositeA_mem : C.oppositeA j ∈ Ioo (-(π / 2)) (π / 2) := by
  obtain ⟨hl, hu⟩ := (C.chordAngle_spec j (Or.inl rfl)).1
  rw [oppositeA, thetaOut_castSucc]
  constructor <;> linarith only [hl, hu]

theorem gateDelta_eq_add_oppositeA :
    C.gateDelta j = C.oppositeA j + (C.symmetry .reverse).oppositeA j.rev := by
  rw [C.gateDelta_eq_exit_angles, oppositeA, oppositeA]
  ring

theorem half_gateDelta_mem : C.gateDelta j / 2 ∈ Ioo 0 (π / 2) :=
  ⟨half_pos (C.gateDelta_mem j).1, div_lt_div_of_pos_right (C.gateDelta_mem j).2 zero_lt_two⟩

theorem arctan_tan_half_gateDelta : arctan (tan (C.gateDelta j / 2)) = C.gateDelta j / 2 := by
  obtain ⟨hl, hu⟩ := C.half_gateDelta_mem j
  exact arctan_tan ((neg_lt_zero.mpr pi_div_two_pos).trans hl) hu

theorem oppositeT_eq_arctan :
    let w := C.meanRailAngle j.castSucc
    C.oppositeT j = arctan (w + Wedge.K w * tan (C.oppositeA j)) := by
  rw [oppositeT, Wedge.t_eq_add_mul_tan, oppositeA]

theorem cos_oppositeT_pos : 0 < cos (C.oppositeT j) := cos_arctan_pos _

theorem oppositePartials_components :
    x (C.oppositePartials j) = cos (C.oppositeTau j) / cos (C.oppositeT j) ∧
    y (C.oppositePartials j) = sin (C.oppositeTau j) / cos (C.oppositeT j) :=
  Wedge.partials_eq_direction (C.meanRailAngle j.castSucc) (C.thetaOut j.castSucc)

theorem oppositePartials_eq_direction :
    C.oppositePartials j = (cos (C.oppositeT j))⁻¹ •
      (!₂[cos (C.oppositeTau j), sin (C.oppositeTau j)] : Pt) := by
  obtain ⟨hx, hy⟩ := C.oppositePartials_components j
  rw [div_eq_inv_mul] at hx hy
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩)

theorem norm_oppositePartials : ‖C.oppositePartials j‖ = (cos (C.oppositeT j))⁻¹ := by
  have hu : ‖(!₂[cos (C.oppositeTau j), sin (C.oppositeTau j)] : Pt)‖ = 1 := by
    simpa only [cos_neg, sin_neg, neg_neg] using norm_rotationAxis (-C.oppositeTau j)
  rw [C.oppositePartials_eq_direction, norm_smul, hu, mul_one, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (C.cos_oppositeT_pos j))]

theorem tan_oppositeTau :
    tan (C.oppositeTau j) = y (C.oppositePartials j) / x (C.oppositePartials j) := by
  obtain ⟨hx, hy⟩ := C.oppositePartials_components j
  rw [hx, hy, div_div_div_cancel_right₀ (C.cos_oppositeT_pos j).ne', tan_eq_sin_div_cos]

theorem IsWedge.oppositeTau_mem {C : DiskChain n} {j : Fin n} (hw : C.IsWedge j.castSucc) :
    C.oppositeTau j ∈ Ioo (-(π / 2)) (π / 2) := by
  have he : 0 < x (C.oppositePartials j) := hw.E_pos
  rw [(C.oppositePartials_components j).1, div_pos_iff_of_pos_right (C.cos_oppositeT_pos j)] at he
  have ht : C.oppositeT j ∈ Ioo (-(π / 2)) (π / 2) := arctan_mem_Ioo _
  have ha := C.oppositeA_mem j
  have hu : |C.oppositeTau j| < π := by
    rw [oppositeTau, abs_lt]
    constructor <;> linarith only [ht.1, ht.2, ha.1, ha.2]
  apply abs_lt.mp
  by_contra! h
  have hc := cos_nonpos_of_pi_div_two_le_of_le h (hu.le.trans (le_add_of_nonneg_right
    pi_div_two_pos.le))
  rw [cos_abs] at hc
  exact he.not_ge hc

theorem oppositeTau_sum_eq :
    let R := C.symmetry .reverse
    C.oppositeTau j + R.oppositeTau j.rev =
      (C.oppositeT j - C.gateDelta j / 2) + (R.oppositeT j.rev - C.gateDelta j / 2) := by
  dsimp only
  rw [oppositeTau, oppositeTau, C.gateDelta_eq_add_oppositeA]
  ring

theorem direction_bounds_of_slide_bounds
    (h₁ : tan (C.gateDelta j / 2) ≤ Wedge.t (C.meanRailAngle j.castSucc) (C.thetaOut j.castSucc))
    (h₂ : let R := C.symmetry .reverse
          tan (C.gateDelta j / 2) ≤
            Wedge.t (R.meanRailAngle j.rev.castSucc) (R.thetaOut j.rev.castSucc)) :
    let R := C.symmetry .reverse
    C.gateDelta j / 2 ≤ C.oppositeT j ∧ C.gateDelta j / 2 ≤ R.oppositeT j.rev ∧
      0 ≤ C.oppositeTau j + R.oppositeTau j.rev := by
  have hl := (C.arctan_tan_half_gateDelta j).symm.trans_le (arctan_mono h₁)
  have hr := (C.arctan_tan_half_gateDelta j).symm.trans_le (arctan_mono h₂)
  refine ⟨hl, hr, ?_⟩
  rw [C.oppositeTau_sum_eq]
  exact add_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)

namespace OppositeTies

variable {C : DiskChain n} {j : Fin n} (h : C.OppositeTies j)
include h

theorem oppositeTau_bounds :
    C.oppositeTau j ∈ Ioo (-(π / 2)) (π / 2) ∧
    (C.symmetry .reverse).oppositeTau j.rev ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨h.left_wedge.oppositeTau_mem, h.reverse.left_wedge.oppositeTau_mem⟩

end OppositeTies
end DiskChain
end DelaunayStretch
