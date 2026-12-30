module

public import DelaunayStretch.Criticality.OppositeSecondVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Side

theorem Disk.axialLeft_eq_centerAngle (O : Disk) :
    O.axialLeft = x O.center - O.radius * cos O.centerAngle := by
  rw [Disk.axialLeft, Disk.centerAngle, cos_arcsin, ← Wedge.mul_halfWidth_div O.radius_pos]
  rfl

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def oppositeX₀ : ℝ :=
  (x (C.pos (.gate j upper)) - (C.disk j.castSucc).axialLeft) / C.g j.castSucc.succ

theorem x_tipVector_sub_oppositeX₀ :
    x (C.tipVector j) - C.oppositeX₀ j =
      ((C.disk j.castSucc).axialLeft - x (C.pos .source)) / C.g j.castSucc.succ := by
  rw [C.x_tipVector, oppositeX₀, ← sub_div, sub_sub_sub_cancel_left]

theorem oppositeX₀_le : C.oppositeX₀ j ≤ x (C.tipVector j) := by
  rw [← sub_nonneg, C.x_tipVector_sub_oppositeX₀]
  exact div_nonneg (sub_nonneg.mpr (C.axial_bounds j.castSucc).1) (C.g_pos j).le

theorem oppositeX₀_eq :
    let O := C.disk j.castSucc
    C.oppositeX₀ j = O.radius / C.g j.castSucc.succ *
      (cos O.centerAngle - cos (C.thetaOut j.castSucc - C.normalAngle j)) := by
  dsimp only
  rw [oppositeX₀, (C.gate_eq_arcPoint j (Or.inl rfl)).1, Disk.x_arcPoint,
    sin_sub_pi_div_two, mul_neg, ← sub_eq_add_neg, Disk.axialLeft_eq_centerAngle,
    sub_sub_sub_cancel_left, thetaOut_castSucc, div_mul_eq_mul_div, mul_sub]

theorem y_tipVector_eq_angles :
    let O := C.disk j.castSucc
    y (C.tipVector j) = O.radius / C.g j.castSucc.succ *
      (sin O.centerAngle + sin (C.thetaOut j.castSucc - C.normalAngle j)) := by
  intro O
  rw [C.y_tipVector, (C.gate_eq_arcPoint j (Or.inl rfl)).1]
  change upper.height (O.arcPoint upper _) / _ = _
  rw [Disk.height_arcPoint, cos_sub_pi_div_two, Side.height, thetaOut_castSucc,
    div_mul_eq_mul_div, mul_add, (O.centerAngle_spec (C.abs_y_center_lt_radius _)).2,
    mul_div_cancel₀ _ O.radius_pos.ne']

theorem oppositeX₀_advance_eq :
    C.oppositeX₀ j + y (C.tipVector j) * tan (C.normalAngle j) =
      (x (C.contact j.castSucc.succ) - (C.disk j.castSucc).axialLeft) / C.g j.castSucc.succ := by
  rw [← sub_sub_cancel (x (C.tipVector j)) (C.oppositeX₀ j), C.x_tipVector_sub_oppositeX₀,
    sub_add_eq_add_sub, C.tipVector_advance_eq, ← sub_div, sub_sub_sub_cancel_right]

theorem oppositeX₀_advance_pos :
    0 < C.oppositeX₀ j + y (C.tipVector j) * tan (C.normalAngle j) := by
  rw [C.oppositeX₀_advance_eq]
  exact div_pos (sub_pos.mpr (C.contact_mem_axialIntervals j).1.1) (C.g_pos j)

theorem oppositeX₀_projection_pos :
    0 < C.oppositeX₀ j * cos (C.normalAngle j) + y (C.tipVector j) * sin (C.normalAngle j) := by
  have hc := C.cos_normalAngle_pos j
  simpa only [add_mul, mul_assoc, tan_mul_cos hc.ne'] using mul_pos (C.oppositeX₀_advance_pos j) hc

theorem oppositeX₀_projection_eq :
    let O := C.disk j.castSucc
    let φ := C.normalAngle j
    C.oppositeX₀ j * cos φ + y (C.tipVector j) * sin φ =
      O.radius / C.g j.castSucc.succ * (cos (O.centerAngle - φ) - cos (C.thetaOut j.castSucc)) := by
  intro O φ
  have he (β : ℝ) : cos β = cos (β - φ) * cos φ - sin (β - φ) * sin φ := by
    rw [← cos_add, sub_add_cancel]
  rw [C.oppositeX₀_eq, C.y_tipVector_eq_angles, cos_sub O.centerAngle φ, he (C.thetaOut j.castSucc)]
  ring

def oppositeEta : ℝ :=
  (C.thetaOut j.castSucc + C.normalAngle j - (C.disk j.castSucc).centerAngle) / 2

theorem oppositeEta_mem : C.oppositeEta j ∈ Ioo 0 π := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (C.chordAngle_bounds j (Or.inl rfl)).1
  have hb := (C.chordAngle_spec j (Or.inl rfl)).1.2
  rw [oppositeEta, thetaOut_castSucc]
  constructor <;> linarith only [hl, hu, hb]

theorem exit_sub_pi_div_two_lt_oppositeEta :
    C.thetaOut j.castSucc + C.normalAngle j - π / 2 < C.oppositeEta j := by
  have he := (C.chordAngle_bounds j (Or.inl rfl)).2
  rw [lt_sub_comm] at he
  rw [oppositeEta, thetaOut_castSucc]
  linarith only [(le_abs_self _).trans_lt he]

theorem IsWedge.abs_centerAngle_sub_phiIn_lt {C : DiskChain n} {i : Fin (n + 1)}
    (hw : C.IsWedge i) : |(C.disk i).centerAngle - C.phiIn i| < C.thetaIn i := by
  cases i using Fin.cases with
  | zero => exact (hw.internal.1 rfl).elim
  | succ k =>
    rw [phiIn_succ, thetaIn_succ]
    exact (C.chordAngle_bounds k (Or.inr rfl)).1

theorem meanRailAngle_lt_oppositeEta (hz : C.rail j.castSucc upper = 0) :
    C.meanRailAngle j.castSucc < C.oppositeEta j := by
  have hw : C.IsWedge j.castSucc := ⟨upper, hz⟩
  have hi := (le_abs_self _).trans_lt hw.abs_centerAngle_sub_phiIn_lt
  have he := (C.upper_rail_eq_zero_iff _).mp hz
  rw [phiOut_castSucc, meanRailAngle] at he
  rw [oppositeEta, meanRailAngle]
  linarith only [hi, he]

end DiskChain

namespace Wedge

theorem monotoneOn_contact_fraction {H : ℝ} (hH : 0 ≤ H) (φ : ℝ) :
    MonotoneOn (fun X => X * sin φ / (X * cos φ + H * sin φ))
      {X | 0 < X * cos φ + H * sin φ} := by
  intro X₀ h₀ X h hX
  rw [div_le_div_iff₀ h₀ h, ← sub_nonneg]
  convert mul_nonneg (mul_nonneg (sub_nonneg.mpr hX) hH) (sq_nonneg (sin φ)) using 1
  ring

theorem axial_sine_products (β φ γ : ℝ) :
    let η := (β + φ - γ) / 2
    cos γ - cos (β - φ) = 2 * sin (β - η) * sin (η - φ) ∧
    cos (γ - φ) - cos β = 2 * sin (β - η) * sin η := by
  intro η
  rw [two_mul_sin_mul_sin, two_mul_sin_mul_sin,
    show β - η - (η - φ) = γ by unfold η; ring,
    show β - η + (η - φ) = β - φ by ring,
    show β - η - η = γ - φ by unfold η; ring, sub_add_cancel]
  exact ⟨rfl, rfl⟩

theorem projection_eq_cot {η : ℝ} (hη : η ∈ Ioo 0 π) (φ : ℝ) :
    sin φ * sin (η - φ) / sin η = sin φ * cos φ - sin φ ^ 2 * cot η := by
  have hs := sin_pos_of_mem_Ioo hη
  rw [sin_sub, cot_eq_cos_div_sin]
  field_simp

end Wedge

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

theorem oppositeX₀_fraction_le :
    let X := x (C.tipVector j)
    let H := y (C.tipVector j)
    let φ := C.normalAngle j
    C.oppositeX₀ j * sin φ / (C.oppositeX₀ j * cos φ + H * sin φ) ≤
      X * sin φ / (X * cos φ + H * sin φ) :=
  Wedge.monotoneOn_contact_fraction (C.y_tipVector_pos j).le (C.normalAngle j)
    (C.oppositeX₀_projection_pos j) (C.tipVector_projection_pos j) (C.oppositeX₀_le j)

theorem oppositeX₀_fraction_eq :
    let H := y (C.tipVector j)
    let φ := C.normalAngle j
    let η := C.oppositeEta j
    C.oppositeX₀ j * sin φ / (C.oppositeX₀ j * cos φ + H * sin φ) =
      sin φ * sin (η - φ) / sin η := by
  obtain ⟨hx, hp⟩ := Wedge.axial_sine_products (C.thetaOut j.castSucc) (C.normalAngle j)
    (C.disk j.castSucc).centerAngle
  have hs := sin_pos_of_mem_Ioo (C.oppositeEta_mem j)
  dsimp only
  rw [div_eq_div_iff (C.oppositeX₀_projection_pos j).ne' hs.ne', C.oppositeX₀_projection_eq,
    C.oppositeX₀_eq, hx, hp, oppositeEta]
  ring

theorem oppositeM_ge_sin :
    let φ := C.normalAngle j
    let η := C.oppositeEta j
    C.oppositeKappa j + sin φ * sin (η - φ) / sin η ≤ C.oppositeM j :=
  add_le_add_right ((C.oppositeX₀_fraction_eq j).symm.trans_le (C.oppositeX₀_fraction_le j)) _

end DiskChain
end DelaunayStretch
