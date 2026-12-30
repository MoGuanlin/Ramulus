module

public import DelaunayStretch.Criticality.OppositeProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Side

namespace Wedge

variable {w B φ η : ℝ}

theorem strictAntiOn_cot : StrictAntiOn cot (Ioo 0 π) := by
  intro x hx y hy hxy
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin,
    div_lt_div_iff₀ (sin_pos_of_mem_Ioo hy) (sin_pos_of_mem_Ioo hx)]
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) ((sub_lt_self y hx.1).trans hy.2)
  rwa [sin_sub, sub_pos, mul_comm (sin y)] at hs

theorem monotoneOn_projection (φ : ℝ) :
    MonotoneOn (fun η => sin φ * sin (η - φ) / sin η) (Ioo 0 π) := by
  intro x hx y hy hxy
  dsimp only
  rw [projection_eq_cot hx, projection_eq_cot hy]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (strictAntiOn_cot.antitoneOn hx hy hxy) (sq_nonneg _)) _

theorem antitoneOn_sin_add_div_sin (hB : B ∈ Icc 0 π) :
    AntitoneOn (fun t => sin (t + B) / sin t) (Ioo 0 π) := by
  have he (t : ℝ) (ht : t ∈ Ioo 0 π) :
      sin (t + B) / sin t = cos B + cot t * sin B := by
    rw [sin_add, add_div, mul_div_cancel_left₀ _ (sin_pos_of_mem_Ioo ht).ne',
      cot_eq_cos_div_sin, div_mul_eq_mul_div]
  intro x hx y hy hxy
  dsimp only
  rw [he y hy, he x hx]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (strictAntiOn_cot.antitoneOn hx hy hxy) (sin_nonneg_of_mem_Icc hB)) _

theorem projection_eq_neg_loss (φ η : ℝ) :
    sin φ * sin (η - φ) / sin η = -(sin φ * sin (φ - η) / sin η) := by
  rw [← neg_sub φ η, sin_neg, mul_neg, neg_div]

theorem antitoneOn_projection_loss (φ : ℝ) :
    AntitoneOn (fun η => sin φ * sin (φ - η) / sin η) (Ioo 0 π) := by
  intro x hx y hy hxy
  simpa only [projection_eq_neg_loss, neg_le_neg_iff] using monotoneOn_projection φ hx hy hxy

theorem projection_nonneg (hη : η ∈ Ioo 0 π) (hφ : 0 ≤ φ) (hle : φ ≤ η) :
    0 ≤ sin φ * sin (η - φ) / sin η := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hφ (hle.trans hη.2.le)
  have hd := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) ((sub_le_self η hφ).trans hη.2.le)
  exact div_nonneg (mul_nonneg hs hd) (sin_pos_of_mem_Ioo hη).le

theorem projection_loss_le (hw : 0 < w) (hB : 0 ≤ B) (hs : w + B ≤ π / 2)
    (hφ : φ ≤ π / 2) (hwη : w ≤ η) (hBη : φ - B ≤ η) (hηφ : η ≤ φ) :
    sin φ * sin (φ - η) / sin η ≤ sin (w + B) * sin B / sin w := by
  have hη : η ∈ Ioo 0 π :=
    ⟨hw.trans_le hwη, (hηφ.trans hφ).trans_lt (half_lt_self pi_pos)⟩
  have hwm : w ∈ Ioo 0 π := ⟨hw, hwη.trans_lt hη.2⟩
  have hB' : B ≤ π / 2 := (le_add_of_nonneg_left hw.le).trans hs
  have hBm : B ∈ Icc 0 π := ⟨hB, hB'.trans (half_lt_self pi_pos).le⟩
  have hm := antitoneOn_projection_loss φ
  rcases le_total φ (w + B) with h | h
  · refine (hm hwm hη hwη).trans (div_le_div_of_nonneg_right ?_ (sin_pos_of_mem_Ioo hwm).le)
    have hd : 0 ≤ φ - w := sub_nonneg.mpr (hwη.trans hηφ)
    have hd' : φ - w ≤ B := sub_le_iff_le_add'.mpr h
    have hl := neg_nonpos.mpr pi_div_two_pos.le
    exact mul_le_mul
      (sin_le_sin_of_le_of_le_pi_div_two (hl.trans (hη.1.le.trans hηφ)) hs h)
      (sin_le_sin_of_le_of_le_pi_div_two (hl.trans hd) hB' hd')
      (sin_nonneg_of_nonneg_of_le_pi hd (hd'.trans hBm.2))
      (sin_nonneg_of_nonneg_of_le_pi (add_nonneg hw.le hB) (hs.trans (half_lt_self pi_pos).le))
  · have hwφ : w ≤ φ - B := le_sub_iff_add_le.mpr h
    have ht : φ - B ∈ Ioo 0 π := ⟨hw.trans_le hwφ, hBη.trans_lt hη.2⟩
    refine (hm ht hη hBη).trans ?_
    dsimp only
    rw [sub_sub_cancel, mul_div_right_comm, mul_div_right_comm]
    have hr := antitoneOn_sin_add_div_sin hBm hwm ht hwφ
    dsimp only at hr
    rw [sub_add_cancel] at hr
    exact mul_le_mul_of_nonneg_right hr (sin_nonneg_of_mem_Icc hBm)

end Wedge

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

theorem IsWedge.neg_k_eq_sin {C : DiskChain n} {i : Fin (n + 1)} (hw : C.IsWedge i) :
    let B := π / 2 - C.thetaOut i
    let w := C.meanRailAngle i
    (-Wedge.k (C.g i.castSucc) (C.g i.succ) w) = sin (w + B) * sin B / sin w := by
  dsimp only
  rw [hw.k_eq, neg_div, neg_neg,
    show C.meanRailAngle i + (π / 2 - C.thetaOut i) = π / 2 - C.thetaIn i by
      rw [meanRailAngle]
      ring,
    sin_pi_div_two_sub, sin_pi_div_two_sub]

theorem projection_loss_le_neg_k (hz : C.rail j.castSucc upper = 0)
    (hη : C.oppositeEta j ≤ C.normalAngle j) :
    let φ := C.normalAngle j
    let η := C.oppositeEta j
    sin φ * sin (φ - η) / sin η ≤
      -Wedge.k (C.g j.castSucc.castSucc) (C.g j.castSucc.succ) (C.meanRailAngle j.castSucc) := by
  have hw : C.IsWedge j.castSucc := ⟨upper, hz⟩
  have he := C.exit_sub_pi_div_two_lt_oppositeEta j
  dsimp only
  rw [hw.neg_k_eq_sin]
  refine Wedge.projection_loss_le hw.angle_mem.1 ?_ ?_ (abs_lt.mp (C.normalAngle_spec j).1).2.le
    (C.meanRailAngle_lt_oppositeEta j hz).le ?_ hη
  · linarith only [he, hη]
  · rw [meanRailAngle]
    linarith only [hw.chordAngles.1]
  · linarith only [he]

theorem lt_opposite_projection_of_eta_le (hz : C.rail j.castSucc upper = 0)
    (hη : C.oppositeEta j ≤ C.normalAngle j) :
    let φ := C.normalAngle j
    let η := C.oppositeEta j
    4 / 5 * C.meanRailAngle j.castSucc < C.oppositeKappa j + sin φ * sin (η - φ) / sin η := by
  have hw : C.IsWedge j.castSucc := ⟨upper, hz⟩
  have hl := C.projection_loss_le_neg_k j hz hη
  dsimp only at hl ⊢
  rw [Wedge.projection_eq_neg_loss]
  refine hw.curvature_estimate.1.trans_le (add_le_add_right ?_ _)
  simpa only [neg_neg] using neg_le_neg hl

theorem opposite_projection_pos_of_nonneg_tilt (hz : C.rail j.castSucc upper = 0)
    (hφ : 0 ≤ C.normalAngle j) :
    let φ := C.normalAngle j
    let η := C.oppositeEta j
    0 < C.oppositeKappa j + sin φ * sin (η - φ) / sin η := by
  have hw : C.IsWedge j.castSucc := ⟨upper, hz⟩
  rcases le_total (C.normalAngle j) (C.oppositeEta j) with h | h
  · exact add_pos_of_pos_of_nonneg hw.oppositeKappa_pos
      (Wedge.projection_nonneg (C.oppositeEta_mem j) hφ h)
  · exact (mul_pos (by norm_num : (0 : ℝ) < 4 / 5) hw.angle_mem.1).trans
      (C.lt_opposite_projection_of_eta_le j hz h)

theorem oppositeM_pos_of_nonneg_tilt (hz : C.rail j.castSucc upper = 0)
    (hφ : 0 ≤ C.normalAngle j) : 0 < C.oppositeM j :=
  (C.opposite_projection_pos_of_nonneg_tilt j hz hφ).trans_le (C.oppositeM_ge_sin j)

theorem OppositeTies.oppositeM_pos_of_nonneg_tilt {C : DiskChain n} {j : Fin n}
    (h : C.OppositeTies j) (hφ : 0 ≤ C.normalAngle j) :
    0 < C.oppositeM j ∧ 0 < (C.symmetry .reverse).oppositeM j.rev :=
  ⟨C.oppositeM_pos_of_nonneg_tilt j h.left hφ,
    (C.symmetry .reverse).oppositeM_pos_of_nonneg_tilt j.rev h.reverse.left
      (by rwa [C.reverse_normalAngle])⟩

end DiskChain
end DelaunayStretch
