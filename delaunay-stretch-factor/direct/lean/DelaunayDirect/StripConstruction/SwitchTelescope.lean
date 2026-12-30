import DelaunayDirect.StripConstruction.SwitchSchedule

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set DirectModel

namespace SwitchRun

variable {n : ℕ} (w : SwitchRun n) (e : ActiveEdge)

def surplus : ℝ := w.length e / e.D - (1 + w.ratio e)

theorem surplus_pos_iff :
    0 < w.surplus e ↔ e.D + (w.finish e).D < w.length e := by
  rw [surplus, sub_pos, ratio, ← div_self e.pos.ne', ← add_div,
    div_lt_div_iff_of_pos_right e.pos]

end SwitchRun

namespace SwitchSchedule

variable {b : ℝ} {n : ℕ} (h : SwitchSchedule b n)

include h in
theorem sin_baseAngle_pos {j : ℕ} (hj : j ≤ n) : 0 < sin (baseAngle b n j) := by
  have ha := h.angle_mem hj (left_mem_Icc.mpr (by positivity))
  rw [add_zero] at ha
  obtain ⟨hl, hu⟩ := angleRange_subset h.hb h.h1 ha
  exact sin_pos_of_pos_of_lt_pi hl (hu.trans (half_lt_self pi_pos))

include h in
theorem sin_initial_pos : 0 < sin (T_b b - 1 / (n : ℝ) ^ 2) := by
  rw [← baseAngle_zero]
  exact h.sin_baseAngle_pos (Nat.zero_le n)

theorem tied_incoming (i : Fin n) : (h.tied.q i).θ = baseAngle b n i.val := by
  rw [tied, h.incoming, mul_zero, add_zero]

theorem tied_outgoing (i : Fin n) :
    (h.tied.q i).θ - (h.tied.q i).δ = baseAngle b n (i.val + 1) := by
  rw [tied, h.outgoing, mul_zero, add_zero]

variable (e : ActiveEdge)

theorem tied_radius (i : Fin (n + 1)) :
    h.tied.radius e i = sin (baseAngle b n i.val) / sin (T_b b - 1 / (n : ℝ) ^ 2) := by
  induction i using Fin.induction with
  | zero =>
    rw [SwitchRun.radius_zero, Fin.val_zero, baseAngle_zero, div_self h.sin_initial_pos.ne']
  | succ i ih =>
    rw [SwitchRun.radius_succ, ih, SwitchControl.d, h.tied_outgoing, h.tied_incoming,
      Fin.val_castSucc, Fin.val_succ, div_mul_div_cancel₀' (h.sin_baseAngle_pos i.isLt.le).ne']

theorem tied_ratio :
    h.tied.ratio e = sin (R_b b - 1 / (n : ℝ) ^ 2) / sin (T_b b - 1 / (n : ℝ) ^ 2) := by
  rw [← SwitchRun.radius_last, h.tied_radius, Fin.val_last, h.baseAngle_last]

theorem tied_side (i : Fin n) :
    h.tied.radius e i.castSucc * (h.tied.q i).s =
      sin (b / n) / sin (T_b b - 1 / (n : ℝ) ^ 2) := by
  rw [h.tied_radius, SwitchControl.s, h.tied_incoming, Fin.val_castSucc,
    div_mul_div_cancel₀' (h.sin_baseAngle_pos i.isLt.le).ne']
  rfl

theorem tied_dist (i : Fin n) :
    dist (h.tied.state e i.succ).B (h.tied.state e i.castSucc).B / e.D =
      sin (b / n) / sin (T_b b - 1 / (n : ℝ) ^ 2) := by
  rw [SwitchRun.state_succ, SwitchState.moving_length, mul_div_right_comm]
  exact h.tied_side e i

theorem tied_length :
    h.tied.length e / e.D = n * sin (b / n) / sin (T_b b - 1 / (n : ℝ) ^ 2) := by
  rw [SwitchRun.length_normalized]
  simp only [h.tied_side, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_assoc]

theorem tied_surplus :
    h.tied.surplus e =
      (n * sin (b / n) - sin (T_b b - 1 / (n : ℝ) ^ 2) - sin (R_b b - 1 / (n : ℝ) ^ 2)) /
      sin (T_b b - 1 / (n : ℝ) ^ 2) := by
  rw [SwitchRun.surplus, h.tied_length, h.tied_ratio, sub_div, sub_div,
    div_self h.sin_initial_pos.ne', sub_add_eq_sub_sub]

end SwitchSchedule
end DelaunayDirect.StripConstruction
