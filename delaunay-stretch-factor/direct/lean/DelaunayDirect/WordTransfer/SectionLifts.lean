module

public import DelaunayDirect.WordTransfer.SectionChord
public import DelaunayDirect.WordTransfer.SideParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace DelaunayDirect.WordTransfer.QueryFrame

open Real

structure CirclePosition (F : QueryFrame) (T : Triangle) (D : Pt) (θ : ℝ) : Prop where
  x_eq : F.X D = F.X T.circumdisk.center + T.circumdisk.radius * sin θ
  y_eq : F.Y D = F.Y T.circumdisk.center - T.circumdisk.radius * cos θ

variable {F : QueryFrame} {T : Triangle} {D P : Pt} {θ θ' : ℝ}

theorem CirclePosition.unique (h : F.CirclePosition T D θ) (h' : F.CirclePosition T D θ')
    (hθ : θ ∈ Set.Ioo (-(F.sectionAngle T)) (2 * π - F.sectionAngle T))
    (hθ' : θ' ∈ Set.Ioo (-(F.sectionAngle T)) (2 * π - F.sectionAngle T)) : θ = θ' := by
  have hs : sin θ = sin θ' := mul_left_cancel₀ T.circumdisk.radius_pos.ne'
    (add_left_cancel (h.x_eq.symm.trans h'.x_eq))
  have hc : cos θ = cos θ' := by
    apply mul_left_cancel₀ T.circumdisk.radius_pos.ne'
    linarith only [h.y_eq, h'.y_eq]
  apply sub_eq_zero.mp
  apply (cos_eq_one_iff_of_lt_of_lt (by linarith only [hθ.1, hθ'.2])
    (by linarith only [hθ.2, hθ'.1])).mp
  rw [cos_sub, hc, hs, ← sq, ← sq, cos_sq_add_sin_sq]

namespace CrossedSide.Incident

variable {s : F.CrossedSide} (h : s.Incident T)

include h

theorem upper_position : F.CirclePosition T s.A (s.φ + s.t T) := by
  obtain ⟨_, hc, hs⟩ := h.angle
  constructor
  · rw [h.center_X, W, F.X_midpoint, sin_add]
    linear_combination s.direction.2.1 / 2 - sin s.φ * hc - cos s.φ * hs
  · rw [h.center_Y, W, F.Y_midpoint, cos_add]
    linear_combination s.direction.2.2 / 2 + cos s.φ * hc - sin s.φ * hs

theorem lower_position : F.CirclePosition T s.B (s.φ - s.t T) := by
  obtain ⟨_, hc, hs⟩ := h.angle
  constructor
  · rw [h.center_X, W, F.X_midpoint, sin_sub]
    linear_combination -s.direction.2.1 / 2 - sin s.φ * hc + cos s.φ * hs
  · rw [h.center_Y, W, F.Y_midpoint, cos_sub]
    linear_combination -s.direction.2.2 / 2 + cos s.φ * hc + sin s.φ * hs

theorem normal_of_position (hd : F.CirclePosition T D θ) :
    s.normal D = T.circumdisk.radius * (cos (θ - s.φ) - cos (s.t T)) := by
  have hn := s.normal_sub D T.circumdisk.center
  have hc := h.angle.2.1
  unfold ξ at hc
  rw [hd.x_eq, hd.y_eq] at hn
  rw [cos_sub]
  linear_combination hn + hc

end CrossedSide.Incident

namespace InOpenChord

variable (h : F.InOpenChord T P)

include h

private theorem center_Y_eq :
    T.circumdisk.radius * cos (F.sectionAngle T) = F.Y T.circumdisk.center := by
  rw [h.cos_angle, mul_div_cancel₀ _ T.circumdisk.radius_pos.ne']

theorem entry_positions (hd : D ∈ T.vertices) (hy : F.Y D = 0) (hx : F.X D < F.X P) :
    F.CirclePosition T D (2 * π - F.sectionAngle T) ∧
    F.CirclePosition T D (-(F.sectionAngle T)) := by
  constructor <;> constructor
  · rw [sin_two_pi_sub, mul_neg, ← sub_eq_add_neg, h.X_entry hd hy hx]
  · rw [cos_two_pi_sub, h.center_Y_eq, sub_self, hy]
  · rw [sin_neg, mul_neg, ← sub_eq_add_neg, h.X_entry hd hy hx]
  · rw [cos_neg, h.center_Y_eq, sub_self, hy]

theorem exit_position (hd : D ∈ T.vertices) (hy : F.Y D = 0) (hx : F.X P < F.X D) :
    F.CirclePosition T D (F.sectionAngle T) :=
  ⟨h.X_exit hd hy hx, by rw [h.center_Y_eq, sub_self, hy]⟩

end InOpenChord

private theorem abs_lt_of_cos_lt {δ t : ℝ} (ht : 0 ≤ t) (hd : |δ| < 2 * π - t)
    (hc : cos t < cos δ) : |δ| < t := by
  rw [← cos_abs δ] at hc
  rcases le_total |δ| π with h | h
  · exact lt_of_not_ge fun he => hc.not_ge (cos_le_cos_of_nonneg_of_le_pi ht h he)
  · rw [← cos_two_pi_sub |δ|] at hc
    exact (hc.not_ge (cos_le_cos_of_nonneg_of_le_pi ht (by linarith only [h])
      (by linarith only [hd]))).elim

theorem CrossedSide.Incident.between_of_normal_pos {s : F.CrossedSide} (h : s.Incident T)
    (hb : -(F.sectionAngle T) < s.φ - s.t T) (hu : s.φ + s.t T < 2 * π - F.sectionAngle T)
    (hd : F.CirclePosition T D θ)
    (hθ : θ ∈ Set.Ioo (-(F.sectionAngle T)) (2 * π - F.sectionAngle T))
    (hn : 0 < s.normal D) : θ ∈ Set.Ioo (s.φ - s.t T) (s.φ + s.t T) := by
  rw [h.normal_of_position hd, mul_pos_iff_of_pos_left T.circumdisk.radius_pos, sub_pos] at hn
  have hδ : |θ - s.φ| < 2 * π - s.t T :=
    abs_lt.mpr ⟨by linarith only [hθ.1, hu], by linarith only [hθ.2, hb]⟩
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (abs_lt_of_cos_lt h.angle.1.1.le hδ hn)
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

end DelaunayDirect.WordTransfer.QueryFrame
