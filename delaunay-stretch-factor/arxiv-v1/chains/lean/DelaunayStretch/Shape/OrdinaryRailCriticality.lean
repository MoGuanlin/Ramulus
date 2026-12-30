module

public import DelaunayStretch.Shape.SpareMark
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Set Side
open scoped Real Topology

variable {m n : ℕ}

theorem sqrt_two_lt_B_m (hm : 1 ≤ m) : √2 < B_m m :=
  (sqrt_two_lt_R_n hm).trans_le (R_n_le_B_m hm)

namespace DiskChain

variable {C : DiskChain n} {marks : Finset (Fin (n + 1))} {i : Fin (n + 1)}

namespace Motion.RotatesSuffix

variable {M : C.Motion ℝ} {Q : Pt} (hr : M.RotatesSuffix i Q)
  (hb : C.Admissible m marks) (hi : i ∉ marks)
include hr hb hi

theorem preservesMarks (t : ℝ) : M.PreservesMarks t marks :=
  (hr.rigidExcept t).preservesMarks hb hi

end Motion.RotatesSuffix

theorem IsWedge.rotationSpan_curvature_lt (hw : C.IsWedge i) {ρ : ℝ} (hρ : √2 ≤ ρ)
    {T : Pt} (ht : T ∈ (C.disk i).circle) (ho : ρ * y (C.disk i).center ≤ (C.disk i).radius)
    (h₁ : deriv (Wedge.f (C.g i.castSucc) (C.g i.succ)) (C.meanRailAngle i) = ρ * y T) :
    ρ * deriv (deriv (C.rotationSpan T)) 0 <
      deriv (deriv (Wedge.f (C.g i.castSucc) (C.g i.succ))) (C.meanRailAngle i) := by
  apply lt_of_not_ge
  intro h₂
  have hρ₁ := Real.one_lt_sqrt_two.trans_le hρ
  have hρ₀ := zero_lt_one.trans hρ₁
  have hr := (C.disk i).radius_pos
  have hy := (mul_pos_iff_of_pos_left hρ₀).mp (hw.derivatives_pos.1.trans_eq h₁)
  have hp := (mul_pos_iff_of_pos_left hρ₀).mp (hw.derivatives_pos.2.trans_le h₂)
  obtain ⟨hH, hL⟩ := C.rotationSpan_height_bounds i ht hy hp
  have hB : y (C.disk i).center / (C.disk i).radius ≤ 1 / ρ := by
    rw [div_le_div_iff₀ hr hρ₀, one_mul, mul_comm]
    exact ho
  have hJ : Wedge.J (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i) =
      ρ * (y T / (C.disk i).radius) / 2 := by
    rw [Wedge.J, hw.radius_eq, h₁, ← div_div, div_right_comm, mul_div_assoc]
  obtain ⟨hj, hspan⟩ := Wedge.normalized_overshoot_le hρ₁ hr hH hB hJ hL
  have hκ := Wedge.normalized_curvature_gt hw.chords_pos.1 hw.chords_pos.2 hw.angle_mem hj hρ
  rw [← hw.normalized_derivatives.2.2] at hκ
  exact hκ.not_ge ((div_le_div_of_nonneg_right h₂ (mul_pos zero_lt_two hr).le).trans hspan)

namespace IsBudgetMaximizer

variable (h : C.IsBudgetMaximizer m marks) (hi : i ∉ marks)
include h hi

theorem isMaxFilter_centerRotation {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (ha : ∀ᶠ t in l, (C.centerRotation i).Admissible t) {s : Side}
    (hn : ¬ Critical C.weight (.rail i s.opposite)) :
    IsMaxFilter (fun t => s.rotationSign * (C.disk i).radius * t -
      B_m m * C.rotationSpan (C.disk i).center t) l 0 := by
  have hr := C.centerRotation_rotatesSuffix i
  have hp := Eventually.of_forall (f := l) (hr.preservesMarks h.admissible hi)
  have he := C.eventuallyEq_centerRotation_P_sub i hl ha hn
  simpa only [hr.span] using
    ((C.centerRotation i).isMaxFilter_budget_increment h ha hp he (mul_zero _)).1

theorem critical_rail_of_ordinary_stump (hs : C.IsStump i) (s : Side) :
    Critical C.weight (.rail i s) := by
  by_contra hn
  have hm := h.isMaxFilter_centerRotation hi le_rfl (C.eventually_admissible_centerRotation i hs)
    (s := s.opposite) (by rwa [opposite_opposite])
  exact C.not_isLocalMax_linear_centerRotation i (B_m_pos h.one_le_budget) _ hm

theorem center_bound_of_unused_upper (hz : C.rail i upper = 0)
    (hn : ¬ Critical C.weight (.rail i upper)) :
    B_m m * y (C.disk i).center ≤ (C.disk i).radius := by
  have hm := h.isMaxFilter_centerRotation hi nhdsWithin_le_nhds
    (C.eventually_admissible_centerRotation_left i hz) (s := lower) hn
  simp only [rotationSign_lower, one_mul] at hm
  have hd := (hasDerivAt_const_mul (C.disk i).radius).fun_sub
    ((C.hasDerivAt_rotationSpan (C.disk i).center).const_mul (B_m m))
  exact sub_nonneg.mp (deriv_nonneg_of_isLocalMaxOn_Iic hm hd)

theorem isLocalMax_wedgeTipMotion (hz : C.rail i upper = 0) :
    IsLocalMax (fun t => (C.wedgeTipMotion i hz).P t -
      B_m m * C.rotationSpan (C.pos (tag i.castSucc upper)) t) 0 := by
  have hr := C.wedgeTipMotion_rotatesSuffix i hz
  simpa only [hr.span] using ((C.wedgeTipMotion i hz).isLocalMax_budget h
    (C.eventually_admissible_wedgeTipMotion i hz)
    (Eventually.of_forall (hr.preservesMarks h.admissible hi))).1

theorem critical_lower_of_ordinary_upper_tie (hz : C.rail i upper = 0) :
    Critical C.weight (.rail i lower) := by
  by_contra hn
  have he := C.eventuallyEq_wedgeTipMotion_P_of_not_critical_lower i hz hn
  have hc : ContDiffAt ℝ 2 (C.wedgeTipMotion i hz).P 0 :=
    contDiffAt_const.congr_of_eventuallyEq he
  have h₁ := (C.derivatives_of_isLocalMax_rotationSpan (h.isLocalMax_wedgeTipMotion hi hz) hc).1
  rw [he.deriv_eq, deriv_const] at h₁
  exact (mul_pos (B_m_pos h.one_le_budget) (C.zero_rail_tip i upper hz).2).ne h₁

theorem critical_upper_of_ordinary_upper_tie (hz : C.rail i upper = 0) :
    Critical C.weight (.rail i upper) := by
  by_contra hn
  have hw : C.IsWedge i := ⟨upper, hz⟩
  obtain ⟨hc, hd, hdd⟩ := C.wedgeTipMotion_P_derivatives i hz hn
  obtain ⟨h₁, h₂⟩ := C.derivatives_of_isLocalMax_rotationSpan
    (h.isLocalMax_wedgeTipMotion hi hz) (hc.of_le (by simp))
  rw [hd] at h₁
  rw [hdd] at h₂
  exact (hw.rotationSpan_curvature_lt (sqrt_two_lt_B_m h.one_le_budget).le
    (C.entrance_on i upper) (h.center_bound_of_unused_upper hi hz hn) h₁).not_ge h₂

theorem critical_rail_of_ordinary_upper_tie (hz : C.rail i upper = 0) (s : Side) :
    Critical C.weight (.rail i s) := by
  cases s with
  | upper => exact h.critical_upper_of_ordinary_upper_tie hi hz
  | lower => exact h.critical_lower_of_ordinary_upper_tie hi hz

theorem critical_rail_of_ordinary (s : Side) : Critical C.weight (.rail i s) := by
  rcases C.isStump_or_isWedge i with hs | ⟨(_ | _), hz⟩
  · exact h.critical_rail_of_ordinary_stump hi hs s
  · exact h.critical_rail_of_ordinary_upper_tie hi hz s
  · apply (C.critical_symmetry_rail_iff .reflect i s).mp
    exact (h.symmetry .reflect).critical_rail_of_ordinary_upper_tie
      ((Symmetry.reflect.index_mem_mapMarks marks i).not.mpr hi)
      ((C.symmetry_rail_index .reflect i lower).trans hz) s.opposite

end IsBudgetMaximizer
end DiskChain
end DelaunayStretch
