module

public import DelaunayStretch.Shape.BudgetGateRotations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Real Set Side
open scoped Topology

variable {m n : ℕ} {C : DiskChain n} {marks : Finset (Fin (n + 1))} {j : Fin n}

theorem slideMotion_rigidOffGate (C : DiskChain n) (j : Fin n)
    (hz : C.rail j.castSucc upper = 0) (s : ℝ) :
    (C.slideMotion j hz).RigidOffGate s j :=
  fun i hi hj => ⟨_, C.slideMotion_rigid j hz s i hi hj⟩

namespace UnusedOrdinaryGate

variable (h : C.UnusedOrdinaryGate m marks j)
include h

section Slide

variable (hz : C.rail j.castSucc upper = 0)
include hz

theorem isMaxFilter_slideThrough {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (ha : ∀ᶠ s in l, (C.slideMotion j hz).Admissible s) :
    IsMaxFilter (C.slideThrough j) l 0 := by
  have hm := h.maximizer.isMaxFilter_throughLength h.unused hl ha
    (Eventually.of_forall (C.slideMotion_rigidOffGate j hz)) h.left_ordinary h.right_ordinary
    upper (Eventually.of_forall (C.slideMotion_span j hz))
    (Eventually.of_forall (C.slideMotion_throughLength_upper j hz))
  have he := C.eventuallyEq_slideMotion_throughLength_lower j hz
  exact hm.congr (he.filter_mono hl) he.eq_of_nhds

theorem isLocalMaxOn_slideThrough_left : IsLocalMaxOn (C.slideThrough j) (Iic 0) 0 :=
  h.isMaxFilter_slideThrough hz nhdsWithin_le_nhds (C.eventually_admissible_slideMotion_left j hz)

theorem deriv_slideThrough_nonneg : 0 ≤ deriv (C.slideThrough j) 0 :=
  deriv_nonneg_of_isLocalMaxOn_Iic (h.isLocalMaxOn_slideThrough_left hz)
    (C.hasDerivAt_slideThrough j hz).differentiableAt.hasDerivAt

theorem deriv_slideThrough_pos : 0 < deriv (C.slideThrough j) 0 := by
  refine lt_of_le_of_ne' (h.deriv_slideThrough_nonneg hz) fun hd => ?_
  have hw := h.maximizer.wedge_acute (i := j.castSucc) ⟨upper, hz⟩
  exact (C.deriv2_slideThrough_pos_of_stationary j hz hw hd).not_ge
    (deriv2_nonpos_of_isLocalMaxOn_Iic (h.isLocalMaxOn_slideThrough_left hz)
      (C.hasDerivAt_slideThrough j hz).continuousAt hd)

theorem tan_half_lt_t :
    tan (C.gateDelta j / 2) < Wedge.t (C.meanRailAngle j.castSucc) (C.thetaOut j.castSucc) := by
  rw [thetaOut_castSucc]
  have hd := h.deriv_slideThrough_pos hz
  rw [(C.hasDerivAt_slideThrough j hz).deriv] at hd
  exact sub_pos.mp (pos_of_mul_pos_right hd
    (mul_pos (mul_pos zero_lt_two (C.disk j.succ).radius_pos) (C.sin_chordAngle_sub_pos j)).le)

theorem right_lower_zero : C.rail j.succ lower = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne' (C.rail_nonneg j.succ lower) hn
  have hm : IsLocalMax (C.slideThrough j) 0 :=
    h.isMaxFilter_slideThrough hz le_rfl (C.eventually_admissible_slideMotion_of_pos j hz hp)
  exact (h.deriv_slideThrough_pos hz).ne' hm.deriv_eq_zero

end Slide

theorem opposite_tie {s : Side} (hz : C.rail j.castSucc s = 0) :
    C.rail j.succ s.opposite = 0 := by
  cases s with
  | upper => exact h.right_lower_zero hz
  | lower =>
    exact (C.symmetry_rail_index .reflect j.succ upper).symm.trans
      ((h.symmetry .reflect).right_lower_zero ((C.symmetry_rail_index .reflect _ lower).trans hz))

theorem right_wedge : C.IsWedge j.succ := by
  rcases h.isWedge_or_isWedge with ⟨s, hz⟩ | hw
  · exact ⟨s.opposite, h.opposite_tie hz⟩
  · exact hw

theorem left_wedge : C.IsWedge j.castSucc := by
  apply (C.isWedge_symmetry_iff .reverse j.castSucc).mp
  rw [Symmetry.reverse_index, Fin.rev_castSucc]
  exact (h.symmetry .reverse).right_wedge

theorem existsUnique_opposite_ties :
    ∃! s : Side, C.rail j.castSucc s = 0 ∧ C.rail j.succ s.opposite = 0 := by
  obtain ⟨s, hz⟩ := h.left_wedge
  refine ⟨s, ⟨hz, h.opposite_tie hz⟩, ?_⟩
  rintro d ⟨hd, _⟩
  exact (d.eq_or_eq_opposite s).resolve_right fun he =>
    (C.rail_opposite_pos j.castSucc hz).ne' (he ▸ hd)

theorem oppositeTies_or_reflect :
    C.OppositeTies j ∨ (C.symmetry .reflect).OppositeTies j := by
  obtain ⟨(_ | _), ⟨hl, hr⟩, _⟩ := h.existsUnique_opposite_ties
  · exact Or.inl ⟨hl, hr⟩
  · exact Or.inr ⟨(C.symmetry_rail_index .reflect _ lower).trans hl,
      (C.symmetry_rail_index .reflect _ upper).trans hr⟩

theorem slide_bounds (ho : C.OppositeTies j) :
    let R := C.symmetry .reverse
    tan (C.gateDelta j / 2) < Wedge.t (C.meanRailAngle j.castSucc) (C.thetaOut j.castSucc) ∧
    tan (C.gateDelta j / 2) < Wedge.t (R.meanRailAngle j.rev.castSucc) (R.thetaOut j.rev.castSucc) := by
  refine ⟨h.tan_half_lt_t ho.left, ?_⟩
  rw [← C.reverse_gateDelta j]
  exact (h.symmetry .reverse).tan_half_lt_t ho.reverse.left

end UnusedOrdinaryGate
end DelaunayStretch.DiskChain
