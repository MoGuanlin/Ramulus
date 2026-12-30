module

public import DelaunayStretch.Shape.OutwardMotions
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder Real Side SignedCircleCosts

variable {n m : ℕ} {C : DiskChain n} {i : Fin (n + 1)}
  {marks : Finset (Fin (n + 1))}

theorem entrance_x_le_axialRight_of_acute (C : DiskChain n) (ha : C.thetaIn i < π / 2)
    (s : Side) : x (C.pos (tag i.castSucc s)) ≤ (C.disk i).axialRight := by
  have hm := (C.diskGates i).entrance.acute_iff.mp ha
  rw [levelMidpoint, midpoint_eq_smul_add, invOf_eq_inv,
    ((C.disk i).center_coordinates (C.abs_y_center_lt_radius i).le).1] at hm
  change (2 : ℝ)⁻¹ * (x (C.pos (tag i.castSucc upper)) + x (C.pos (tag i.castSucc lower))) <
    ((C.disk i).axialLeft + (C.disk i).axialRight) / 2 at hm
  have hs := ((C.disk i).shortSide_bounds
    (C.entrance_gate_subset_closedDisk i (C.tag_mem_G _ _)) (C.tag_height_nonneg _ _)).1
  cases he : (C.disk i).shortSide <;> rw [he] at hs <;> cases s <;>
    linarith only [hs.1, hs.2, hm]

theorem wedgeVector_add_sin_nonneg (C : DiskChain n) (hi : i ≠ 0)
    (ha : C.thetaIn i < π / 2) : 0 ≤ x (C.wedgeVector i) + sin (C.phiIn i) := by
  have ht := (C.entrance_x_le_axialRight_of_acute ha upper).trans (C.axial_bounds i).2
  rw [C.upper_entrance_tip hi] at ht
  change x (levelMidpoint C i.castSucc) + C.h i.castSucc * -sin (C.phiIn i) ≤ _ at ht
  rw [← neg_le_iff_add_nonneg]
  change _ ≤ (C.h i.castSucc)⁻¹ * (x (C.pos .sink) - x (levelMidpoint C i.castSucc))
  rw [le_inv_mul_iff₀ (C.h_entrance_pos hi), le_sub_iff_add_le']
  exact ht

theorem wedge_curvature_coefficient_pos (C : DiskChain n) (hi : i ≠ 0)
    (ha : C.thetaIn i < π / 2) :
    0 < x (C.wedgeVector i) + sin (C.phiIn i) +
      5 / 4 * (cos (C.phiIn i) - y (C.wedgeVector i)) :=
  add_pos_of_nonneg_of_pos (C.wedgeVector_add_sin_nonneg hi ha)
    (mul_pos (by norm_num) (sub_pos.mpr (C.y_wedgeVector_lt_cos hi)))

theorem HasPureLabels.exists_outwardWedge_of_acute (hc : C.HasPureLabels)
    (hz : C.rail i upper = 0) (ha : C.thetaIn i < π / 2) (hy : 2 / 3 ≤ C.wedgeRatio i) :
    ∃ W : C.WedgeOpening i, ∀ k : ℝ, W.outwardWedge.PositiveAtStationary k := by
  have hw : C.IsWedge i := ⟨upper, hz⟩
  have hi := hw.internal.1
  have hν : |-levelSign C i.succ| ≤ 1 := by
    rw [abs_neg]
    exact hc.abs_levelSign_le_one _
  obtain ⟨w, hb, hs, hn, hp⟩ := exists_wedge_motion_of_nonneg (hc.abs_levelSign_le_one _) hν hy
    (hc.wedge_acute hw) (hc.upper_wedge_chord hz) (C.y_wedgeVector_lt_cos hi)
    (C.wedge_curvature_coefficient_pos hi ha).le
  let W : C.WedgeOpening i := ⟨hc, hz, w, hb, hs, hn⟩
  refine ⟨W, fun k => W.positiveAtStationary_outwardWedge ?_⟩
  exact hp (k := k) (K := -levelSign C i.succ + C.outwardMean i.succ / C.h i.succ)
    (H := WedgeOpening.normalizedMean C i) (Z := W.normalizedTerminal) .rfl .rfl

theorem IsWedge.exists_realized_outwardVariation_of_acute (hw : C.IsWedge i)
    (hb : C.Admissible m marks) (hc : C.HasPureLabels) (ha : C.thetaIn i < π / 2)
    (hy : 2 * C.h i.castSucc / 3 ≤ C.h i.succ) :
    ∃ (V : C.OutwardVariation i.castSucc) (M : C.Motion ℝ),
      V.RealizedBy M marks ∧ V.Smooth ∧ ∀ k : ℝ, V.PositiveAtStationary k := by
  have hr := hw.two_thirds_le_wedgeRatio_iff.mpr hy
  obtain ⟨s, hz⟩ := hw
  cases s with
  | upper =>
    obtain ⟨W, hp⟩ := hc.exists_outwardWedge_of_acute hz ha hr
    exact ⟨_, _, W.outwardWedge_realizedBy hb, W.smooth_outwardWedge, hp⟩
  | lower =>
    have hz' : (C.symmetry .reflect).rail i upper = 0 :=
      (C.symmetry_rail_index .reflect i lower).trans hz
    have ha' : (C.symmetry .reflect).thetaIn i < π / 2 := by
      rwa [(((C.symmetry .reflect).diskGates i).entrance.unique
        (C.diskGates i).reflect.entrance).1]
    have hr' : 2 / 3 ≤ (C.symmetry .reflect).wedgeRatio i := by
      rwa [wedgeRatio, C.symmetry_h, C.symmetry_h, Symmetry.reflect_index, Symmetry.reflect_index]
    obtain ⟨W, hp⟩ := (hc.symmetry .reflect).exists_outwardWedge_of_acute hz' ha' hr'
    exact ⟨_, _, W.unreflect_realizedBy hb,
      W.outwardWedge.smooth_unreflect W.smooth_outwardWedge,
      fun k => (W.outwardWedge.positiveAtStationary_unreflect_iff k).mpr (hp k)⟩

end DelaunayStretch.DiskChain
