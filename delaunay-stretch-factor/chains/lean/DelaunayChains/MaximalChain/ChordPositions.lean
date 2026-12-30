module

public import DelaunayChains.MaximalChain.ChordAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Side Set
open scoped InnerProductSpace Real

theorem arcHalfAngle_upper (O : Disk) : O.arcHalfAngle upper = π / 2 + diskGamma O := by
  rw [Disk.arcHalfAngle, height, neg_div, Real.arccos_eq_pi_div_two_sub_arcsin,
    Real.arcsin_neg, sub_neg_eq_add, diskGamma]

theorem arcHalfAngle_lower (O : Disk) : O.arcHalfAngle lower = π / 2 - diskGamma O := by
  rw [Disk.arcHalfAngle, height, neg_neg, Real.arccos_eq_pi_div_two_sub_arcsin, diskGamma]

theorem axis_ends_gamma (O : Disk) (hw : |y O.center| < O.radius) :
    axisLeft O = !₂[x O.center - O.radius * Real.cos (diskGamma O), 0] ∧
    axisRight O = !₂[x O.center + O.radius * Real.cos (diskGamma O), 0] := by
  rw [axisLeft, axisRight, arcHalfAngle_upper, add_comm (π / 2)]
  constructor <;> refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [Disk.arcPoint, -neg_add_rev, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
      (diskGamma_spec O hw).2, sub_eq_add_neg]

theorem arcPos_axis_ends (O : Disk) (hw : |y O.center| < O.radius) (s : Side) :
    O.arcPos s (axisLeft O) = -O.arcHalfAngle s ∧
    O.arcPos s (axisRight O) = O.arcHalfAngle s := by
  obtain ⟨hl, hr⟩ := axis_ends_gamma O hw
  have hp := mul_pos O.radius_pos (Real.cos_pos_of_mem_Ioo (diskGamma_spec O hw).1)
  apply O.arcPos_axis_chord s (axisLeft_on O) (axisRight_on O)
  · rw [hl]; rfl
  · rw [hr]; rfl
  · rw [hl, hr]
    exact (sub_lt_self _ hp).trans (lt_add_of_pos_right _ hp)

def arcFromLeft (O : Disk) (s : Side) (p : Pt) : ℝ :=
  O.radius * (O.arcPos s p - O.arcPos s (axisLeft O))

theorem arcFromLeft_left (O : Disk) (s : Side) : arcFromLeft O s (axisLeft O) = 0 := by
  simp [arcFromLeft]

theorem arcFromLeft_right (O : Disk) (hw : |y O.center| < O.radius) :
    arcFromLeft O upper (axisRight O) = O.radius * (π + 2 * diskGamma O) ∧
    arcFromLeft O lower (axisRight O) = O.radius * (π - 2 * diskGamma O) := by
  constructor <;>
    simp only [arcFromLeft, (arcPos_axis_ends O hw _).1, (arcPos_axis_ends O hw _).2,
      arcHalfAngle_upper, arcHalfAngle_lower] <;> ring

theorem arcPos_mem_open (O : Disk) (s : Side) (hw : |y O.center| < O.radius)
    {p : Pt} (hp : p ∈ O.circle) (hy : 0 < s.height p) :
    O.arcPos s p ∈ Ioo (-O.arcHalfAngle s) (O.arcHalfAngle s) := by
  obtain ⟨ha, hc⟩ := O.arcHalfAngle_spec s hw
  apply abs_lt.mp
  rw [← Real.strictAntiOn_cos.lt_iff_gt (Ioo_subset_Icc_self ha)
    ⟨abs_nonneg _, show |O.arcPos s p| ≤ π from Complex.abs_arg_le_pi _⟩, Real.cos_abs,
    ← mul_lt_mul_iff_right₀ O.radius_pos, hc, neg_lt_iff_pos_add',
    ← O.height_arcPoint, O.arcPoint_arcPos s hp]
  exact hy

namespace IsChord

variable {O : Disk} {a b : Pt} (h : IsChord O a b)
include h

theorem endpoints :
    a = O.center + O.radius • unitDir (π - chordTheta O a b + chordPhi a b) ∧
    b = O.center + O.radius • unitDir (π + chordTheta O a b + chordPhi a b) := by
  have half : (⅟2 : ℝ) • (a - b) =
      (O.radius * Real.sin (chordTheta O a b)) • quarterTurn (chordNormal a b) := by
    rw [h.sub_eq, smul_smul, h.mul_sin_theta, invOf_eq_inv, inv_mul_eq_div]
  have ha := sub_eq_iff_eq_add'.mp (left_sub_midpoint (R := ℝ) a b)
  have hb := sub_eq_iff_eq_add'.mp (right_sub_midpoint (R := ℝ) a b)
  rw [← neg_sub a b, smul_neg] at hb
  rw [h.midpoint_eq, half, h.normal_eq] at ha hb
  refine ⟨ha.trans ?_, hb.trans ?_⟩ <;>
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [unitDir, quarterTurn, x, y, Real.sin_add, Real.cos_add,
      Real.sin_pi_sub, Real.cos_pi_sub] <;> ring

theorem arcPos_eq :
    O.arcPos upper a = chordTheta O a b - chordPhi a b - π / 2 ∧
    O.arcPos lower b = chordTheta O a b + chordPhi a b - π / 2 := by
  obtain ⟨ht, ht'⟩ := h.theta_spec.1
  obtain ⟨hp, hp'⟩ := h.phi_mem
  constructor
  · refine (congrArg (O.arcPos upper) (h.endpoints.1.trans ?_)).trans
      (O.arcPos_arcPoint upper ⟨by linarith only [ht, hp'], by linarith only [ht', hp]⟩)
    rw [show π - chordTheta O a b + chordPhi a b =
      π - (chordTheta O a b - chordPhi a b) by ring]
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp [unitDir, Disk.arcPoint, x, y, Real.sin_pi_sub, Real.cos_pi_sub,
        Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
  · refine (congrArg (O.arcPos lower) (h.endpoints.2.trans ?_)).trans
      (O.arcPos_arcPoint lower ⟨by linarith only [ht, hp], by linarith only [ht', hp']⟩)
    rw [add_assoc, add_comm π]
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp [unitDir, Disk.arcPoint, x, y, Real.sin_add_pi, Real.cos_add_pi,
        Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
    ring

theorem angle_bounds :
    |diskGamma O - chordPhi a b| < chordTheta O a b ∧
    chordTheta O a b < π - |diskGamma O + chordPhi a b| := by
  have ha := arcPos_mem_open O upper h.axis_width h.upper_on h.straddle.1
  have hb := arcPos_mem_open O lower h.axis_width h.lower_on (neg_pos.mpr h.straddle.2)
  rw [h.arcPos_eq.1, arcHalfAngle_upper] at ha
  rw [h.arcPos_eq.2, arcHalfAngle_lower] at hb
  rw [lt_sub_comm, abs_lt, abs_lt]
  exact ⟨⟨by linarith only [ha.1], by linarith only [hb.1]⟩,
    ⟨by linarith only [ha.2], by linarith only [hb.2]⟩⟩

theorem arcFromLeft_endpoints :
    arcFromLeft O upper a = O.radius * (chordTheta O a b + diskGamma O - chordPhi a b) ∧
    arcFromLeft O lower b = O.radius * (chordTheta O a b - diskGamma O + chordPhi a b) := by
  rw [arcFromLeft, arcFromLeft, (arcPos_axis_ends O h.axis_width upper).1,
    (arcPos_axis_ends O h.axis_width lower).1, h.arcPos_eq.1, h.arcPos_eq.2,
    arcHalfAngle_upper, arcHalfAngle_lower]
  constructor <;> ring

theorem offset_eq {c : Pt} (hc : c ∈ segment ℝ a b) :
    chordOffset O a b = ⟪O.center - c, chordNormal a b⟫_ℝ := by
  have ho : ⟪c - midpoint ℝ a b, chordNormal a b⟫_ℝ = 0 := by
    rw [segment_eq_image_lineMap] at hc
    obtain ⟨t, -, rfl⟩ := hc
    rw [AffineMap.lineMap_apply_module', add_sub_assoc, left_sub_midpoint,
      ← neg_sub a b, inner_add_left, real_inner_smul_left, inner_neg_left,
      real_inner_smul_left, h.normal_orthogonal, neg_zero, mul_zero, mul_zero, add_zero]
  rw [chordOffset, ← sub_add_sub_cancel O.center c (midpoint ℝ a b), inner_add_left, ho, add_zero]

theorem crossing_x {c : Pt} (hc : c ∈ segment ℝ a b) (hy : y c = 0) :
    x c - x O.center = O.radius * ((Real.sin (diskGamma O) * Real.sin (chordPhi a b) -
      Real.cos (chordTheta O a b)) / Real.cos (chordPhi a b)) := by
  have he := h.offset_eq hc
  rw [← h.theta_spec.2, h.normal_eq, PiLp.inner_apply, Fin.sum_univ_two,
    Real.inner_apply, Real.inner_apply] at he
  change _ = (x O.center - x c) * Real.cos (chordPhi a b) +
    (y O.center - y c) * Real.sin (chordPhi a b) at he
  rw [hy, ← (diskGamma_spec O h.axis_width).2] at he
  rw [← mul_div_assoc, eq_div_iff (Real.cos_pos_of_mem_Ioo h.phi_mem).ne']
  linarith only [he]

end IsChord
end DelaunayChains.MaximalChain
