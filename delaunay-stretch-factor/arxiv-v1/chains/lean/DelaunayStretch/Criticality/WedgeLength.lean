module

public import DelaunayStretch.Criticality.RailFormulas
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open EuclideanGeometry Ladder Side Set
open scoped InnerProductSpace Real

namespace Wedge

def chordSq (a b w : ℝ) : ℝ := a ^ 2 + b ^ 2 - 2 * a * b * Real.cos w

def radius (a b w : ℝ) : ℝ := √(chordSq a b w) / (2 * Real.sin w)

def f (a b w : ℝ) : ℝ := w / Real.sin w * √(chordSq a b w)

variable {a b w : ℝ}

theorem chordSq_angle (A T B : Pt) :
    chordSq (dist A T) (dist B T) (∠ A T B) = dist A B ^ 2 := by
  rw [chordSq, sq, sq, sq, law_cos A T B]

theorem chordSq_eq (a b w : ℝ) :
    chordSq a b w = (a - b) ^ 2 + 4 * a * b * Real.sin (w / 2) ^ 2 := by
  rw [chordSq, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
  ring

theorem chordSq_pos (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    0 < chordSq a b w := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (half_pos hw.1) ((half_lt_self hw.1).trans hw.2)
  rw [chordSq_eq]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (mul_pos (mul_pos (by norm_num) ha) hb) (sq_pos_of_pos hs))

theorem radius_pos (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    0 < radius a b w :=
  div_pos (Real.sqrt_pos.mpr (chordSq_pos ha hb hw))
    (mul_pos zero_lt_two (Real.sin_pos_of_mem_Ioo hw))

theorem f_eq_two_mul_radius (a b w : ℝ) : f a b w = 2 * radius a b w * w := by
  simp only [f, radius, div_eq_mul_inv, mul_inv_rev]
  ring

theorem f_pos (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) : 0 < f a b w := by
  rw [f_eq_two_mul_radius]
  exact mul_pos (mul_pos zero_lt_two (radius_pos ha hb hw)) hw.1

end Wedge

namespace Side

def opposite : Side → Side
  | upper => lower
  | lower => upper

@[simp] theorem opposite_upper : upper.opposite = lower := rfl
@[simp] theorem opposite_lower : lower.opposite = upper := rfl

@[simp] theorem opposite_opposite (s : Side) : s.opposite.opposite = s := by cases s <;> rfl

def chordDir (s : Side) (φ : ℝ) : Pt :=
  match s with
  | upper => !₂[Real.sin φ, -Real.cos φ]
  | lower => !₂[-Real.sin φ, Real.cos φ]

theorem inner_chordDir (s : Side) (φ ψ : ℝ) :
    ⟪s.chordDir φ, s.chordDir ψ⟫_ℝ = Real.cos (ψ - φ) := by
  cases s <;> simp [chordDir, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub, add_comm]

@[simp] theorem norm_chordDir (s : Side) (φ : ℝ) : ‖s.chordDir φ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_chordDir, sub_self, Real.cos_zero, Real.sqrt_one]

theorem angle_chordDir (s : Side) {φ ψ : ℝ} (h : |ψ - φ| ≤ π) :
    InnerProductGeometry.angle (s.chordDir φ) (s.chordDir ψ) = |ψ - φ| := by
  rw [InnerProductGeometry.angle, norm_chordDir, norm_chordDir, one_mul, div_one,
    inner_chordDir, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) h]

end Side

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1))

theorem dist_opposite (k : Fin (n + 2)) (s : Side) :
    dist (C.pos (tag k s.opposite)) (C.pos (tag k s)) = C.g k := by
  cases s with
  | upper => exact dist_comm _ _
  | lower => rfl

theorem gate_chord (j : Fin n) (s : Side) :
    C.pos (.gate j s.opposite) - C.pos (.gate j s) =
      C.g j.castSucc.succ • s.chordDir (C.normalAngle j) := by
  cases s with
  | upper =>
    rw [opposite_upper, ← neg_sub, C.chord_eq_smul_quarterTurn_normal, C.normal_eq_angle,
      ← smul_neg]
    congr 1
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨neg_neg _, rfl⟩)
  | lower =>
    rw [opposite_lower, C.chord_eq_smul_quarterTurn_normal, C.normal_eq_angle]
    rfl

theorem entrance_chord (s : Side) :
    C.pos (tag i.castSucc s.opposite) - C.pos (tag i.castSucc s) =
      C.g i.castSucc • s.chordDir (C.phiIn i) := by
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    rw [Fin.castSucc_succ, tag_gate, tag_gate, phiIn_succ]
    exact C.gate_chord j s

theorem exit_chord (s : Side) :
    C.pos (tag i.succ s.opposite) - C.pos (tag i.succ s) =
      C.g i.succ • s.chordDir (C.phiOut i) := by
  cases i using Fin.lastCases with
  | last => simp
  | cast j =>
    rw [tag_gate, tag_gate, phiOut_castSucc]
    exact C.gate_chord j s

theorem g_entrance_eq_sin_sub :
    C.g i.castSucc = 2 * (C.disk i).radius * Real.sin (C.thetaOut i - C.meanRailAngle i) := by
  rw [meanRailAngle, sub_sub_cancel, C.g_entrance_eq]

theorem IsWedge.chords_pos {C : DiskChain n} {i : Fin (n + 1)} (hw : C.IsWedge i) :
    0 < C.g i.castSucc ∧ 0 < C.g i.succ := by
  obtain ⟨ha, hab, hb⟩ := hw.chordAngles
  have hr := mul_pos zero_lt_two (C.disk i).radius_pos
  rw [C.g_entrance_eq, C.g_exit_eq]
  exact ⟨mul_pos hr (Real.sin_pos_of_pos_of_lt_pi ha (hab.trans hb)),
    mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (ha.trans hab) hb)⟩

section Tip

variable {s : Side} (hz : C.rail i s = 0)
include hz

theorem wedge_tip_dists :
    dist (C.pos (tag i.castSucc s.opposite)) (C.pos (tag i.castSucc s)) = C.g i.castSucc ∧
    dist (C.pos (tag i.succ s.opposite)) (C.pos (tag i.castSucc s)) = C.g i.succ := by
  refine ⟨C.dist_opposite _ _, ?_⟩
  rw [(C.zero_rail_tip i s hz).1, C.dist_opposite]

theorem wedge_tip_angle :
    ∠ (C.pos (tag i.castSucc s.opposite)) (C.pos (tag i.castSucc s))
      (C.pos (tag i.succ s.opposite)) = C.meanRailAngle i := by
  have hw : C.IsWedge i := ⟨s, hz⟩
  have hb := C.exit_chord i s
  rw [← (C.zero_rail_tip i s hz).1] at hb
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, C.entrance_chord i s, hb,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hw.chords_pos.1,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hw.chords_pos.2,
    s.angle_chordDir (C.abs_phi_sub_lt_pi i).le, (C.isWedge_iff_abs_phi_sub_eq i).mp hw]

theorem wedge_not_collinear :
    ¬ Collinear ℝ ({C.pos (tag i.castSucc s.opposite), C.pos (tag i.castSucc s),
      C.pos (tag i.succ s.opposite)} : Set Pt) := by
  have hw : C.IsWedge i := ⟨s, hz⟩
  obtain ⟨ha, hb⟩ := C.wedge_tip_dists i hz
  rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi, C.wedge_tip_angle i hz,
    or_iff_right (dist_pos.mp (hw.chords_pos.1.trans_eq ha.symm)),
    or_iff_right (dist_pos.mp (hw.chords_pos.2.trans_eq hb.symm)),
    or_iff_right hw.angle_mem.1.ne']
  exact hw.angle_mem.2.ne

theorem rail_opposite_eq : C.rail i s.opposite = 2 * (C.disk i).radius * C.meanRailAngle i := by
  have h := C.mean_rail_eq i
  cases s <;> simp only [opposite_upper, opposite_lower] <;> rw [hz] at h <;> linarith only [h]

theorem rail_opposite_pos : 0 < C.rail i s.opposite := by
  rw [C.rail_opposite_eq i hz]
  exact mul_pos (mul_pos zero_lt_two (C.disk i).radius_pos) (C.meanRailAngle_pos i)

theorem wedge_arc_advance :
    (C.disk i).arcPos s.opposite (C.pos (tag i.succ s.opposite)) -
      (C.disk i).arcPos s.opposite (C.pos (tag i.castSucc s.opposite)) =
        2 * C.meanRailAngle i := by
  apply mul_left_cancel₀ (C.disk i).radius_pos.ne'
  rw [← rail, C.rail_opposite_eq i hz]
  ring

theorem dist_wedge_chord :
    dist (C.pos (tag i.castSucc s.opposite)) (C.pos (tag i.succ s.opposite)) =
      2 * (C.disk i).radius * Real.sin (C.meanRailAngle i) := by
  have hw : C.IsWedge i := ⟨s, hz⟩
  have h := C.wedge_arc_advance i hz
  rw [← (C.disk i).arcPoint_arcPos _ (C.entrance_on i s.opposite),
    ← (C.disk i).arcPoint_arcPos _ (C.exit_on i s.opposite),
    Disk.dist_arcPoint_eq _ _ (by
      rw [h]
      exact ⟨mul_nonneg zero_le_two hw.angle_mem.1.le,
        mul_le_mul_of_nonneg_left hw.angle_mem.2.le zero_le_two⟩),
    h, mul_div_cancel_left₀ _ two_ne_zero]

end Tip

theorem IsWedge.sqrt_chordSq {C : DiskChain n} {i : Fin (n + 1)} (hw : C.IsWedge i) :
    √(Wedge.chordSq (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i)) =
      2 * (C.disk i).radius * Real.sin (C.meanRailAngle i) := by
  obtain ⟨s, hz⟩ := hw
  obtain ⟨ha, hb⟩ := C.wedge_tip_dists i hz
  have hc := Wedge.chordSq_angle (C.pos (tag i.castSucc s.opposite))
    (C.pos (tag i.castSucc s)) (C.pos (tag i.succ s.opposite))
  rw [ha, hb, C.wedge_tip_angle i hz] at hc
  rw [hc, Real.sqrt_sq dist_nonneg, C.dist_wedge_chord i hz]

theorem IsWedge.radius_eq {C : DiskChain n} {i : Fin (n + 1)} (hw : C.IsWedge i) :
    Wedge.radius (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i) = (C.disk i).radius := by
  have hs := Real.sin_pos_of_mem_Ioo hw.angle_mem
  rw [Wedge.radius, hw.sqrt_chordSq, div_eq_iff (mul_pos zero_lt_two hs).ne']
  ring

theorem rail_opposite_eq_f {s : Side} (hz : C.rail i s = 0) :
    C.rail i s.opposite = Wedge.f (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i) := by
  have hw : C.IsWedge i := ⟨s, hz⟩
  rw [C.rail_opposite_eq i hz, Wedge.f_eq_two_mul_radius, hw.radius_eq]

end DiskChain
end DelaunayStretch
