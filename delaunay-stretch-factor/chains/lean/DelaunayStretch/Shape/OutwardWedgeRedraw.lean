module

public import DelaunayStretch.Shape.OutwardWedgeData
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch
open EuclideanGeometry Filter Ladder Real Set Side SignedCircleCosts
open scoped ContDiff Topology

theorem DirectSimilarity.point_chord (S : DirectSimilarity) {P T : Pt} {b φ : ℝ} {s : Side}
    (h : P - T = b • s.chordDir φ) :
    S.point P - S.point T = (S.scale * b) • s.chordDir (φ + S.turn) := by
  have hr : rotateVector S.turn (P - T) = b • s.chordDir (φ + S.turn) := by
    simpa only [rotateAbout_sub, rotateVector] using rotateAbout_chordDir h S.turn
  rw [S.point_sub, hr, mul_smul]

namespace DiskChain

variable {n : ℕ} {C : DiskChain n} {i : Fin (n + 1)}

namespace WedgeOpening

variable (W : C.WedgeOpening i)

def similarity (t : ℝ) : DirectSimilarity where
  origin := C.pos (tag i.castSucc upper)
  image := C.pos (tag i.castSucc upper)
  scale := exp (t - C.wedgeLogRatio i)
  turn := W.angle t - C.meanRailAngle i
  scale_pos := exp_pos _

theorem similarity_scale (t : ℝ) :
    (W.similarity t).scale = exp (t - C.wedgeLogRatio i) := rfl

theorem similarity_turn (t : ℝ) :
    (W.similarity t).turn = W.angle t - C.meanRailAngle i := rfl

theorem similarity_tip (t : ℝ) :
    (W.similarity t).point (C.pos (tag i.castSucc upper)) = C.pos (tag i.castSucc upper) :=
  (W.similarity t).point_origin

theorem similarity_upper (t : ℝ) :
    (W.similarity t).point (C.pos (tag i.succ upper)) = C.pos (tag i.castSucc upper) := by
  rw [← (C.rail_eq_zero_iff i upper).mp W.upper_zero, W.similarity_tip]

@[simp] theorem similarity_point_base (P : Pt) :
    (W.similarity (C.wedgeLogRatio i)).point P = P := by
  rw [DirectSimilarity.point_apply, W.similarity_scale, W.similarity_turn, W.base,
    sub_self, sub_self, exp_zero, rotateVector_zero, one_smul]
  exact add_sub_cancel _ _

@[simp] theorem similarity_disk_base (O : Disk) :
    (W.similarity (C.wedgeLogRatio i)).disk O = O := by
  let Q := (W.similarity (C.wedgeLogRatio i)).disk O
  apply (Disk.mk.injEq Q.center Q.radius Q.radius_pos O.center O.radius O.radius_pos).mpr
  simp only [Q, DirectSimilarity.disk_center, DirectSimilarity.disk_radius,
    W.similarity_point_base, W.similarity_scale, sub_self, exp_zero, one_mul, and_self]

theorem contDiffAt_similarity_point (P : Pt) :
    ContDiffAt ℝ ∞ (fun t => (W.similarity t).point P) (C.wedgeLogRatio i) := by
  have hw : ContDiffAt ℝ ∞ W.angle (C.wedgeLogRatio i) := W.smooth.of_le (by simp)
  have hr := (contDiff_rotateVector (P - C.pos (tag i.castSucc upper))).contDiffAt.fun_comp
    _ (hw.sub (contDiffAt_const (c := C.meanRailAngle i)))
  simp only [DirectSimilarity.point_apply, similarity]
  exact contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).exp.smul hr)

theorem similarity_sink (t : ℝ) :
    (W.similarity t).point (C.pos .sink) - levelMidpoint C i.castSucc = W.outwardWedge.Z t := by
  rw [W.outwardWedge_Z, DirectSimilarity.point_apply, add_sub_right_comm]
  rfl

theorem similarity_width (t : ℝ) :
    (W.similarity t).scale * C.h i.succ = C.h i.castSucc * exp t := by
  rw [W.similarity_scale, ← W.wedge.width_mul_exp_wedgeLogRatio, mul_left_comm,
    ← exp_add, sub_add_cancel]

theorem similarity_length (t : ℝ) :
    (W.similarity t).scale * C.g i.succ = 2 * (C.h i.castSucc * exp t) := by
  rw [← C.two_mul_h, mul_left_comm, W.similarity_width]

theorem exit_chord (t : ℝ) :
    (W.similarity t).point (C.pos (tag i.succ lower)) - C.pos (tag i.castSucc upper) =
      (2 * (C.h i.castSucc * exp t)) • upper.chordDir (C.phiIn i + W.angle t) := by
  have hp : C.phiOut i + (W.similarity t).turn = C.phiIn i + W.angle t := by
    rw [W.similarity_turn]
    linarith only [(C.upper_rail_eq_zero_iff i).mp W.upper_zero]
  simpa only [opposite_upper, W.similarity_upper, W.similarity_length, hp] using
    (W.similarity t).point_chord (C.exit_chord i upper)

def redraw (t : ℝ) : Disk :=
  Wedge.redraw (C.pos (tag i.castSucc upper)) (C.phiIn i + W.angle t)
    (2 * C.h i.castSucc) (2 * (C.h i.castSucc * exp t)) (W.angle t)

theorem redraw_center (t : ℝ) :
    (W.redraw t).center = Wedge.center (C.pos (tag i.castSucc upper)) (C.phiIn i)
      (2 * C.h i.castSucc) (2 * (C.h i.castSucc * exp t)) (W.angle t) := by
  rw [redraw, Wedge.redraw, add_sub_cancel_right]

theorem eventually_angle :
    ∀ᶠ t in 𝓝 (C.wedgeLogRatio i), W.angle t ∈ Ioo 0 π :=
  W.near.mono fun _ ht => ⟨ht.1.1, ht.1.2.trans (half_lt_self pi_pos)⟩

section Opening

variable {t : ℝ} (ht : W.angle t ∈ Ioo 0 π)
include ht

theorem redraw_radius :
    (W.redraw t).radius =
      Wedge.radius (2 * C.h i.castSucc) (2 * (C.h i.castSucc * exp t)) (W.angle t) := by
  have hh := W.wedge.widths_pos.1
  have hr := Wedge.radius_pos (mul_pos zero_lt_two hh)
    (mul_pos zero_lt_two (mul_pos hh (exp_pos t))) ht
  exact ite_eq_left hr

theorem redraw_marks :
    let S := (W.redraw t).circle
    let F := C.pos (tag i.castSucc lower)
    let A := C.pos (tag i.castSucc upper)
    let B := (W.similarity t).point (C.pos (tag i.succ lower))
    F ∈ S ∧ A ∈ S ∧ B ∈ S ∧ ∠ F A B = W.angle t := by
  have hh := W.wedge.widths_pos.1
  refine Wedge.redraw_marks (mul_pos zero_lt_two hh)
    (mul_pos zero_lt_two (mul_pos hh (exp_pos t))) ht ?_ (W.exit_chord t)
  rw [add_sub_cancel_right, C.two_mul_h]
  exact C.entrance_chord i upper

theorem tip_angle :
    ∠ (C.pos (tag i.castSucc lower)) (C.pos (tag i.castSucc upper))
      ((W.similarity t).point (C.pos (tag i.succ lower))) = W.angle t :=
  (W.redraw_marks ht).2.2.2

theorem redraw_on (s : Side) :
    C.pos (tag i.castSucc s) ∈ (W.redraw t).circle ∧
      (W.similarity t).point (C.pos (tag i.succ s)) ∈ (W.redraw t).circle := by
  obtain ⟨hf, ha, hb, _⟩ := W.redraw_marks ht
  cases s with
  | upper => rw [W.similarity_upper]; exact ⟨ha, ha⟩
  | lower => exact ⟨hf, hb⟩

end Opening

@[simp] theorem redraw_base : W.redraw (C.wedgeLogRatio i) = C.disk i := by
  apply C.eq_disk_of_wedge_marks W.upper_zero
  intro s
  simpa only [W.similarity_point_base] using W.redraw_on W.eventually_angle.self_of_nhds s

theorem contDiffAt_redraw :
    ContDiffAt ℝ ∞ (fun t => (W.redraw t).center) (C.wedgeLogRatio i) ∧
    ContDiffAt ℝ ∞ (fun t => (W.redraw t).radius) (C.wedgeLogRatio i) := by
  have hh := W.wedge.widths_pos.1
  have hb : ContDiffAt ℝ ∞ (fun t => 2 * (C.h i.castSucc * exp t)) (C.wedgeLogRatio i) :=
    contDiffAt_const.mul (contDiffAt_const.mul contDiff_exp.contDiffAt)
  have hw : ContDiffAt ℝ ∞ W.angle (C.wedgeLogRatio i) := W.smooth.of_le (by simp)
  have ht := W.eventually_angle.self_of_nhds
  constructor
  · simp only [W.redraw_center]
    exact Wedge.contDiffAt_center_comp _ _ _ hb hw ht
  · apply (Wedge.contDiffAt_radius_comp hb hw (mul_pos zero_lt_two hh)
      (mul_pos zero_lt_two (mul_pos hh (exp_pos _))) ht).congr_of_eventuallyEq
    exact W.eventually_angle.mono fun _ hu => W.redraw_radius hu

end WedgeOpening

namespace Motion.CarriesExterior

variable {T : Type*} [TopologicalSpace T] [Zero T] {M : C.Motion T} {q : T}
  {W : C.WedgeOpening i} {t : ℝ} (hs : M.CarriesExterior q i.succ (W.similarity t))
  (hin : M.MovesGate q i.castSucc (AffineIsometryEquiv.refl ℝ Pt))
include hs hin

theorem wedge_incident (hd : M.disk q i = W.redraw t) (ht : W.angle t ∈ Ioo 0 π) (s : Side) :
    M.pos q (tag i.castSucc s) ∈ (M.disk q i).circle ∧
      M.pos q (tag i.succ s) ∈ (M.disk q i).circle := by
  rw [hd, hin s, hs.pos _ le_rfl]
  exact W.redraw_on ht s

theorem wedge_preserves_tie (s : Side) (hz : C.rail i s = 0) :
    M.pos q (tag i.castSucc s) = M.pos q (tag i.succ s) := by
  cases s with
  | upper => rw [hin upper, hs.pos _ le_rfl, W.similarity_upper]; rfl
  | lower => exact (C.not_both_rails_zero i ⟨W.upper_zero, hz⟩).elim

end Motion.CarriesExterior

end DiskChain
end DelaunayStretch
