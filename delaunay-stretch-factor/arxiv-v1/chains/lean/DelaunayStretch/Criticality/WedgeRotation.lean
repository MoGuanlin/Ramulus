module

public import DelaunayStretch.Criticality.WedgeLength
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open EuclideanGeometry Filter Ladder Side Set
open scoped ContDiff InnerProductSpace Real Topology

theorem norm_rotationAxis (t : ℝ) : ‖(!₂[Real.cos t, -Real.sin t] : Pt)‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, PiLp.inner_apply, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

def rotateAbout (T : Pt) (t : ℝ) : Pt ≃ᵃⁱ[ℝ] Pt :=
  (queryAxis T (norm_rotationAxis t)).trans (AffineIsometryEquiv.vaddConst ℝ T)

theorem det_rotateAbout (T : Pt) (t : ℝ) : LinearEquiv.det (rotateAbout T t).linear = 1 :=
  det_queryAxis T (norm_rotationAxis t)

theorem rotateAbout_sub (T : Pt) (t : ℝ) (P : Pt) :
    rotateAbout T t P - T =
      Real.cos t • (P - T) + Real.sin t • quarterTurn (P - T) := by
  change queryAxis T (norm_rotationAxis t) P + T - T = _
  rw [add_sub_cancel_right]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change x (queryAxis _ _ _) = _
    rw [x_queryAxis]
    simp [PiLp.inner_apply, Fin.sum_univ_two, quarterTurn, y]
    ring
  · change y (queryAxis _ _ _) = _
    rw [y_queryAxis]
    simp [PiLp.inner_apply, Fin.sum_univ_two, quarterTurn, x, y]
    ring

theorem rotateAbout_apply (T : Pt) (t : ℝ) (P : Pt) :
    rotateAbout T t P = T + (Real.cos t • (P - T) + Real.sin t • quarterTurn (P - T)) :=
  sub_eq_iff_eq_add'.mp (rotateAbout_sub T t P)

@[simp] theorem rotateAbout_zero (T P : Pt) : rotateAbout T 0 P = P := by
  simp [rotateAbout_apply]

@[simp] theorem rotateAbout_self (T : Pt) (t : ℝ) : rotateAbout T t T = T := by
  have h : quarterTurn 0 = 0 := by
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨neg_zero, rfl⟩)
  simp [rotateAbout_apply, h]

theorem contDiff_rotateAbout (T P : Pt) : ContDiff ℝ ∞ (fun t => rotateAbout T t P) := by
  simp only [rotateAbout_apply]
  exact contDiff_const.add ((Real.contDiff_cos.smul_const _).add
    (Real.contDiff_sin.smul_const _))

theorem rotateAbout_chordDir {P T : Pt} {b φ : ℝ} {s : Side}
    (h : P - T = b • s.chordDir φ) (t : ℝ) :
    rotateAbout T t P - T = b • s.chordDir (φ + t) := by
  rw [rotateAbout_sub, h]
  cases s <;> refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [quarterTurn, chordDir, x, y, Real.sin_add, Real.cos_add] <;> ring

theorem Side.inner_quarterTurn_chordDir (s : Side) (φ ψ : ℝ) :
    ⟪quarterTurn (s.chordDir φ), s.chordDir ψ⟫_ℝ = Real.sin (ψ - φ) := by
  cases s <;> simp [quarterTurn, chordDir, x, y, PiLp.inner_apply, Fin.sum_univ_two,
    Real.sin_sub] <;> ring

namespace Wedge

def center (T : Pt) (φ a b w : ℝ) : Pt :=
  T + ((a / 2) • upper.chordDir φ +
    ((b - a * Real.cos w) / (2 * Real.sin w)) • quarterTurn (upper.chordDir φ))

variable {a b w : ℝ} (T : Pt) (φ : ℝ)

theorem dist_tip_center (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    dist T (center T φ a b w) = radius a b w := by
  have hs := Real.sin_pos_of_mem_Ioo hw
  have hq : chordSq a b w = a ^ 2 * Real.sin w ^ 2 + (b - a * Real.cos w) ^ 2 := by
    rw [chordSq, Real.sin_sq]
    ring
  have hn : ‖quarterTurn (upper.chordDir φ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_quarterTurn_quarterTurn,
      real_inner_self_eq_norm_sq, norm_chordDir, one_pow]
  rw [← sq_eq_sq₀ dist_nonneg (radius_pos ha hb hw).le, dist_eq_norm', center,
    add_sub_cancel_left, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    inner_quarterTurn_self, norm_smul, norm_smul, norm_chordDir, mul_one, mul_pow,
    hn, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, radius,
    div_pow (√(chordSq a b w)), Real.sq_sqrt (chordSq_pos ha hb hw).le, hq]
  field_simp
  ring

private theorem dist_center_of_projection {P O : Pt} {g ψ : ℝ}
    (hp : P - T = g • upper.chordDir ψ) (ho : ⟪O - T, upper.chordDir ψ⟫_ℝ = g / 2) :
    dist P O = dist T O := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm', dist_eq_norm',
    ← sub_sub_sub_cancel_right O P T, hp, norm_sub_sq_real, real_inner_smul_right, ho,
    norm_smul, norm_chordDir, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem center_dists {A B : Pt} (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π)
    (hA : A - T = a • upper.chordDir φ) (hB : B - T = b • upper.chordDir (φ + w)) :
    let O := center T φ a b w
    let r := radius a b w
    dist A O = r ∧ dist T O = r ∧ dist B O = r := by
  have ht := dist_tip_center T φ ha hb hw
  refine ⟨(dist_center_of_projection T hA ?_).trans ht, ht,
    (dist_center_of_projection T hB ?_).trans ht⟩
  · rw [center, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_chordDir, inner_quarterTurn_chordDir, sub_self,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
  · have hs := Real.sin_pos_of_mem_Ioo hw
    rw [center, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_chordDir, inner_quarterTurn_chordDir, add_sub_cancel_left]
    field_simp
    ring

theorem contDiffAt_center (a b : ℝ) (hw : w ∈ Ioo 0 π) :
    ContDiffAt ℝ ∞ (center T φ a b) w := by
  have h : ContDiffAt ℝ ∞ (fun u => (b - a * Real.cos u) / (2 * Real.sin u)) w :=
    (contDiffAt_const.sub (contDiffAt_const.mul Real.contDiff_cos.contDiffAt)).div
      (contDiffAt_const.mul Real.contDiff_sin.contDiffAt)
      (mul_pos zero_lt_two (Real.sin_pos_of_mem_Ioo hw)).ne'
  exact contDiffAt_const.add (contDiffAt_const.add (h.smul_const _))

theorem contDiffAt_radius (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    ContDiffAt ℝ ∞ (radius a b) w := by
  have hc : ContDiffAt ℝ ∞ (chordSq a b) w :=
    contDiffAt_const.sub (contDiffAt_const.mul Real.contDiff_cos.contDiffAt)
  exact (hc.sqrt (chordSq_pos ha hb hw).ne').div
    (contDiffAt_const.mul Real.contDiff_sin.contDiffAt)
    (mul_pos zero_lt_two (Real.sin_pos_of_mem_Ioo hw)).ne'

end Wedge

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1))

def tipRotation (t : ℝ) : Pt ≃ᵃⁱ[ℝ] Pt := rotateAbout (C.pos (tag i.castSucc upper)) t

@[simp] theorem tipRotation_zero (P : Pt) : C.tipRotation i 0 P = P :=
  rotateAbout_zero _ _

variable (hz : C.rail i upper = 0) {t : ℝ}
include hz

theorem tipRotation_upper (t : ℝ) :
    C.tipRotation i t (C.pos (tag i.succ upper)) = C.pos (tag i.castSucc upper) := by
  rw [← (C.zero_rail_tip i upper hz).1, tipRotation, rotateAbout_self]

theorem tipRotation_dists (t : ℝ) :
    dist (C.pos (tag i.castSucc lower)) (C.pos (tag i.castSucc upper)) = C.g i.castSucc ∧
    dist (C.tipRotation i t (C.pos (tag i.succ lower))) (C.pos (tag i.castSucc upper)) =
      C.g i.succ := by
  refine ⟨C.dist_opposite _ upper, ?_⟩
  rw [← C.tipRotation_upper i hz t, AffineIsometryEquiv.dist_map]
  exact C.dist_opposite _ upper

theorem tipRotation_exit_chord (t : ℝ) :
    C.tipRotation i t (C.pos (tag i.succ lower)) - C.pos (tag i.castSucc upper) =
      C.g i.succ • upper.chordDir (C.phiIn i + (C.meanRailAngle i + t)) := by
  have he := C.exit_chord i upper
  rw [opposite_upper, ← (C.zero_rail_tip i upper hz).1] at he
  rw [tipRotation, rotateAbout_chordDir he, ← add_assoc,
    ← eq_add_of_sub_eq' ((C.upper_rail_eq_zero_iff i).mp hz).symm]

theorem tipRotation_angle (ht : C.meanRailAngle i + t ∈ Ioo 0 π) :
    ∠ (C.pos (tag i.castSucc lower)) (C.pos (tag i.castSucc upper))
      (C.tipRotation i t (C.pos (tag i.succ lower))) = C.meanRailAngle i + t := by
  have hw : C.IsWedge i := ⟨upper, hz⟩
  have hA := C.entrance_chord i upper
  rw [opposite_upper] at hA
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hA, C.tipRotation_exit_chord i hz,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hw.chords_pos.1,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hw.chords_pos.2,
    upper.angle_chordDir (by rw [add_sub_cancel_left, abs_of_pos ht.1]; exact ht.2.le),
    add_sub_cancel_left, abs_of_pos ht.1]

theorem tipRotation_not_collinear (ht : C.meanRailAngle i + t ∈ Ioo 0 π) :
    ¬ Collinear ℝ ({C.pos (tag i.castSucc lower), C.pos (tag i.castSucc upper),
      C.tipRotation i t (C.pos (tag i.succ lower))} : Set Pt) := by
  have hw : C.IsWedge i := ⟨upper, hz⟩
  obtain ⟨ha, hb⟩ := C.tipRotation_dists i hz t
  rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi, C.tipRotation_angle i hz ht,
    or_iff_right (dist_pos.mp (hw.chords_pos.1.trans_eq ha.symm)),
    or_iff_right (dist_pos.mp (hw.chords_pos.2.trans_eq hb.symm)), or_iff_right ht.1.ne']
  exact ht.2.ne

def wedgeDisk (t : ℝ) : Disk :=
  if ht : C.meanRailAngle i + t ∈ Ioo 0 π then
    let hw : C.IsWedge i := ⟨upper, hz⟩
    ⟨Wedge.center (C.pos (tag i.castSucc upper)) (C.phiIn i)
        (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i + t),
      Wedge.radius (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i + t),
      Wedge.radius_pos hw.chords_pos.1 hw.chords_pos.2 ht⟩
  else C.disk i

theorem wedgeDisk_center (ht : C.meanRailAngle i + t ∈ Ioo 0 π) :
    (C.wedgeDisk i hz t).center = Wedge.center (C.pos (tag i.castSucc upper))
      (C.phiIn i) (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i + t) := by
  rw [wedgeDisk, dite_eq_left ht]

theorem wedgeDisk_radius (ht : C.meanRailAngle i + t ∈ Ioo 0 π) :
    (C.wedgeDisk i hz t).radius =
      Wedge.radius (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i + t) := by
  rw [wedgeDisk, dite_eq_left ht]

theorem wedgeDisk_marks (ht : C.meanRailAngle i + t ∈ Ioo 0 π) :
    let S := (C.wedgeDisk i hz t).circle
    C.pos (tag i.castSucc lower) ∈ S ∧ C.pos (tag i.castSucc upper) ∈ S ∧
      C.tipRotation i t (C.pos (tag i.succ lower)) ∈ S := by
  have hw : C.IsWedge i := ⟨upper, hz⟩
  simp only [Disk.mem_circle, C.wedgeDisk_center i hz ht, C.wedgeDisk_radius i hz ht]
  exact Wedge.center_dists _ _ hw.chords_pos.1 hw.chords_pos.2 ht
    (C.entrance_chord i upper) (C.tipRotation_exit_chord i hz t)

theorem wedgeDisk_on (ht : C.meanRailAngle i + t ∈ Ioo 0 π) (s : Side) :
    C.pos (tag i.castSucc s) ∈ (C.wedgeDisk i hz t).circle ∧
    C.tipRotation i t (C.pos (tag i.succ s)) ∈ (C.wedgeDisk i hz t).circle := by
  obtain ⟨ha, hu, hb⟩ := C.wedgeDisk_marks i hz ht
  cases s with
  | upper => rw [C.tipRotation_upper i hz]; exact ⟨hu, hu⟩
  | lower => exact ⟨ha, hb⟩

theorem wedgeDisk_unique (ht : C.meanRailAngle i + t ∈ Ioo 0 π) {O : Disk}
    (ha : C.pos (tag i.castSucc lower) ∈ O.circle) (hu : C.pos (tag i.castSucc upper) ∈ O.circle)
    (hb : C.tipRotation i t (C.pos (tag i.succ lower)) ∈ O.circle) :
    C.wedgeDisk i hz t = O := by
  obtain ⟨ha', hu', hb'⟩ := C.wedgeDisk_marks i hz ht
  have hn := C.tipRotation_not_collinear i hz ht
  by_contra hne
  exact (Disk.eq_or_eq_of_mem_circles hne (ne₁₂_of_not_collinear hn)
    ⟨ha', ha⟩ ⟨hu', hu⟩ ⟨hb', hb⟩).elim (ne₁₃_of_not_collinear hn).symm
      (ne₂₃_of_not_collinear hn).symm

omit hz in
theorem eventually_wedge_angle_add (ht : C.meanRailAngle i + t ∈ Ioo 0 π) :
    ∀ᶠ u in 𝓝 t, C.meanRailAngle i + u ∈ Ioo 0 π :=
  (continuousAt_const.add continuousAt_id).eventually_mem (isOpen_Ioo.mem_nhds ht)

theorem eventually_wedge_angle : ∀ᶠ t in 𝓝 (0 : ℝ), C.meanRailAngle i + t ∈ Ioo 0 π := by
  apply C.eventually_wedge_angle_add i
  rw [add_zero]
  exact IsWedge.angle_mem (show C.IsWedge i from ⟨upper, hz⟩)

@[simp] theorem wedgeDisk_zero : C.wedgeDisk i hz 0 = C.disk i := by
  apply C.wedgeDisk_unique i hz (C.eventually_wedge_angle i hz).self_of_nhds
    (C.entrance_on i lower) (C.entrance_on i upper)
  rw [C.tipRotation_zero]
  exact C.exit_on i lower

theorem contDiffAt_wedgeDisk (ht : C.meanRailAngle i + t ∈ Ioo 0 π) :
    ContDiffAt ℝ ∞ (fun u => (C.wedgeDisk i hz u).center) t ∧
    ContDiffAt ℝ ∞ (fun u => (C.wedgeDisk i hz u).radius) t := by
  have hw : C.IsWedge i := ⟨upper, hz⟩
  have hd : ContDiffAt ℝ ∞ (fun u => C.meanRailAngle i + u) t :=
    contDiffAt_const.add contDiffAt_id
  have hc := Wedge.contDiffAt_center (C.pos (tag i.castSucc upper)) (C.phiIn i)
    (C.g i.castSucc) (C.g i.succ) ht
  have hr := Wedge.contDiffAt_radius hw.chords_pos.1 hw.chords_pos.2 ht
  have he := C.eventually_wedge_angle_add i ht
  exact ⟨(hc.fun_comp t hd).congr_of_eventuallyEq (he.mono fun _ hu => C.wedgeDisk_center i hz hu),
    (hr.fun_comp t hd).congr_of_eventuallyEq (he.mono fun _ hu => C.wedgeDisk_radius i hz hu)⟩

theorem wedgeRotation :
    ContDiffAt ℝ ∞ (fun t => (C.wedgeDisk i hz t).center) 0 ∧
    ContDiffAt ℝ ∞ (fun t => (C.wedgeDisk i hz t).radius) 0 ∧
    C.wedgeDisk i hz 0 = C.disk i ∧
    ∀ᶠ t in 𝓝 (0 : ℝ),
      let T := C.pos (tag i.castSucc upper)
      let A := C.pos (tag i.castSucc lower)
      let B := C.tipRotation i t (C.pos (tag i.succ lower))
      C.tipRotation i t (C.pos (tag i.succ upper)) = T ∧
      dist A T = C.g i.castSucc ∧ dist B T = C.g i.succ ∧
      ∠ A T B = C.meanRailAngle i + t ∧ ¬ Collinear ℝ ({A, T, B} : Set Pt) ∧
      ({A, T, B} : Set Pt) ⊆ (C.wedgeDisk i hz t).circle := by
  have he := C.eventually_wedge_angle i hz
  obtain ⟨hc, hr⟩ := C.contDiffAt_wedgeDisk i hz he.self_of_nhds
  refine ⟨hc, hr, C.wedgeDisk_zero i hz, he.mono fun t ht => ?_⟩
  obtain ⟨ha, hb⟩ := C.tipRotation_dists i hz t
  refine ⟨C.tipRotation_upper i hz t, ha, hb, C.tipRotation_angle i hz ht,
    C.tipRotation_not_collinear i hz ht, ?_⟩
  simpa only [insert_subset_iff, singleton_subset_iff] using C.wedgeDisk_marks i hz ht

end DiskChain
end DelaunayStretch
