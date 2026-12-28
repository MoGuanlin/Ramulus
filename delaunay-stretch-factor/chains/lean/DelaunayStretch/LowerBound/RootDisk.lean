module

public import DelaunayStretch.LowerBound.SwitchDisk
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

def mirrorPoint (p : Pt) : Pt := !₂[-x p, y p]

@[simp] theorem x_mirrorPoint (p : Pt) : x (mirrorPoint p) = -x p := rfl
@[simp] theorem y_mirrorPoint (p : Pt) : y (mirrorPoint p) = y p := rfl

@[simp] theorem mirrorPoint_mirrorPoint (p : Pt) : mirrorPoint (mirrorPoint p) = p := by
  apply pt_ext <;> simp

def mirrorDisk (O : Disk) : Disk := ⟨mirrorPoint O.center, O.radius, O.radius_pos⟩

theorem mirrorDisk_power (O : Disk) (p : Pt) :
    (mirrorDisk O).power p = O.power (mirrorPoint p) := by
  simp only [Disk.power, dist_sq_coordinates, mirrorDisk, x_mirrorPoint, y_mirrorPoint]
  ring

theorem mirrorDisk_arcPoint (O : Disk) (s : Side) (t : ℝ) :
    (mirrorDisk O).arcPoint s (-t) = mirrorPoint (O.arcPoint s t) := by
  apply pt_ext
  · rw [Disk.x_arcPoint, x_mirrorPoint, Disk.x_arcPoint, sin_neg]
    simp only [mirrorDisk, x_mirrorPoint]
    ring
  · cases s <;> simp [Disk.arcPoint, mirrorDisk, mirrorPoint, y]

namespace PlanarGate

variable (G : PlanarGate)

def mirror : PlanarGate := ⟨mirrorPoint G.mid, -G.angle, G.h⟩

theorem mirror_line (t : ℝ) : G.mirror.line t = mirrorPoint (G.line t) := by
  apply pt_ext
  · simp only [x_line, x_mirrorPoint, mirror, sin_neg]
    ring
  · simp only [y_line, y_mirrorPoint, mirror, cos_neg]

theorem mirror_endpoint (s : Side) : G.mirror.endpoint s = mirrorPoint (G.endpoint s) := by
  cases s <;> exact G.mirror_line _

theorem mirror_contact : G.mirror.contact = mirrorPoint G.contact := by
  refine pt_ext ?_ rfl
  change -x G.mid + y G.mid * tan (-G.angle) = -(x G.mid + y G.mid * tan G.angle)
  rw [tan_neg, mul_neg, neg_add]

theorem mirror_normalCoord (p : Pt) :
    G.mirror.normalCoord p = -G.normalCoord (mirrorPoint p) := by
  simp only [normalCoord, mirror, x_mirrorPoint, y_mirrorPoint, sin_neg, cos_neg]
  ring

theorem CrossesAxis.mirror {G : PlanarGate} (hc : G.CrossesAxis) : G.mirror.CrossesAxis := by
  simpa only [CrossesAxis, PlanarGate.mirror, y_mirrorPoint, cos_neg] using hc

theorem Pencil.mirror_outgoing_caps {G : PlanarGate} {A B : Disk} (H : G.Pencil A B) :
    (mirrorDisk A).circle ∩ (mirrorDisk B).closedDisk =
      (mirrorDisk A).circle ∩ {p | G.mirror.normalCoord p ≤ 0} ∧
    (mirrorDisk A).circle ∩ (mirrorDisk B).openDisk =
      (mirrorDisk A).circle ∩ {p | G.mirror.normalCoord p < 0} := by
  constructor <;> ext p <;>
    simp only [mem_inter_iff, ← Disk.power_eq_zero_iff, ← Disk.power_nonpos_iff,
      ← Disk.power_neg_iff, mirrorDisk_power, mem_ofPred_eq, mirror_normalCoord, neg_nonpos,
      neg_neg_iff_pos] <;>
    refine and_congr_right fun hp => ?_
  · simpa only [hp] using H.power_ge_iff (mirrorPoint p)
  · simpa only [hp] using H.power_gt_iff (mirrorPoint p)

end PlanarGate

variable (R : ODERootData) {n i : ℕ}

def rootDisk : Disk := ⟨!₂[0, -R.y₀], 1, one_pos⟩

def rootW : Pt := !₂[0, -1 - R.y₀]

def rootRightGate : PlanarGate :=
  ⟨!₂[R.D * sin R.D, -(sin R.D) ^ 2 - R.y₀], -R.D, R.D⟩

def rootLeftGate : PlanarGate := (rootRightGate R).mirror

theorem mirror_rootDisk : mirrorDisk (rootDisk R) = rootDisk R := by
  simp [mirrorDisk, rootDisk, mirrorPoint, x, y]

theorem prefix_start_gate (n : ℕ) :
    nodeGate R (n := n) 0 0 = rootRightGate R := by
  simp [nodeGate, meshes, meshSign, FrozenMesh.nodeFlow, prefixMesh, FrozenMesh.width,
    rightRoot, planarGate, advance, rootRightGate]

theorem rootRightGate_crossesAxis : (rootRightGate R).CrossesAxis := by
  refine ⟨R.D_mem.1, ?_⟩
  change |-(sin R.D) ^ 2 - R.y₀| < R.D * cos (-R.D)
  have h := sin_sq_add_cos_sq R.D
  rw [R.cos_D] at h
  rw [cos_neg, R.cos_D, abs_lt]
  constructor <;> linarith only [h, R.root_query_crossing.1, R.root_query_crossing.2]

theorem rootLeftGate_crossesAxis : (rootLeftGate R).CrossesAxis :=
  (rootRightGate_crossesAxis R).mirror

theorem rootRightGate_contact : (rootRightGate R).contact = !₂[R.rootRightContact, 0] := by
  refine pt_ext ?_ rfl
  change R.D * sin R.D + (-(sin R.D) ^ 2 - R.y₀) * tan (-R.D) = R.rootRightContact
  rw [ODERootData.rootRightContact]
  ring

theorem rootLeftGate_contact : (rootLeftGate R).contact = !₂[R.rootLeftContact, 0] := by
  rw [rootLeftGate, PlanarGate.mirror_contact, rootRightGate_contact, R.rootLeftContact_eq]
  rfl

theorem rootDisk_contacts :
    let l := x (rootLeftGate R).contact
    let r := x (rootRightGate R).contact
    r = sin R.D * (1 + R.y₀) / R.D ∧ l = -r ∧ 8 / 5 < r - l := by
  dsimp only
  rw [rootLeftGate_contact, rootRightGate_contact]
  exact ⟨R.rootRightContact_eq, R.rootLeftContact_eq, R.root_contact_span⟩

theorem rootDisk_eq_exit : rootDisk R = (rootRightGate R).disk 1 one_pos := by
  have hd : (rootRightGate R).offset 1 = sin R.D := by
    change √(1 ^ 2 - R.D ^ 2) = sin R.D
    have h := sin_sq R.D
    rw [R.cos_D] at h
    rw [one_pow, ← h, sqrt_sq (by linarith only [R.sin_D_query_bounds.1])]
  have he : (rootDisk R).center = (rootRightGate R).center 1 := by
    rw [PlanarGate.center, hd]
    apply pt_ext <;> simp [rootDisk, rootRightGate, x, y, R.cos_D] <;> ring
  exact (rootRightGate R).eq_disk_of_center_eq he

def rootPos : Side → ℝ
  | upper => 2 * R.D
  | lower => 0

theorem rootPos_eq (s : Side) :
    rootPos R s = π / 2 - railAngle s (rootRightGate R).angle ((rootRightGate R).h / 1) := by
  cases s <;> simp only [rootPos, rootRightGate, railAngle, sideSign, div_one, R.arcsin_D] <;> ring

theorem rootDisk_right_arcPoint (s : Side) :
    (rootDisk R).arcPoint s (rootPos R s) = (rootRightGate R).endpoint s := by
  rw [rootDisk_eq_exit, rootPos_eq]
  exact (rootRightGate R).arcPoint_endpoint R.D_mem.1 R.D_mem.2 s

theorem rootDisk_left_arcPoint (s : Side) :
    (rootDisk R).arcPoint s (-(rootPos R s)) = (rootLeftGate R).endpoint s := by
  rw [rootLeftGate, PlanarGate.mirror_endpoint, ← rootDisk_right_arcPoint,
    ← mirrorDisk_arcPoint, mirror_rootDisk]

theorem rootRightGate_upper :
    (rootRightGate R).endpoint upper = !₂[2 * R.D * sin R.D, 2 * R.D ^ 2 - 1 - R.y₀] := by
  rw [← rootDisk_right_arcPoint]
  apply pt_ext <;> simp [Disk.arcPoint, rootDisk, rootPos, x, y, sin_two_mul, cos_two_mul,
    R.cos_D] <;> ring

theorem rootRightGate_lower : (rootRightGate R).endpoint lower = rootW R := by
  rw [← rootDisk_right_arcPoint]
  apply pt_ext <;> simp [Disk.arcPoint, rootDisk, rootPos, rootW, x, y]
  ring

theorem rootLeftGate_lower : (rootLeftGate R).endpoint lower = rootW R := by
  rw [rootLeftGate, PlanarGate.mirror_endpoint, rootRightGate_lower]
  simp [mirrorPoint, rootW, x, y]

theorem rootDisk_chords :
    (rootLeftGate R).IsChord (rootDisk R) ∧ (rootRightGate R).IsChord (rootDisk R) := by
  refine ⟨⟨rootLeftGate_crossesAxis R, fun s => ?_⟩, ⟨rootRightGate_crossesAxis R, fun s => ?_⟩⟩
  · rw [← rootDisk_left_arcPoint]
    exact Disk.arcPoint_mem_circle _ _ _
  · rw [← rootDisk_right_arcPoint]
    exact Disk.arcPoint_mem_circle _ _ _

theorem rootDisk_arcPos (s : Side) :
    (rootDisk R).arcPos s ((rootLeftGate R).endpoint s) = -(rootPos R s) ∧
    (rootDisk R).arcPos s ((rootRightGate R).endpoint s) = rootPos R s := by
  rw [← rootDisk_left_arcPoint, ← rootDisk_right_arcPoint]
  constructor <;> apply Disk.arcPos_arcPoint <;> cases s <;>
    simp only [rootPos, mem_Ioc] <;> constructor <;>
    linarith only [R.D_mem.1, R.D_mem.2, pi_gt_three]

theorem rootDisk_ordered (s : Side) :
    (rootDisk R).arcPos s ((rootLeftGate R).endpoint s) ≤
      (rootDisk R).arcPos s ((rootRightGate R).endpoint s) := by
  rw [(rootDisk_arcPos R s).1, (rootDisk_arcPos R s).2]
  apply neg_le_self
  cases s
  · exact (mul_pos two_pos R.D_mem.1).le
  · exact le_rfl

theorem rootDisk_endpoint_eq_iff (s : Side) :
    (rootLeftGate R).endpoint s = (rootRightGate R).endpoint s ↔ s = lower := by
  cases s
  · refine iff_of_false (fun he => ?_) (by decide)
    have hh := congrArg ((rootDisk R).arcPos upper) he
    rw [(rootDisk_arcPos R upper).1, (rootDisk_arcPos R upper).2] at hh
    exact (neg_lt_self (mul_pos two_pos R.D_mem.1)).ne hh
  · rw [rootLeftGate_lower, rootRightGate_lower]
    exact iff_of_true rfl rfl

theorem rootDisk_caps :
    let O := rootDisk R
    let incoming := O.circle ∩ {p | (rootLeftGate R).normalCoord p ≤ 0}
    let outgoing := O.circle ∩ {p | 0 ≤ (rootRightGate R).normalCoord p}
    StrongCaps O incoming outgoing ∧ incoming ∩ outgoing = {rootW R} := by
  obtain ⟨ha, hb⟩ := rootDisk_chords R
  rw [← rootLeftGate_lower]
  exact ha.caps_touch hb (rootDisk_ordered R) lower (rootDisk_endpoint_eq_iff R)

theorem rootDisk_gateArcs :
    (⋃ s, gateArc (rootDisk R) (rootLeftGate R) (rootRightGate R) s) =
      (rootDisk R).arcPoint upper '' Icc (-(2 * R.D)) (2 * R.D) ∪ {rootW R} := by
  have he := (rootDisk_endpoint_eq_iff R lower).mpr rfl
  rw [iUnion_shortSide 0]
  change gateArc _ _ _ upper ∪ gateArc _ _ _ lower = _
  rw [(rootDisk_chords R).1.gateArc_singleton lower he, rootLeftGate_lower,
    gateArc, (rootDisk_arcPos R upper).1, (rootDisk_arcPos R upper).2]
  rfl

theorem rootDisk_upper_halves :
    let O := rootDisk R
    let right := (fun a => O.arcPoint upper (π / 2 - a)) '' Icc R.rootEnd (π / 2)
    gateArc O (rootLeftGate R) (rootRightGate R) upper = mirrorPoint '' right ∪ right := by
  intro O right
  have hr : right = O.arcPoint upper '' Icc 0 (2 * R.D) := by
    unfold right
    rw [← image_image (O.arcPoint upper) (fun a => π / 2 - a), image_const_sub_Icc,
      sub_self, ODERootData.rootEnd, sub_sub_cancel]
  have hl : mirrorPoint '' right = O.arcPoint upper '' Icc (-(2 * R.D)) 0 := by
    rw [hr, image_image]
    simp only [O, ← mirrorDisk_arcPoint, mirror_rootDisk]
    rw [← image_image _ Neg.neg, image_neg_Icc, neg_zero]
  have hd := (mul_pos two_pos R.D_mem.1).le
  rw [hl, hr, ← image_union, Icc_union_Icc_eq_Icc (neg_nonpos.mpr hd) hd,
    gateArc, (rootDisk_arcPos R upper).1, (rootDisk_arcPos R upper).2]
  rfl

theorem rootDisk_rail :
    let w := gateRail (rootDisk R) (rootLeftGate R) (rootRightGate R)
    w upper = 4 * R.D ∧ w lower = 0 := by
  constructor <;> rw [gateRail, (rootDisk_arcPos R _).1, (rootDisk_arcPos R _).2] <;>
    simp only [rootDisk, rootPos] <;> ring

theorem rootDisk_rail_balance :
    let w := gateRail (rootDisk R) (rootLeftGate R) (rootRightGate R)
    (w upper + w lower) / 2 = 2 * R.D ∧ w upper - w lower = 4 * R.D := by
  dsimp only
  rw [(rootDisk_rail R).1, (rootDisk_rail R).2, add_zero, sub_zero]
  exact ⟨by ring, rfl⟩

variable {R} (C : LowerNumericCertificate R)
include C

theorem prefix_radius_lt_one (hi : i < (prefixMesh R n).count) :
    (prefixMesh R n).radius i < 1 :=
  ((prefixMesh R n).radius_bounds C hi).2.trans R.root_radius

theorem rootDisk_pencil (n : ℕ) :
    (rootRightGate R).Pencil (rootDisk R) (cellDisk C (n := n) 0 (prefixMesh R n).count_pos) := by
  have hi := (prefixMesh R n).count_pos
  rw [rootDisk_eq_exit, ← prefix_start_gate R n]
  exact (nodeGate_crossesAxis C (n := n) 0 hi.le).pencil
    (nodeGate_lt_radius C (n := n) 0 hi) (prefix_radius_lt_one C hi)

theorem rootDisk_connecting_caps (n : ℕ) :
    let O := rootDisk R
    let B := cellDisk C (n := n) 0 (prefixMesh R n).count_pos
    let incoming := O.circle ∩ (mirrorDisk B).closedDisk
    let outgoing := O.circle ∩ B.closedDisk
    StrongCaps O incoming outgoing ∧ incoming ∩ outgoing = {rootW R} ∧
      O.circle \ ((mirrorDisk B).openDisk ∪ B.openDisk) =
        O.arcPoint upper '' Icc (-(2 * R.D)) (2 * R.D) ∪ {rootW R} := by
  have H := rootDisk_pencil C n
  obtain ⟨hl, hl'⟩ := H.mirror_outgoing_caps
  rw [mirror_rootDisk] at hl hl'
  obtain ⟨ha, hb⟩ := rootDisk_chords R
  dsimp only
  rw [hl, H.outgoing_cap, ← sdiff_self_inter, inter_union_distrib_left, hl', H.outgoing_open_cap]
  exact ⟨(rootDisk_caps R).1, (rootDisk_caps R).2,
    (ha.remaining_rails hb).trans (rootDisk_gateArcs R)⟩

end DelaunayStretch.LowerBound
