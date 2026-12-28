module

public import DelaunayStretch.DiskChain
public import DelaunayStretch.LowerBound.FrozenContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

theorem pt_ext {p q : Pt} (hx : x p = x q) (hy : y p = y q) : p = q :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩)

structure PlanarGate where
  mid : Pt
  angle : ℝ
  h : ℝ

namespace PlanarGate

variable (G : PlanarGate)

def line : ℝ →ᵃ[ℝ] Pt :=
  AffineMap.const ℝ ℝ G.mid +
    (LinearMap.toSpanSingleton ℝ Pt !₂[-sin G.angle, cos G.angle]).toAffineMap

theorem x_line (t : ℝ) : x (G.line t) = x G.mid - t * sin G.angle := by
  change x G.mid + t * -sin G.angle = _
  rw [mul_neg, sub_eq_add_neg]

theorem y_line (t : ℝ) : y (G.line t) = y G.mid + t * cos G.angle := rfl

@[simp] theorem line_zero : G.line 0 = G.mid := by
  apply pt_ext <;> simp [x_line, y_line]

theorem dist_line (s t : ℝ) : dist (G.line s) (G.line t) = |s - t| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [dist_sq_coordinates, G.x_line, G.x_line, G.y_line, G.y_line, sq_abs]
  linear_combination (s - t) ^ 2 * sin_sq_add_cos_sq G.angle

def endpoint : Side → Pt
  | upper => G.line G.h
  | lower => G.line (-G.h)

theorem rung_length (hh : 0 < G.h) :
    dist (G.endpoint upper) (G.endpoint lower) = 2 * G.h := by
  rw [endpoint, endpoint, G.dist_line, sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]

theorem openSegment_eq (hh : 0 < G.h) :
    openSegment ℝ (G.endpoint upper) (G.endpoint lower) = G.line '' Ioo (-G.h) G.h := by
  rw [endpoint, endpoint, openSegment_symm, ← image_openSegment, openSegment_eq_Ioo (neg_lt_self hh)]

def contact : Pt := !₂[x G.mid + y G.mid * tan G.angle, 0]

@[simp] theorem y_contact : y G.contact = 0 := rfl

def CrossesAxis : Prop := 0 < G.h ∧ |y G.mid| < G.h * cos G.angle

namespace CrossesAxis

variable {G} (hc : G.CrossesAxis)
include hc

theorem cos_pos : 0 < cos G.angle :=
  pos_of_mul_pos_right ((abs_nonneg _).trans_lt hc.2) hc.1.le

theorem straddle : 0 < y (G.endpoint upper) ∧ y (G.endpoint lower) < 0 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hc.2
  rw [endpoint, endpoint, G.y_line, G.y_line, neg_mul]
  constructor <;> linarith only [hl, hu]

theorem contact_eq : G.contact = G.line (-y G.mid / cos G.angle) := by
  apply pt_ext
  · change x G.mid + y G.mid * tan G.angle = _
    rw [G.x_line, tan_eq_sin_div_cos, neg_div, neg_mul, sub_neg_eq_add, div_mul_eq_mul_div,
      mul_div_assoc]
  · rw [G.y_contact, G.y_line, div_mul_cancel₀ _ hc.cos_pos.ne', add_neg_cancel]

theorem contact_mem : G.contact ∈ openSegment ℝ (G.endpoint upper) (G.endpoint lower) := by
  rw [G.openSegment_eq hc.1, hc.contact_eq]
  apply mem_image_of_mem
  rw [mem_Ioo, ← abs_lt, abs_div, abs_neg, abs_of_pos hc.cos_pos, div_lt_iff₀ hc.cos_pos]
  exact hc.2

end CrossesAxis

def normalCoord (p : Pt) : ℝ :=
  (x p - x G.mid) * cos G.angle + (y p - y G.mid) * sin G.angle

@[simp] theorem normalCoord_line (t : ℝ) : G.normalCoord (G.line t) = 0 := by
  rw [normalCoord, G.x_line, G.y_line]
  ring

def offset (r : ℝ) : ℝ := √(r ^ 2 - G.h ^ 2)

def center (r : ℝ) : Pt :=
  !₂[x G.mid - G.offset r * cos G.angle, y G.mid - G.offset r * sin G.angle]

def disk (r : ℝ) (hr : 0 < r) : Disk := ⟨G.center r, r, hr⟩

variable {r : ℝ}

theorem offset_pos (hh : 0 < G.h) (hr : G.h < r) : 0 < G.offset r :=
  sqrt_pos_of_pos (sub_pos.mpr ((sq_lt_sq₀ hh.le (hh.trans hr).le).mpr hr))

theorem offset_sq (hh : 0 < G.h) (hr : G.h < r) : G.offset r ^ 2 = r ^ 2 - G.h ^ 2 :=
  sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ hh.le (hh.trans hr).le).mpr hr.le))

theorem offset_eq_mul_d (hr : 0 < r) : G.offset r = r * d (G.h / r) := by
  calc
    G.offset r = √(r ^ 2 * (1 - (G.h / r) ^ 2)) := by
      rw [offset, mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
    _ = r * d (G.h / r) := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hr.le, d]

theorem power_eq (hh : 0 < G.h) (hr : G.h < r) (p : Pt) :
    (G.disk r (hh.trans hr)).power p =
      dist p G.mid ^ 2 - G.h ^ 2 + 2 * G.offset r * G.normalCoord p := by
  rw [Disk.power, dist_sq_coordinates, dist_sq_coordinates, normalCoord]
  change (x p - (x G.mid - G.offset r * cos G.angle)) ^ 2 +
    (y p - (y G.mid - G.offset r * sin G.angle)) ^ 2 - r ^ 2 = _
  linear_combination G.offset r ^ 2 * sin_sq_add_cos_sq G.angle + G.offset_sq hh hr

theorem power_line (hh : 0 < G.h) (hr : G.h < r) (t : ℝ) :
    (G.disk r (hh.trans hr)).power (G.line t) = t ^ 2 - G.h ^ 2 := by
  rw [G.power_eq hh hr, G.normalCoord_line, mul_zero, add_zero, ← G.line_zero,
    G.dist_line, sub_zero, sq_abs]

theorem line_mem_circle_iff (hh : 0 < G.h) (hr : G.h < r) (t : ℝ) :
    G.line t ∈ (G.disk r (hh.trans hr)).circle ↔ t = G.h ∨ t = -G.h := by
  rw [← Disk.power_eq_zero_iff, G.power_line hh hr, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

theorem endpoint_mem_circle (hh : 0 < G.h) (hr : G.h < r) (s : Side) :
    G.endpoint s ∈ (G.disk r (hh.trans hr)).circle := by
  cases s <;> simp [endpoint, G.line_mem_circle_iff hh hr]

end PlanarGate

variable (R : ODERootData) {e θ : ℝ} {v : RailState} {n i : ℕ}

def planarGate (e : ℝ) (v : RailState) (θ : ℝ) : PlanarGate :=
  ⟨!₂[R.D * sin R.D + v.X, v.Y - R.y₀], e * θ, v.h⟩

theorem cos_signed (he : |e| = 1) (θ : ℝ) : cos (e * θ) = cos θ := by
  rw [← cos_abs, abs_mul, he, one_mul, cos_abs]

theorem sin_signed (he : |e| = 1) (θ : ℝ) : sin (e * θ) = e * sin θ := by
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl <;> simp

theorem planarGate_contact (e : ℝ) (v : RailState) (θ : ℝ) :
    (planarGate R e v θ).contact = !₂[contactX R e v θ, 0] := by
  refine pt_ext ?_ rfl
  change R.D * sin R.D + v.X + (v.Y - R.y₀) * tan (e * θ) = contactX R e v θ
  rw [contactX]
  ring

theorem planarGate_crossesAxis (he : |e| = 1) (hh : 0 < v.h) (hc : CrossesQuery R v θ) :
    (planarGate R e v θ).CrossesAxis := by
  refine ⟨hh, ?_⟩
  change |v.Y - R.y₀| < v.h * cos (e * θ)
  rw [cos_signed he, abs_lt]
  constructor <;> linarith only [hc.1, hc.2]

def cellGate (k : Fin (n + 1)) (i : ℕ) (θ : ℝ) : PlanarGate :=
  planarGate R (meshSign k) (frozenGate R k i θ) θ

def nodeGate (k : Fin (n + 1)) (i : ℕ) : PlanarGate :=
  let M := meshes R n k
  planarGate R (meshSign k) (onMesh R FrozenMesh.frozenEnd k (M.nodeFlow i)) (M.node i)

theorem nodeGate_contact (k : Fin (n + 1)) (i : ℕ) :
    (nodeGate R k i).contact = !₂[nodeContact R k i, 0] :=
  planarGate_contact R _ _ _

theorem cellGate_h (k : Fin (n + 1)) (i : ℕ) (θ : ℝ) :
    (cellGate R k i θ).h = (meshes R n k).interpolant i θ :=
  frozenGate_width R k i θ

theorem cellGate_left (k : Fin (n + 1)) (i : ℕ) :
    cellGate R k i ((meshes R n k).node i) = nodeGate R k i := by
  simp only [cellGate, frozenGate, FrozenMesh.partialFlow_left, nodeGate, onMesh_frozen_eq,
    planarGate, advance]

theorem cellGate_right (k : Fin (n + 1)) (i : ℕ) :
    cellGate R k i ((meshes R n k).node (i + 1)) = nodeGate R k (i + 1) := by
  simp only [cellGate, frozenGate, FrozenMesh.partialFlow_right, nodeGate]

theorem nodeGate_h (k : Fin (n + 1)) (i : ℕ) :
    (nodeGate R k i).h = (meshes R n k).width ((meshes R n k).node i) := by
  rw [← cellGate_left, cellGate_h, FrozenMesh.interpolant_left]

variable {R} (C : LowerNumericCertificate R)
include C

theorem cellGate_crossesAxis (k : Fin (n + 1)) (hi : i < (meshes R n k).count)
    (hθ : θ ∈ Icc ((meshes R n k).node i) ((meshes R n k).node (i + 1))) :
    (cellGate R k i θ).CrossesAxis := by
  refine planarGate_crossesAxis R (abs_meshSign k) ?_ (gate_query_crossing C k hi hθ)
  rw [frozenGate_width]
  exact (R.cycleWidth_pos n).trans_le ((meshes R n k).interpolant_ge C hi hθ)

theorem nodeGate_crossesAxis (k : Fin (n + 1)) (hi : i ≤ (meshes R n k).count) :
    (nodeGate R k i).CrossesAxis := by
  let M := meshes R n k
  cases i with
  | zero =>
    rw [← cellGate_left]
    exact cellGate_crossesAxis C k M.count_pos
      (left_mem_Icc.mpr (M.node_strictMono (Nat.lt_succ_self 0)).le)
  | succ j =>
    rw [← cellGate_right]
    exact cellGate_crossesAxis C k hi
      (right_mem_Icc.mpr (M.node_strictMono (Nat.lt_succ_self j)).le)

theorem strictMonoOn_nodeGate_contact (k : Fin (n + 1)) :
    StrictMonoOn (fun i => x (nodeGate R k i).contact) (Iic (meshes R n k).count) := by
  simp_rw [nodeGate_contact]
  exact strictMonoOn_nodeContact C k

def cellDisk (k : Fin (n + 1)) (hi : i < (meshes R n k).count) : Disk :=
  (nodeGate R k i).disk ((meshes R n k).radius i) ((meshes R n k).radius_pos C hi)

theorem cellGate_offset (k : Fin (n + 1)) (hi : i < (meshes R n k).count) (θ : ℝ) :
    let M := meshes R n k
    (cellGate R k i θ).offset (M.radius i) = M.offset i θ := by
  intro M
  rw [PlanarGate.offset_eq_mul_d _ (M.radius_pos C hi), cellGate_h]
  rfl

theorem cellGate_disk (k : Fin (n + 1)) (hi : i < (meshes R n k).count) (θ : ℝ) :
    let M := meshes R n k
    (cellGate R k i θ).disk (M.radius i) (M.radius_pos C hi) = cellDisk C k hi := by
  intro M
  suffices h : (cellGate R k i θ).center (M.radius i) =
      (nodeGate R k i).center (M.radius i) by
    unfold cellDisk PlanarGate.disk
    rw [h]
  rw [← cellGate_left, PlanarGate.center, PlanarGate.center, cellGate_offset C k hi,
    cellGate_offset C k hi]
  apply pt_ext <;>
    simp [x, y, cellGate, planarGate, cos_signed (abs_meshSign k), sin_signed (abs_meshSign k),
      frozenGate, onMesh_frozen_eq, FrozenMesh.partialFlow, advance, FrozenMesh.cellFlow]
  · ring
  · unfold meshSign
    ring

theorem cellDisk_eq_exit (k : Fin (n + 1)) (hi : i < (meshes R n k).count) :
    let M := meshes R n k
    cellDisk C k hi = (nodeGate R k (i + 1)).disk (M.radius i) (M.radius_pos C hi) := by
  intro M
  rw [← cellGate_disk C k hi (M.node (i + 1)), cellGate_right]

theorem cellGate_endpoint_mem_circle (k : Fin (n + 1)) (hi : i < (meshes R n k).count)
    (hθ : θ ∈ Icc ((meshes R n k).node i) ((meshes R n k).node (i + 1))) (s : Side) :
    (cellGate R k i θ).endpoint s ∈ (cellDisk C k hi).circle := by
  rw [← cellGate_disk C k hi θ]
  apply PlanarGate.endpoint_mem_circle _ (cellGate_crossesAxis C k hi hθ).1
  rw [cellGate_h]
  exact (meshes R n k).interpolant_lt_radius C hi hθ

end DelaunayStretch.LowerBound
