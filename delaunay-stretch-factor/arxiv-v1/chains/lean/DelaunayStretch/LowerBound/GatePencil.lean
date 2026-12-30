module

public import DelaunayStretch.LowerBound.PlanarGate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

namespace PlanarGate

variable (G : PlanarGate) {a b : ℝ}

theorem offset_lt (hh : 0 < G.h) (ha : G.h < a) : G.offset a < a := by
  apply (sq_lt_sq₀ (G.offset_pos hh ha).le (hh.trans ha).le).mp
  rw [G.offset_sq hh ha]
  exact sub_lt_self _ (pow_pos hh 2)

theorem sub_lt_offset_sub (hh : 0 < G.h) (hb : G.h < b) (hba : b < a) :
    a - b < G.offset a - G.offset b := by
  rw [lt_sub_iff_add_lt]
  apply (sq_lt_sq₀ (add_pos (sub_pos.mpr hba) (G.offset_pos hh hb)).le
    (G.offset_pos hh (hb.trans hba)).le).mp
  linear_combination G.offset_sq hh hb - G.offset_sq hh (hb.trans hba) +
    2 * mul_pos (sub_pos.mpr hba) (sub_pos.mpr (G.offset_lt hh hb))

theorem normalCoord_eq_zero_iff (p : Pt) : G.normalCoord p = 0 ↔ p ∈ range G.line := by
  constructor
  · intro hp
    refine ⟨(y p - y G.mid) * cos G.angle - (x p - x G.mid) * sin G.angle, ?_⟩
    unfold normalCoord at hp
    apply pt_ext
    · rw [G.x_line]
      linear_combination (x p - x G.mid) * sin_sq_add_cos_sq G.angle - cos G.angle * hp
    · rw [G.y_line]
      linear_combination (y p - y G.mid) * sin_sq_add_cos_sq G.angle - sin G.angle * hp
  · rintro ⟨t, rfl⟩
    exact G.normalCoord_line t

theorem circle_inter_line (hh : 0 < G.h) (ha : G.h < a) :
    (G.disk a (hh.trans ha)).circle ∩ range G.line = {G.endpoint upper, G.endpoint lower} := by
  rw [← image_preimage_eq_inter_range, endpoint, endpoint, ← image_pair]
  congr 1
  ext t
  rw [mem_preimage, G.line_mem_circle_iff hh ha, mem_insert_iff, mem_singleton_iff]

structure Pencil (A B : Disk) : Prop where
  crosses : G.CrossesAxis
  width_lt : G.h < B.radius
  decreasing : B.radius < A.radius
  old_center : A.center = G.center A.radius
  new_center : B.center = G.center B.radius

theorem CrossesAxis.pencil {G : PlanarGate} (hc : G.CrossesAxis) (hb : G.h < b) (hba : b < a) :
    G.Pencil (G.disk a (hc.1.trans (hb.trans hba))) (G.disk b (hc.1.trans hb)) :=
  ⟨hc, hb, hba, rfl, rfl⟩

theorem eq_disk_of_center_eq {A : Disk} (h : A.center = G.center A.radius) :
    A = G.disk A.radius A.radius_pos := by
  rw [disk, ← h]

namespace Pencil

variable {G} {A B : Disk} (H : G.Pencil A B)
include H

theorem width_lt_old : G.h < A.radius := H.width_lt.trans H.decreasing

theorem gap_pos : 0 < G.offset A.radius - G.offset B.radius :=
  (sub_pos.mpr H.decreasing).trans (G.sub_lt_offset_sub H.crosses.1 H.width_lt H.decreasing)

theorem displacement : B.center - A.center =
    (G.offset A.radius - G.offset B.radius) • !₂[cos G.angle, sin G.angle] := by
  rw [H.old_center, H.new_center]
  apply pt_ext <;> simp [x, y, center] <;> ring

theorem dist_centers : dist A.center B.center = G.offset A.radius - G.offset B.radius := by
  rw [dist_comm, dist_eq_norm, H.displacement, norm_smul, Real.norm_eq_abs, abs_of_pos H.gap_pos]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, cos_sq_add_sin_sq]

theorem proper_crossing :
    |A.radius - B.radius| < dist A.center B.center ∧
      dist A.center B.center < A.radius + B.radius := by
  rw [abs_of_pos (sub_pos.mpr H.decreasing), H.dist_centers]
  exact ⟨G.sub_lt_offset_sub H.crosses.1 H.width_lt H.decreasing,
    ((sub_lt_self _ (G.offset_pos H.crosses.1 H.width_lt)).trans
      (G.offset_lt H.crosses.1 H.width_lt_old)).trans (lt_add_of_pos_right _ B.radius_pos)⟩

theorem centers : x A.center < x B.center := by
  apply sub_pos.mp
  change 0 < x (B.center - A.center)
  rw [H.displacement]
  exact mul_pos H.gap_pos H.crosses.cos_pos

theorem power_sub (p : Pt) :
    A.power p - B.power p = 2 * (G.offset A.radius - G.offset B.radius) * G.normalCoord p := by
  rw [G.eq_disk_of_center_eq H.old_center, G.eq_disk_of_center_eq H.new_center,
    G.power_eq H.crosses.1 H.width_lt_old, G.power_eq H.crosses.1 H.width_lt]
  dsimp only [disk]
  ring

theorem power_eq_iff (p : Pt) : A.power p = B.power p ↔ p ∈ range G.line := by
  rw [← sub_eq_zero, H.power_sub, mul_eq_zero, or_iff_right (mul_pos two_pos H.gap_pos).ne',
    G.normalCoord_eq_zero_iff]

theorem power_ge_iff (p : Pt) : B.power p ≤ A.power p ↔ 0 ≤ G.normalCoord p := by
  rw [← sub_nonneg, H.power_sub, mul_nonneg_iff_of_pos_left (mul_pos two_pos H.gap_pos)]

theorem power_gt_iff (p : Pt) : B.power p < A.power p ↔ 0 < G.normalCoord p := by
  rw [← sub_pos, H.power_sub, mul_pos_iff_of_pos_left (mul_pos two_pos H.gap_pos)]

theorem power_le_iff (p : Pt) : A.power p ≤ B.power p ↔ G.normalCoord p ≤ 0 := by
  simpa only [not_lt] using not_congr (H.power_gt_iff p)

theorem power_lt_iff (p : Pt) : A.power p < B.power p ↔ G.normalCoord p < 0 := by
  simpa only [not_le] using not_congr (H.power_ge_iff p)

theorem crossing : A.circle ∩ B.circle = {G.endpoint upper, G.endpoint lower} := by
  calc
    A.circle ∩ B.circle = A.circle ∩ range G.line := by
      ext p
      rw [mem_inter_iff, mem_inter_iff, ← H.power_eq_iff, ← B.power_eq_zero_iff]
      exact and_congr_right fun hp => by rw [(A.power_eq_zero_iff p).mpr hp, eq_comm]
    _ = _ := by
      rw [G.eq_disk_of_center_eq H.old_center]
      exact G.circle_inter_line H.crosses.1 H.width_lt_old

theorem outgoing_cap : A.circle ∩ B.closedDisk = A.circle ∩ {p | 0 ≤ G.normalCoord p} := by
  ext p
  simp only [mem_inter_iff, ← B.power_nonpos_iff, mem_ofPred_eq]
  refine and_congr_right fun hp => ?_
  simpa only [(A.power_eq_zero_iff p).mpr hp] using H.power_ge_iff p

theorem outgoing_open_cap : A.circle ∩ B.openDisk = A.circle ∩ {p | 0 < G.normalCoord p} := by
  ext p
  simp only [mem_inter_iff, ← B.power_neg_iff, mem_ofPred_eq]
  refine and_congr_right fun hp => ?_
  simpa only [(A.power_eq_zero_iff p).mpr hp] using H.power_gt_iff p

theorem incoming_cap : B.circle ∩ A.closedDisk = B.circle ∩ {p | G.normalCoord p ≤ 0} := by
  ext p
  simp only [mem_inter_iff, ← A.power_nonpos_iff, mem_ofPred_eq]
  refine and_congr_right fun hp => ?_
  simpa only [(B.power_eq_zero_iff p).mpr hp] using H.power_le_iff p

theorem incoming_open_cap : B.circle ∩ A.openDisk = B.circle ∩ {p | G.normalCoord p < 0} := by
  ext p
  simp only [mem_inter_iff, ← A.power_neg_iff, mem_ofPred_eq]
  refine and_congr_right fun hp => ?_
  simpa only [(B.power_eq_zero_iff p).mpr hp] using H.power_lt_iff p

end Pencil
end PlanarGate

variable (R : ODERootData) {n i j k : ℕ}

def restartGate (k : Fin (n + 1)) : PlanarGate :=
  planarGate R ((-1) ^ k.val) (restart R FrozenMesh.frozenEnd k) R.q

theorem prefix_end_gate (n : ℕ) :
    nodeGate R (n := n) 0 (prefixMesh R n).count = restartGate R (n := n) 0 := by
  simp only [nodeGate, meshes, Fin.cases_zero, FrozenMesh.node_count, restartGate, restart_zero]
  rfl

theorem cycle_start_gate (j : Fin n) :
    nodeGate R j.succ 0 = restartGate R j.castSucc := by
  simp [nodeGate, meshes, meshSign, FrozenMesh.nodeFlow, cycleMesh, FrozenMesh.width,
    restartGate, planarGate, advance, (restart_widths R j.castSucc).1]

theorem nodeGate_at_break (hn : 0 < n) :
    nodeGate R (n := n) 0 (prefixMesh R n).count = nodeGate R (Fin.succ ⟨0, hn⟩) 0 :=
  (prefix_end_gate R n).trans (cycle_start_gate R ⟨0, hn⟩).symm

variable {R} (C : LowerNumericCertificate R)
include C

theorem nodeGate_lt_radius (k : Fin (n + 1)) (hi : i < (meshes R n k).count) :
    (nodeGate R k i).h < (meshes R n k).radius i := by
  let M := meshes R n k
  rw [nodeGate_h, ← M.interpolant_left i]
  exact M.interpolant_lt_radius C hi
    (left_mem_Icc.mpr (M.node_strictMono (Nat.lt_succ_self _)).le)

theorem cellDisk_pencil_of_eq (k l : Fin (n + 1)) (hi : i < (meshes R n k).count)
    (hj : j < (meshes R n l).count) (hg : nodeGate R k (i + 1) = nodeGate R l j)
    (hr : (meshes R n l).radius j < (meshes R n k).radius i) :
    (nodeGate R l j).Pencil (cellDisk C k hi) (cellDisk C l hj) := by
  rw [cellDisk_eq_exit C k hi, hg]
  exact (nodeGate_crossesAxis C l hj.le).pencil (nodeGate_lt_radius C l hj) hr

theorem cellDisk_pencil (k : Fin (n + 1)) (hi : i + 1 < (meshes R n k).count) :
    (nodeGate R k (i + 1)).Pencil (cellDisk C k (Nat.lt_of_succ_lt hi)) (cellDisk C k hi) :=
  cellDisk_pencil_of_eq C k k (Nat.lt_of_succ_lt hi) hi rfl
    ((meshes R n k).radius_lt C (Nat.lt_succ_self i) hi)

theorem radius_lt_at_break (hn : 0 < n) (hi : i < (prefixMesh R n).count)
    (hk : k < (cycleMesh R ⟨0, hn⟩).count) :
    (cycleMesh R ⟨0, hn⟩).radius k < (prefixMesh R n).radius i := by
  refine ((cycleMesh R ⟨0, hn⟩).radius_bounds C hk).2.trans ?_
  have he : railRadius R.sigma R.q (R.cycleWidth 0) R.q =
      railRadius R.sigma (-R.D) R.D R.q := by
    rw [railRadius, railWidth_start, R.cycleWidth_zero]
    rfl
  exact he.trans_lt ((prefixMesh R n).radius_bounds C hi).1

theorem cellDisk_pencil_at_break (hn : 0 < n) :
    let P := prefixMesh R n
    let j : Fin n := ⟨0, hn⟩
    (nodeGate R j.succ 0).Pencil (cellDisk C (n := n) 0 (Nat.sub_one_lt P.count_pos.ne'))
      (cellDisk C j.succ (cycleMesh R j).count_pos) := by
  intro P j
  have hi := Nat.sub_one_lt P.count_pos.ne'
  have hj := (cycleMesh R j).count_pos
  refine cellDisk_pencil_of_eq C 0 j.succ hi hj ?_ (radius_lt_at_break C hn hi hj)
  rw [Nat.sub_add_cancel P.count_pos]
  exact nodeGate_at_break R hn

end DelaunayStretch.LowerBound
