module

public import DelaunayStretch.LowerBound.FrozenSpan
public import DelaunayStretch.LowerBound.GateCaps
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

variable (R : ODERootData) {n i : ℕ}

section Gates

variable (j : Fin n)

def switchGate : PlanarGate := nodeGate R j.succ (cycleMesh R j).count

theorem switchGate_eq :
    switchGate R j = planarGate R ((-1) ^ j.val) (switchInput R j) R.p := by
  simp only [switchGate, nodeGate, meshes, Fin.cases_succ, FrozenMesh.node_count]
  rfl

theorem restartGate_succ_eq :
    restartGate R j.succ =
      planarGate R ((-1) ^ j.val) (advance j (switchInput R j) (switchFlow R j)) (-R.q) := by
  simp [restartGate, restart_succ, switchInput, planarGate, pow_succ]

theorem restartGate_h (k : Fin (n + 1)) : (restartGate R k).h = R.cycleWidth k :=
  (restart_widths R k).1

theorem switchGate_h : (switchGate R j).h = switchRadius R j * R.s := by
  rw [switchGate_eq]
  exact (switch_widths R j).1

theorem restartGate_succ_h : (restartGate R j.succ).h = switchRadius R j * R.t := by
  rw [restartGate_h, Fin.val_succ, switch_output_eq]

theorem switchRadius_pos (k : ℕ) : 0 < switchRadius R k :=
  div_pos (railWidth_pos _ _ _ (R.cycleWidth_pos k)) R.s_mem.1

theorem switchGate_width : (switchGate R j).h ∈ Ioo 0 (switchRadius R j) := by
  rw [switchGate_h]
  exact ⟨mul_pos (switchRadius_pos R j) R.s_mem.1,
    mul_lt_of_lt_one_right (switchRadius_pos R j) R.s_mem.2⟩

theorem restartGate_succ_width : (restartGate R j.succ).h ∈ Ioo 0 (switchRadius R j) := by
  rw [restartGate_succ_h]
  exact ⟨mul_pos (switchRadius_pos R j) R.t_mem.1,
    mul_lt_of_lt_one_right (switchRadius_pos R j) R.t_mem.2⟩

def switchDisk : Disk := (switchGate R j).disk (switchRadius R j) (switchRadius_pos R j)

theorem switchDisk_eq_exit :
    switchDisk R j = (restartGate R j.succ).disk (switchRadius R j) (switchRadius_pos R j) := by
  have hr := switchRadius_pos R j
  have he : |(-1 : ℝ) ^ j.val| = 1 := abs_neg_one_pow _
  suffices h : (switchGate R j).center (switchRadius R j) =
      (restartGate R j.succ).center (switchRadius R j) by
    rw [switchDisk, PlanarGate.disk, PlanarGate.disk, h]
  rw [PlanarGate.center, PlanarGate.center, PlanarGate.offset_eq_mul_d _ hr,
    PlanarGate.offset_eq_mul_d _ hr, switchGate_h, restartGate_succ_h,
    mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_left₀ _ hr.ne',
    switchGate_eq, restartGate_succ_eq]
  apply pt_ext <;>
    simp [x, y, planarGate, advance, switchFlow, cos_signed he, sin_signed he] <;> ring

end Gates

section Joints

variable {R} (C : LowerNumericCertificate R) (j : Fin n)
include C

theorem restartGate_crossesAxis (k : Fin (n + 1)) : (restartGate R k).CrossesAxis :=
  planarGate_crossesAxis R (abs_neg_one_pow _) ((R.cycleWidth_pos k).trans_eq
    (restart_widths R k).1.symm) (restart_query_crossing C k)

theorem switchGate_crossesAxis : (switchGate R j).CrossesAxis :=
  nodeGate_crossesAxis C j.succ (le_refl (cycleMesh R j).count)

theorem switchDisk_contact_lt :
    x (switchGate R j).contact < x (restartGate R j.succ).contact := by
  rw [switchGate_eq, restartGate, planarGate_contact, planarGate_contact]
  exact switch_input_lt_restart C j

theorem switch_lt_cell (hi : i < (cycleMesh R j).count) :
    switchRadius R j < (cycleMesh R j).radius i :=
  (C.switch_flow_radii R.q (R.cycleWidth_pos j)).1.trans
    ((cycleMesh R j).radius_bounds C hi).1

theorem cell_lt_previous_switch (j : ℕ) (hj : j + 1 < n)
    (hi : i < (cycleMesh R ⟨j + 1, hj⟩).count) :
    (cycleMesh R ⟨j + 1, hj⟩).radius i < switchRadius R j := by
  have h := (C.switch_flow_radii R.q (R.cycleWidth_pos j)).2
  rw [switch_output] at h
  exact ((cycleMesh R ⟨j + 1, hj⟩).radius_bounds C hi).2.trans h

theorem switchDisk_pencil_in :
    let M := meshes R n j.succ
    (switchGate R j).Pencil (cellDisk C j.succ (Nat.sub_one_lt M.count_pos.ne'))
      (switchDisk R j) := by
  intro M
  have hi := Nat.sub_one_lt M.count_pos.ne'
  rw [cellDisk_eq_exit C j.succ hi, Nat.sub_add_cancel M.count_pos]
  exact (switchGate_crossesAxis C j).pencil (switchGate_width R j).2 (switch_lt_cell C j hi)

theorem switchDisk_pencil_out (hj : j.val + 1 < n) :
    let k : Fin n := ⟨j.val + 1, hj⟩
    (restartGate R j.succ).Pencil (switchDisk R j)
      (cellDisk C k.succ (cycleMesh R k).count_pos) := by
  intro k
  have hi := (cycleMesh R k).count_pos
  have hg : nodeGate R k.succ 0 = restartGate R j.succ := cycle_start_gate R k
  rw [switchDisk_eq_exit, ← hg]
  exact (nodeGate_crossesAxis C k.succ hi.le).pencil (nodeGate_lt_radius C k.succ hi)
    (cell_lt_previous_switch C j hj hi)

theorem switchDisk_chords :
    (switchGate R j).IsChord (switchDisk R j) ∧
    (restartGate R j.succ).IsChord (switchDisk R j) := by
  refine ⟨(switchGate_crossesAxis C j).isChord (switchGate_width R j).2, ?_⟩
  rw [switchDisk_eq_exit]
  exact (restartGate_crossesAxis C j.succ).isChord (restartGate_succ_width R j).2

end Joints

section Rails

variable (j : Fin n)

def switchRailArc (s : Side) : RailArc :=
  if sideSign s = (-1) ^ j.val then
    ⟨railShortAngle (-R.q) R.t, railShortAngle (-R.q) R.t⟩
  else R.switchArc

theorem switchRailArc_angles (s : Side) :
    let A := switchRailArc R j s
    let r := switchRadius R j
    railAngle s (switchGate R j).angle ((switchGate R j).h / r) = A.start ∧
    railAngle s (restartGate R j.succ).angle ((restartGate R j.succ).h / r) = A.finish := by
  have hr := (switchRadius_pos R j).ne'
  dsimp only
  rw [switchGate_h, restartGate_succ_h, mul_div_cancel_left₀ _ hr, mul_div_cancel_left₀ _ hr,
    switchGate_eq, restartGate_succ_eq]
  simp only [planarGate, railAngle_signed (abs_neg_one_pow _), switchRailArc, R.switch_short_eq]
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨R.switch_endpoints.1.symm, R.switch_endpoints.2.symm⟩

theorem switchRailArc_positions (s : Side) :
    let A := switchRailArc R j s
    π / 2 - A.start ∈ Ioc (-π) π ∧ π / 2 - A.finish ∈ Ioc (-π) π := by
  dsimp only [switchRailArc]
  split
  · simp only [railShortAngle, and_self, mem_Ioc]
    obtain ⟨hl, hu⟩ := R.arcsin_t_mem
    constructor <;> linarith only [hl, hu, R.q_rail_bounds.1, R.q_rail_bounds.2, pi_gt_three]
  · obtain ⟨hs, ht⟩ := R.switch_angles
    constructor <;> constructor <;> linarith only [hs.1, hs.2, ht.1, ht.2, pi_gt_three]

theorem switchDisk_arcPos (s : Side) :
    let O := switchDisk R j
    let A := switchRailArc R j s
    O.arcPos s ((switchGate R j).endpoint s) = π / 2 - A.start ∧
    O.arcPos s ((restartGate R j.succ).endpoint s) = π / 2 - A.finish := by
  obtain ⟨ha, hb⟩ := switchRailArc_angles R j s
  obtain ⟨hl, hu⟩ := switchRailArc_positions R j s
  constructor
  · rw [← ha] at hl ⊢
    obtain ⟨hh, hr⟩ := switchGate_width R j
    exact (switchGate R j).arcPos_endpoint hh hr s hl
  · rw [← hb] at hu ⊢
    rw [switchDisk_eq_exit]
    obtain ⟨hh, hr⟩ := restartGate_succ_width R j
    exact (restartGate R j.succ).arcPos_endpoint hh hr s hu

theorem switchDisk_gateArc (s : Side) :
    let O := switchDisk R j
    let A := switchRailArc R j s
    gateArc O (switchGate R j) (restartGate R j.succ) s =
      (fun a => O.arcPoint s (π / 2 - a)) '' Icc A.finish A.start := by
  intro O A
  obtain ⟨ha, hb⟩ := switchDisk_arcPos R j s
  rw [gateArc, ha, hb]
  ext p
  constructor
  · rintro ⟨t, ⟨hl, hu⟩, rfl⟩
    exact ⟨π / 2 - t, ⟨le_sub_comm.mp hu, sub_le_comm.mp hl⟩,
      congrArg (O.arcPoint s) (sub_sub_cancel _ _)⟩
  · rintro ⟨a, ⟨hl, hu⟩, rfl⟩
    exact ⟨π / 2 - a, ⟨sub_le_sub_left hu _, sub_le_sub_left hl _⟩, rfl⟩

theorem switchDisk_arcPos_sub (s : Side) :
    let O := switchDisk R j
    O.arcPos s ((restartGate R j.succ).endpoint s) - O.arcPos s ((switchGate R j).endpoint s) =
      if sideSign s = (-1) ^ j.val then 0 else 2 * (R.s + R.t) := by
  obtain ⟨ha, hb⟩ := switchDisk_arcPos R j s
  dsimp only
  rw [ha, hb, sub_sub_sub_cancel_left, switchRailArc]
  split
  · exact sub_self _
  · exact R.switch_span

theorem switchDisk_ordered (s : Side) :
    let O := switchDisk R j
    O.arcPos s ((switchGate R j).endpoint s) ≤ O.arcPos s ((restartGate R j.succ).endpoint s) := by
  rw [← sub_nonneg, switchDisk_arcPos_sub]
  split
  · exact le_rfl
  · exact (mul_pos two_pos (add_pos R.s_mem.1 R.t_mem.1)).le

theorem switchDisk_rail (s : Side) :
    gateRail (switchDisk R j) (switchGate R j) (restartGate R j.succ) s =
      if sideSign s = (-1) ^ j.val then 0 else 2 * switchRadius R j * (R.s + R.t) := by
  rw [gateRail, switchDisk_arcPos_sub, show (switchDisk R j).radius = switchRadius R j from rfl]
  split <;> ring

theorem switchDisk_rail_balance :
    let w := gateRail (switchDisk R j) (switchGate R j) (restartGate R j.succ)
    (w upper + w lower) / 2 = (switchFlow R j).H ∧
      w upper - w lower = 2 * ((-1) ^ j.succ.val * (restartGate R j.succ).h -
        (-1) ^ j.val * (switchGate R j).h) := by
  simp only [switchDisk_rail, switchGate_h, restartGate_succ_h, Fin.val_succ, pow_succ,
    switchFlow, R.arcsin_sub, sideSign]
  have he : |(-1 : ℝ) ^ j.val| = 1 := abs_neg_one_pow _
  rcases eq_or_eq_neg_of_abs_eq he with h | h <;> norm_num [h] <;> constructor <;> ring

end Rails

def shortSide (k : ℕ) : Side := if Even k then upper else lower

theorem sideSign_eq_iff (s : Side) (k : ℕ) :
    sideSign s = (-1) ^ k ↔ s = shortSide k := by
  rw [neg_one_pow_eq_ite, shortSide]
  split <;> cases s <;> norm_num [sideSign]

theorem shortSide_succ_ne (k : ℕ) : shortSide (k + 1) ≠ shortSide k := by
  by_cases h : Even k <;> simp [shortSide, Nat.even_add_one, h]

theorem switchRailArc_long (j : Fin n) :
    switchRailArc R j (shortSide (j.val + 1)) = R.switchArc :=
  ite_eq_right (mt (sideSign_eq_iff _ _).mp (shortSide_succ_ne j))

theorem iUnion_shortSide (k : ℕ) (f : Side → Set Pt) :
    (⋃ s, f s) = f (shortSide k) ∪ f (shortSide (k + 1)) := by
  refine Subset.antisymm (iUnion_subset fun s => ?_)
    (union_subset (subset_iUnion _ _) (subset_iUnion _ _))
  have hs : s = shortSide k ∨ s = shortSide (k + 1) := by
    cases s <;> by_cases h : Even k <;> simp [shortSide, Nat.even_add_one, h]
  rcases hs with rfl | rfl
  · exact subset_union_left
  · exact subset_union_right

variable {R} (C : LowerNumericCertificate R) (j : Fin n)
include C

theorem switchDisk_endpoint_eq_iff (s : Side) :
    (switchGate R j).endpoint s = (restartGate R j.succ).endpoint s ↔ s = shortSide j := by
  obtain ⟨ha, hb⟩ := switchDisk_chords C j
  rw [eq_comm, ← ((switchDisk R j).arcPos_injOn s).eq_iff (hb.on_circle s) (ha.on_circle s),
    ← sub_eq_zero, switchDisk_arcPos_sub, ← sideSign_eq_iff]
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (mul_pos two_pos (add_pos R.s_mem.1 R.t_mem.1)).ne' ‹_›

theorem switchDisk_long_x :
    let s := shortSide (j.val + 1)
    let p := (switchGate R j).endpoint s
    let q := (restartGate R j.succ).endpoint s
    x q - x p = switchRadius R j * R.switchArc.xAdvance ∧ x p < x q := by
  intro s p q
  obtain ⟨ha, hb⟩ := switchDisk_chords C j
  obtain ⟨hl, hu⟩ := switchDisk_arcPos R j s
  have hx : x q - x p = switchRadius R j * R.switchArc.xAdvance := by
    dsimp only [p, q]
    rw [← Disk.arcPoint_arcPos _ s (hb.on_circle s), ← Disk.arcPoint_arcPos _ s (ha.on_circle s),
      hl, hu, switchRailArc_long, Disk.x_arcPoint, Disk.x_arcPoint, sin_pi_div_two_sub,
      sin_pi_div_two_sub, add_sub_add_left_eq_sub, ← mul_sub]
    rfl
  exact ⟨hx, sub_pos.mp ((mul_pos (switchRadius_pos R j) R.switch_arc_bounds.2).trans_eq hx.symm)⟩

end DelaunayStretch.LowerBound
