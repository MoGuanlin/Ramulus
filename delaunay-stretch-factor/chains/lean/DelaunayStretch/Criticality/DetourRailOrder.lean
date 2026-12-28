module

public import DelaunayStretch.Criticality.DetourAxis

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side Set

namespace Disk

@[simp] theorem mem_closedDisk_map (O : Disk) (e : Pt ≃ᵃⁱ[ℝ] Pt) (p : Pt) :
    e p ∈ (O.map e).closedDisk ↔ p ∈ O.closedDisk := by
  rw [← power_nonpos_iff, power_map, power_nonpos_iff]

theorem arcPos_le_of_entering_gate (O Q : Disk) (t : Side) {c a p : Pt}
    (hx : x Q.center < x O.center) (hy : y c = 0) (hc : c ∈ O.openDisk)
    (he : Q.power c = O.power c)
    (ha : ∀ q ∈ O.circle ∩ Q.circle, 0 ≤ t.height q → q = a)
    (hp : p ∈ O.circle) (ht : 0 ≤ t.height p) (hpQ : 0 ≤ Q.power p) :
    O.arcPos t a ≤ O.arcPos t p := by
  obtain ⟨hl, hr⟩ := (O.mem_openDisk_on_axis_iff hy).mp hc
  have h := O.axialLeft_lt_axialRight_iff.mp (hl.trans hr)
  obtain ⟨hz, hleft⟩ := (O.axis_ends t h hy hc).1
  have hd := Q.powerDiff_sub_of_y_eq O (hz.trans hy.symm)
  rw [powerDiff_apply, powerDiff_apply, he, sub_self, sub_zero,
    (O.power_eq_zero_iff _).mpr (O.arcPoint_mem_circle t _), sub_zero] at hd
  have hneg := hd.trans_lt (mul_neg_of_pos_of_neg (mul_pos zero_lt_two (sub_pos.mpr hx))
    (sub_neg.mpr hleft))
  have hm := (O.arcPos_mem_iff t h hp).mpr ht
  have hcross := O.arcPos_mem_of_power t h ha (left_mem_Icc.mpr (hm.1.trans hm.2))
    hneg.le hp ht hpQ
  rw [uIcc_of_le hm.1] at hcross
  exact hcross.2

end Disk

namespace DiskChain

variable {n m : ℕ}

theorem exit_power_nonneg (C : DiskChain n) (j : Fin n) (t : Side) :
    0 ≤ (C.disk j.castSucc).power (C.pos (tag j.succ.succ t)) := by
  have h := C.power_sub_eq_gateOffset j (C.pos (tag j.succ.succ t))
  rw [((C.disk j.succ).power_eq_zero_iff _).mpr (C.exit_on j.succ t), sub_zero] at h
  rw [h]
  exact mul_nonneg (mul_pos zero_lt_two (C.center_dist_pos j)).le
    (C.next_gate_halfPlane j (C.tag_mem_G _ t)).1

namespace DetourBlock

variable {C : DiskChain n} {z : Fin (n + 2) → Pt} {k : Fin n} {s : Side}
  (B : C.DetourBlock z m) (h : C.IsDetourMinimizer k s z)
  (hne : B.visit 0 ≠ B.visit (Fin.last (m + 1)))

def originalSide (i : Fin (m + 2)) (t : Side) : Side :=
  Fin.cases B.first_cut.choose (Fin.lastCases B.last_cut.choose (fun _ => t)) i

@[simp] theorem originalSide_zero (t : Side) : B.originalSide 0 t = B.first_cut.choose := rfl

@[simp] theorem originalSide_gate (j : Fin m) (t : Side) :
    B.originalSide j.castSucc.succ t = t := by
  simp [originalSide]

@[simp] theorem originalSide_last (t : Side) :
    B.originalSide (Fin.last (m + 1)) t = B.last_cut.choose := by
  change B.originalSide (Fin.last m).succ t = _
  rw [originalSide, Fin.cases_succ, Fin.lastCases_last]

theorem level_gate (j : Fin m) : B.level j.castSucc.succ = (B.gateIdx j).castSucc.succ := rfl

theorem alignedPos_tag (i : Fin (m + 2)) (t : Side) :
    B.alignedPos h hne (tag i t) =
      B.align h hne (C.pos (tag (B.level i) (B.originalSide i t))) := by
  cases i using Fin.cases with
  | zero =>
    rw [tag_zero, B.originalSide_zero, ← B.first_cut.choose_spec]
    rfl
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last, B.originalSide_last, ← B.last_cut.choose_spec]
      rfl
    | cast j =>
      rw [tag_gate, B.originalSide_gate, B.level_gate, tag_gate]
      rfl

theorem aligned_exit_on (i : Fin (m + 1)) (t : Side) :
    B.alignedPos h hne (tag i.succ t) ∈ (B.alignedDisk h hne i).circle := by
  rw [B.alignedPos_tag, B.level_succ, alignedDisk, Disk.mem_circle_map]
  exact C.exit_on _ _

theorem aligned_exit_power_nonneg (j : Fin m) (t : Side) :
    0 ≤ (B.alignedDisk h hne j.castSucc).power (B.alignedPos h hne (tag j.succ.succ t)) := by
  rw [B.alignedPos_tag, B.level_succ, B.diskIdx_succ, alignedDisk, B.diskIdx_castSucc,
    Disk.power_map]
  exact C.exit_power_nonneg _ _

theorem aligned_power_eq_at_contact (j : Fin m) :
    (B.alignedDisk h hne j.castSucc).power (B.alignedContact h hne j.castSucc.succ) =
      (B.alignedDisk h hne j.succ).power (B.alignedContact h hne j.castSucc.succ) := by
  simp only [alignedDisk, alignedContact, B.diskIdx_castSucc, B.diskIdx_succ, Disk.power_map]
  exact C.power_eq_of_mem_gate (B.gateIdx j) (h.mem.1 (B.level j.castSucc.succ))

theorem aligned_contact_bounds (i : Fin (m + 1)) :
    (B.alignedDisk h hne i).axialLeft ≤ x (B.alignedContact h hne i.castSucc) ∧
    x (B.alignedContact h hne i.castSucc) < x (B.alignedContact h hne i.succ) ∧
    x (B.alignedContact h hne i.succ) ≤ (B.alignedDisk h hne i).axialRight := by
  have hl : B.alignedContact h hne i.castSucc ∈ (B.alignedDisk h hne i).closedDisk := by
    rw [alignedContact, alignedDisk, Disk.mem_closedDisk_map]
    exact C.entrance_gate_subset_closedDisk (B.diskIdx i) (h.mem.1 (B.level i.castSucc))
  have hr : B.alignedContact h hne i.succ ∈ (B.alignedDisk h hne i).closedDisk := by
    rw [alignedContact, alignedDisk, Disk.mem_closedDisk_map]
    exact C.exit_gate_subset_closedDisk (B.diskIdx i) (h.mem.1 (B.level i.succ))
  exact ⟨(((B.alignedDisk h hne i).mem_closedDisk_on_axis_iff (B.aligned_axis h hne _)).mp hl).2.1,
    B.aligned_contacts h hne i.castSucc_lt_succ,
    (((B.alignedDisk h hne i).mem_closedDisk_on_axis_iff (B.aligned_axis h hne _)).mp hr).2.2⟩

theorem aligned_abs_y_center_lt_radius (i : Fin (m + 1)) :
    |y (B.alignedDisk h hne i).center| < (B.alignedDisk h hne i).radius := by
  obtain ⟨hl, hc, hr⟩ := B.aligned_contact_bounds h hne i
  exact (B.alignedDisk h hne i).axialLeft_lt_axialRight_iff.mp (hl.trans_lt (hc.trans_le hr))

theorem aligned_source_arcPos (t : Side) :
    (B.alignedDisk h hne 0).arcPos t (B.alignedPos h hne .source) =
      -(B.alignedDisk h hne 0).arcHalfAngle t := by
  let O := B.alignedDisk h hne 0
  obtain ⟨_, hc, hr⟩ := B.aligned_contact_bounds h hne 0
  have hO := B.aligned_abs_y_center_lt_radius h hne 0
  have hy : y (B.alignedPos h hne .source) = 0 := B.aligned_axis h hne 0
  have hx := (O.mem_circle_on_axis_iff hO.le hy).mp (B.aligned_source_on h hne)
  have he := hx.resolve_right (hc.trans_le hr).ne
  exact O.arcPos_left t (B.aligned_source_on h hne) hy
    (he.trans_lt (O.center_mem_axialInterval hO).1)

theorem aligned_tag_height_nonneg (i : Fin (m + 2)) (t : Side) :
    0 ≤ t.height (B.alignedPos h hne (tag i t)) := by
  cases i using Fin.cases with
  | zero => exact ((t.height_eq_zero_iff _).mpr (B.aligned_axis h hne 0)).ge
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last, ← B.aligned_finish]
      exact ((t.height_eq_zero_iff _).mpr (B.aligned_axis h hne _)).ge
    | cast j =>
      rw [tag_gate]
      cases t
      · exact (B.aligned_straddle h hne j).1.le
      · exact neg_nonneg.mpr (B.aligned_straddle h hne j).2.le

theorem aligned_eq_gate_of_height (j : Fin m) (t : Side) (q : Pt)
    (hq : q ∈ (B.alignedDisk h hne j.castSucc).circle ∩ (B.alignedDisk h hne j.succ).circle)
    (ht : 0 ≤ t.height q) : q = B.alignedPos h hne (.gate j t) := by
  rw [B.aligned_crossing, mem_insert_iff, mem_singleton_iff] at hq
  obtain ⟨ha, hb⟩ := B.aligned_straddle h hne j
  cases t
  · exact hq.resolve_right fun he =>
      hb.not_ge (he ▸ ht : 0 ≤ y (B.alignedPos h hne (.gate j lower)))
  · exact hq.resolve_left fun he => ha.not_ge (he ▸ neg_nonneg.mp ht)

theorem aligned_rail_order (i : Fin (m + 1)) (t : Side) :
    (B.alignedDisk h hne i).arcPos t (B.alignedPos h hne (tag i.castSucc t)) ≤
      (B.alignedDisk h hne i).arcPos t (B.alignedPos h hne (tag i.succ t)) := by
  have hp := B.aligned_exit_on h hne i t
  have ht := B.aligned_tag_height_nonneg h hne i.succ t
  cases i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, tag_zero, B.aligned_source_arcPos]
    have hO := B.aligned_abs_y_center_lt_radius h hne 0
    exact (((B.alignedDisk h hne 0).arcPos_mem_iff t hO hp).mpr ht).1
  | succ j =>
    rw [Fin.castSucc_succ, tag_gate]
    exact (B.alignedDisk h hne j.succ).arcPos_le_of_entering_gate
      (B.alignedDisk h hne j.castSucc) t (B.aligned_centers h hne j.castSucc_lt_succ)
      (B.aligned_axis h hne j.castSucc.succ) (B.aligned_contact_interior h hne j).2
      (B.aligned_power_eq_at_contact h hne j)
      (fun q hq => B.aligned_eq_gate_of_height h hne j t q ⟨hq.2, hq.1⟩)
      hp ht (B.aligned_exit_power_nonneg h hne j t)

def chain : DiskChain m where
  disk := B.alignedDisk h hne
  pos := B.alignedPos h hne
  contact := B.alignedContact h hne
  start := B.aligned_start h hne
  finish := B.aligned_finish h hne
  axis := B.aligned_axis h hne
  source_on := B.aligned_source_on h hne
  sink_on := B.aligned_sink_on h hne
  crossing := B.aligned_crossing h hne
  straddle := B.aligned_straddle h hne
  contact_mem := B.aligned_contact_mem h hne
  centers := B.aligned_centers h hne
  contacts := B.aligned_contacts h hne
  ordered := B.aligned_rail_order h hne

@[simp] theorem chain_disk : (B.chain h hne).disk = B.alignedDisk h hne := rfl
@[simp] theorem chain_pos : (B.chain h hne).pos = B.alignedPos h hne := rfl
@[simp] theorem chain_contact : (B.chain h hne).contact = B.alignedContact h hne := rfl

@[simp] theorem chain_L :
    (B.chain h hne).L = dist (B.visit 0) (B.visit (Fin.last (m + 1))) :=
  (B.align h hne).dist_map _ _

@[simp] theorem chain_g (j : Fin m) :
    (B.chain h hne).g j.castSucc.succ = C.g (B.gateIdx j).castSucc.succ := by
  simp only [g, tag_gate, B.chain_pos, alignedPos, AffineIsometryEquiv.dist_map]

theorem chain_rail_eq_zero_iff (i : Fin (m + 1)) (t : Side) :
    (B.chain h hne).rail i t = 0 ↔
      B.originalSide i.castSucc t = B.originalSide i.succ t ∧
      C.rail (B.diskIdx i) (B.originalSide i.castSucc t) = 0 := by
  rw [rail_eq_zero_iff, B.chain_pos, B.alignedPos_tag, B.alignedPos_tag,
    (B.align h hne).injective.eq_iff, B.level_castSucc, B.level_succ]
  refine ⟨C.side_eq_and_rail_eq_zero (B.diskIdx i), fun ⟨he, hz⟩ => ?_⟩
  rw [← he]
  exact (C.rail_eq_zero_iff _ _).mp hz

end DetourBlock
end DiskChain
end DelaunayStretch
