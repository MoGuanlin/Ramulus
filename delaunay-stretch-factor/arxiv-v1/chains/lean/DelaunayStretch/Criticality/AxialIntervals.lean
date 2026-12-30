module

public import DelaunayStretch.Transfer.OneDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side Set
open scoped InnerProductSpace

namespace Disk

variable (O : Disk) {p : Pt}

def axialLeft : ℝ := x O.center - Real.sqrt (O.radius ^ 2 - y O.center ^ 2)

def axialRight : ℝ := x O.center + Real.sqrt (O.radius ^ 2 - y O.center ^ 2)

theorem power_on_axis (hy : y p = 0) :
    O.power p = (x p - x O.center) ^ 2 - (O.radius ^ 2 - y O.center ^ 2) := by
  rw [power, dist_sq_coordinates, hy]
  ring

theorem mem_openDisk_on_axis_iff (hy : y p = 0) :
    p ∈ O.openDisk ↔ x p ∈ Ioo O.axialLeft O.axialRight := by
  rw [← power_neg_iff, O.power_on_axis hy, sub_neg, Real.sq_lt,
    lt_sub_iff_add_lt', sub_lt_iff_lt_add', ← sub_eq_add_neg, mem_Ioo, axialLeft, axialRight]

theorem mem_closedDisk_on_axis_iff (hy : y p = 0) :
    p ∈ O.closedDisk ↔ |y O.center| ≤ O.radius ∧ x p ∈ Icc O.axialLeft O.axialRight := by
  rw [← power_nonpos_iff, O.power_on_axis hy, sub_nonpos]
  have h : |y O.center| ≤ O.radius ↔ 0 ≤ O.radius ^ 2 - y O.center ^ 2 := by
    rw [sub_nonneg, sq_le_sq, abs_of_pos O.radius_pos]
  rw [h]
  constructor
  · intro hp
    have hr := (sq_nonneg _).trans hp
    refine ⟨hr, ?_⟩
    rwa [Real.sq_le hr, le_sub_iff_add_le', sub_le_iff_le_add', ← sub_eq_add_neg] at hp
  · rintro ⟨hr, hp⟩
    rwa [Real.sq_le hr, le_sub_iff_add_le', sub_le_iff_le_add', ← sub_eq_add_neg]

theorem mem_circle_on_axis_iff (h : |y O.center| ≤ O.radius) (hy : y p = 0) :
    p ∈ O.circle ↔ x p = O.axialLeft ∨ x p = O.axialRight := by
  have hr := sub_nonneg.mpr (sq_le_sq.mpr (h.trans (le_abs_self _)))
  rw [← power_eq_zero_iff, O.power_on_axis hy, sub_eq_zero, ← Real.sq_sqrt hr,
    sq_eq_sq_iff_eq_or_eq_neg, or_comm, sub_eq_iff_eq_add', sub_eq_iff_eq_add',
    ← sub_eq_add_neg, axialLeft, axialRight]

theorem axialLeft_lt_axialRight_iff : O.axialLeft < O.axialRight ↔ |y O.center| < O.radius := by
  have hr : 0 < Real.sqrt (O.radius ^ 2 - y O.center ^ 2) ↔ |y O.center| < O.radius := by
    rw [Real.sqrt_pos, sub_pos, sq_lt_sq, abs_of_pos O.radius_pos]
  rw [← hr, axialLeft, axialRight]
  constructor <;> intro h <;> linarith only [h]

theorem center_mem_axialInterval (h : |y O.center| < O.radius) :
    x O.center ∈ Ioo O.axialLeft O.axialRight := by
  have hr := Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq.mpr (h.trans_le (le_abs_self _))))
  exact ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩

theorem center_coordinates (h : |y O.center| ≤ O.radius) :
    x O.center = (O.axialLeft + O.axialRight) / 2 ∧
    y O.center ^ 2 = O.radius ^ 2 - (O.axialRight - O.axialLeft) ^ 2 / 4 := by
  have hr := sub_nonneg.mpr (sq_le_sq.mpr (h.trans (le_abs_self _)))
  unfold axialLeft axialRight
  constructor
  · ring
  · rw [add_sub_sub_cancel, ← two_mul, mul_pow, Real.sq_sqrt hr]
    ring

end Disk

namespace DiskChain

variable {n : ℕ} (C : DiskChain n)

theorem entrance_gate_subset_closedDisk (i : Fin (n + 1)) :
    C.G i.castSucc ⊆ (C.disk i).closedDisk :=
  (convex_closedBall _ _).segment_subset (Metric.sphere_subset_closedBall (C.entrance_on i upper))
    (Metric.sphere_subset_closedBall (C.entrance_on i lower))

theorem exit_gate_subset_closedDisk (i : Fin (n + 1)) :
    C.G i.succ ⊆ (C.disk i).closedDisk :=
  (convex_closedBall _ _).segment_subset (Metric.sphere_subset_closedBall (C.exit_on i upper))
    (Metric.sphere_subset_closedBall (C.exit_on i lower))

theorem open_gate_subset_openDisks (j : Fin n) :
    openSegment ℝ (C.pos (.gate j upper)) (C.pos (.gate j lower)) ⊆
      (C.disk j.castSucc).openDisk ∩ (C.disk j.succ).openDisk := by
  have hne : C.pos (.gate j upper) ≠ C.pos (.gate j lower) :=
    fun he => ((C.straddle j).2.trans (C.straddle j).1).ne (congrArg y he.symm)
  exact Set.subset_inter
    (openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall (C.gate_on j upper).1)
      (Metric.sphere_subset_closedBall (C.gate_on j lower).1) hne)
    (openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall (C.gate_on j upper).2)
      (Metric.sphere_subset_closedBall (C.gate_on j lower).2) hne)

theorem contact_interior (j : Fin n) :
    C.contact j.castSucc.succ ∈ (C.disk j.castSucc).openDisk ∩ (C.disk j.succ).openDisk :=
  C.open_gate_subset_openDisks j (C.contact_mem j)

theorem contact_bounds (i : Fin (n + 1)) :
    (C.disk i).axialLeft ≤ x (C.contact i.castSucc) ∧
    x (C.contact i.castSucc) < x (C.contact i.succ) ∧
    x (C.contact i.succ) ≤ (C.disk i).axialRight := by
  have hl := (C.disk i).mem_closedDisk_on_axis_iff (C.axis i.castSucc)
  have hr := (C.disk i).mem_closedDisk_on_axis_iff (C.axis i.succ)
  exact ⟨(hl.mp (C.entrance_gate_subset_closedDisk i (C.contact_mem_G _))).2.1,
    C.contacts i.castSucc_lt_succ,
    (hr.mp (C.exit_gate_subset_closedDisk i (C.contact_mem_G _))).2.2⟩

theorem abs_y_center_lt_radius (i : Fin (n + 1)) :
    |y (C.disk i).center| < (C.disk i).radius := by
  obtain ⟨hl, hc, hr⟩ := C.contact_bounds i
  exact (C.disk i).axialLeft_lt_axialRight_iff.mp ((hl.trans_lt hc).trans_le hr)

theorem contact_mem_axialIntervals (j : Fin n) :
    x (C.contact j.castSucc.succ) ∈
      Ioo (C.disk j.castSucc).axialLeft (C.disk j.castSucc).axialRight ∩
      Ioo (C.disk j.succ).axialLeft (C.disk j.succ).axialRight :=
  ⟨((C.disk j.castSucc).mem_openDisk_on_axis_iff (C.axis _)).mp (C.contact_interior j).1,
   ((C.disk j.succ).mem_openDisk_on_axis_iff (C.axis _)).mp (C.contact_interior j).2⟩

theorem power_eq_of_mem_gate (j : Fin n) {p : Pt} (hp : p ∈ C.G j.castSucc.succ) :
    (C.disk j.castSucc).power p = (C.disk j.succ).power p := by
  let f := (C.disk j.castSucc).powerDiff (C.disk j.succ)
  have hz (s : Side) : f (C.pos (.gate j s)) = 0 := by
    unfold f
    rw [Disk.powerDiff_apply,
      ((C.disk j.castSucc).power_eq_zero_iff _).mpr (C.gate_on j s).1,
      ((C.disk j.succ).power_eq_zero_iff _).mpr (C.gate_on j s).2, sub_self]
  rw [G, tag_gate, tag_gate] at hp
  have hm := mem_image_of_mem f hp
  rw [image_segment, hz, hz, segment_same, mem_singleton_iff] at hm
  exact sub_eq_zero.mp hm

theorem power_eq_at_contact (j : Fin n) :
    (C.disk j.castSucc).power (C.contact j.castSucc.succ) =
      (C.disk j.succ).power (C.contact j.castSucc.succ) :=
  C.power_eq_of_mem_gate j (C.contact_mem_G _)

theorem power_sub_eq_inner (j : Fin n) (p : Pt) :
    (C.disk j.castSucc).power p - (C.disk j.succ).power p =
      2 * ⟪(C.disk j.succ).center - (C.disk j.castSucc).center,
        p - C.contact j.castSucc.succ⟫_ℝ := by
  have hz := sub_eq_zero.mpr (C.power_eq_at_contact j)
  rw [Disk.power_sub] at hz
  rw [Disk.power_sub, inner_sub_right]
  linarith only [hz]

theorem power_sub_on_axis (j : Fin n) {p : Pt} (hp : y p = 0) :
    (C.disk j.castSucc).power p - (C.disk j.succ).power p =
      2 * (x (C.disk j.succ).center - x (C.disk j.castSucc).center) *
        (x p - x (C.contact j.castSucc.succ)) := by
  have h := (C.disk j.castSucc).powerDiff_sub_of_y_eq (C.disk j.succ)
    (hp.trans (C.axis j.castSucc.succ).symm)
  rwa [Disk.powerDiff_apply, Disk.powerDiff_apply, C.power_eq_at_contact, sub_self, sub_zero] at h

theorem power_lt_iff_on_axis (j : Fin n) {p : Pt} (hp : y p = 0) :
    ((C.disk j.castSucc).power p < (C.disk j.succ).power p ↔ x p < x (C.contact j.castSucc.succ)) ∧
    ((C.disk j.succ).power p < (C.disk j.castSucc).power p ↔ x (C.contact j.castSucc.succ) < x p) := by
  have hs := mul_pos zero_lt_two (sub_pos.mpr (C.centers j.castSucc_lt_succ))
  constructor
  · rw [← sub_neg, C.power_sub_on_axis j hp]
    exact ⟨fun h => sub_neg.mp (neg_of_mul_neg_right h hs.le),
      fun h => mul_neg_of_pos_of_neg hs (sub_neg.mpr h)⟩
  · rw [← sub_pos, C.power_sub_on_axis j hp, mul_pos_iff_of_pos_left hs, sub_pos]

theorem power_eq_iff_on_axis (j : Fin n) {p : Pt} (hp : y p = 0) :
    (C.disk j.castSucc).power p = (C.disk j.succ).power p ↔ p = C.contact j.castSucc.succ := by
  constructor
  · intro he
    have hs := mul_pos zero_lt_two (sub_pos.mpr (C.centers j.castSucc_lt_succ))
    rw [← sub_eq_zero, C.power_sub_on_axis j hp, mul_eq_zero, or_iff_right hs.ne',
      sub_eq_zero] at he
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨he, hp.trans (C.axis _).symm⟩)
  · rintro rfl
    exact C.power_eq_at_contact j

theorem axis_inter_gate (j : Fin n) :
    {p | y p = 0} ∩ C.G j.castSucc.succ = {C.contact j.castSucc.succ} := by
  ext p
  exact ⟨fun hp => (C.power_eq_iff_on_axis j hp.1).mp (C.power_eq_of_mem_gate j hp.2),
    fun he => (mem_singleton_iff.mp he).symm ▸ ⟨C.axis _, C.contact_mem_G _⟩⟩

theorem axialLeft_succ_mem_openDisk (j : Fin n) :
    (!₂[(C.disk j.succ).axialLeft, 0] : Pt) ∈ (C.disk j.castSucc).openDisk := by
  let p : Pt := !₂[(C.disk j.succ).axialLeft, 0]
  have hy : y p = 0 := rfl
  have hp := ((C.disk j.succ).mem_circle_on_axis_iff
    (C.abs_y_center_lt_radius _).le hy).mpr (Or.inl rfl)
  exact ((C.disk j.castSucc).power_neg_iff _).mp
    (((C.power_lt_iff_on_axis j hy).1.mpr (C.contact_mem_axialIntervals j).2.1).trans_eq
      (((C.disk j.succ).power_eq_zero_iff _).mpr hp))

theorem axialRight_castSucc_mem_openDisk (j : Fin n) :
    (!₂[(C.disk j.castSucc).axialRight, 0] : Pt) ∈ (C.disk j.succ).openDisk := by
  let p : Pt := !₂[(C.disk j.castSucc).axialRight, 0]
  have hy : y p = 0 := rfl
  have hp := ((C.disk j.castSucc).mem_circle_on_axis_iff
    (C.abs_y_center_lt_radius _).le hy).mpr (Or.inr rfl)
  exact ((C.disk j.succ).power_neg_iff _).mp
    (((C.power_lt_iff_on_axis j hy).2.mpr (C.contact_mem_axialIntervals j).1.2).trans_eq
      (((C.disk j.castSucc).power_eq_zero_iff _).mpr hp))

theorem strictMono_axialLeft : StrictMono fun i => (C.disk i).axialLeft := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
  exact (((C.disk j.castSucc).mem_openDisk_on_axis_iff
    (p := !₂[(C.disk j.succ).axialLeft, 0]) rfl).mp (C.axialLeft_succ_mem_openDisk j)).1

theorem strictMono_axialRight : StrictMono fun i => (C.disk i).axialRight := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
  exact (((C.disk j.succ).mem_openDisk_on_axis_iff
    (p := !₂[(C.disk j.castSucc).axialRight, 0]) rfl).mp (C.axialRight_castSucc_mem_openDisk j)).2

@[simp] theorem axialLeft_zero : (C.disk 0).axialLeft = x (C.pos .source) := by
  have hu := ((C.disk 0).mem_circle_on_axis_iff (C.abs_y_center_lt_radius 0).le
    C.source_axis).mp C.source_on
  obtain ⟨_, hc, hr⟩ := C.contact_bounds 0
  rw [Fin.castSucc_zero, C.start] at hc
  exact (hu.resolve_right (hc.trans_le hr).ne).symm

@[simp] theorem axialRight_last : (C.disk (Fin.last n)).axialRight = x (C.pos .sink) := by
  have hv := ((C.disk (Fin.last n)).mem_circle_on_axis_iff
    (C.abs_y_center_lt_radius _).le C.sink_axis).mp C.sink_on
  obtain ⟨hl, hc, _⟩ := C.contact_bounds (Fin.last n)
  rw [Fin.succ_last, C.finish] at hc
  exact (hv.resolve_left (hl.trans_lt hc).ne').symm

end DiskChain
end DelaunayStretch
