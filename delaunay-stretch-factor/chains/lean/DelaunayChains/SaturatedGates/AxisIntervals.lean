module

public import DelaunayChains.SaturatedGates.MovingTerminals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Side

section Disk

variable (O : Disk)

def axisLeft : ℝ := x (O.arcPoint upper (-O.arcHalfAngle upper))

def axisRight : ℝ := x (O.arcPoint upper (O.arcHalfAngle upper))

def axisPower (t : ℝ) : ℝ := (t - axisLeft O) * (t - axisRight O)

theorem axis_center_mem (hw : |y O.center| < O.radius) :
    axisLeft O < x O.center ∧ x O.center < axisRight O :=
  (axis_intersections O upper hw).2

theorem axisLeft_lt_axisRight (hw : |y O.center| < O.radius) : axisLeft O < axisRight O :=
  (axis_center_mem O hw).1.trans (axis_center_mem O hw).2

theorem center_eq_axis_midpoint : x O.center = (axisLeft O + axisRight O) / 2 := by
  rw [axisLeft, axisRight, O.x_arcPoint, O.x_arcPoint, Real.sin_neg]
  ring

theorem radius_sq_axis (hw : |y O.center| < O.radius) :
    O.radius ^ 2 = y O.center ^ 2 + (axisRight O - axisLeft O) ^ 2 / 4 := by
  let b := O.arcPoint upper (O.arcHalfAngle upper)
  have hb : b ∈ O.circle ∩ {p | y p = 0} := by
    rw [(axis_intersections O upper hw).1]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton b)
  have hx : x b = axisRight O := rfl
  have hy : y b = 0 := hb.2
  rw [← (O.mem_circle b).mp hb.1, dist_sq_coordinates, hx, hy, center_eq_axis_midpoint]
  ring

theorem power_eq_axisPower (hw : |y O.center| < O.radius) {p : Pt} (hy : y p = 0) :
    O.power p = axisPower O (x p) := by
  rw [Disk.power, dist_sq_coordinates, hy, center_eq_axis_midpoint, radius_sq_axis O hw, axisPower]
  ring

theorem mem_closedDisk_iff_axis (hw : |y O.center| < O.radius) {p : Pt} (hy : y p = 0) :
    p ∈ O.closedDisk ↔ x p ∈ Set.Icc (axisLeft O) (axisRight O) := by
  rw [← O.power_nonpos_iff, power_eq_axisPower O hw hy]
  exact sub_mul_sub_nonpos_iff _ (axisLeft_lt_axisRight O hw).le

theorem axisPower_neg_iff (hw : |y O.center| < O.radius) (t : ℝ) :
    axisPower O t < 0 ↔ axisLeft O < t ∧ t < axisRight O :=
  sub_mul_sub_neg_iff _ (axisLeft_lt_axisRight O hw).le

end Disk

theorem power_eq_on_chord {O Q : Disk} {a b p : Pt}
    (ha : a ∈ O.circle ∩ Q.circle) (hb : b ∈ O.circle ∩ Q.circle)
    (hp : p ∈ segment ℝ a b) : O.power p = Q.power p := by
  have eq {z : Pt} (hz : z ∈ O.circle ∩ Q.circle) : O.power z = Q.power z :=
    ((O.power_eq_zero_iff z).mpr hz.1).trans ((Q.power_eq_zero_iff z).mpr hz.2).symm
  exact le_antisymm ((O.convex_power_le Q).segment_subset (eq ha).le (eq hb).le hp)
    ((Q.convex_power_le O).segment_subset (eq ha).ge (eq hb).ge hp)

variable {n : ℕ} (C : DiskChain n)

namespace GateData

def ofChain : GateData n := ⟨C.disk, C.pos⟩

@[simp] theorem ofChain_contact (k : Fin (n + 2)) : (ofChain C).contact k = C.contact k :=
  (contact_eq_axisCrossing C k).symm

theorem order_ofChain : GateOrder (ofChain C) := by
  refine ⟨C.source_axis, C.sink_axis, C.straddle, C.centers, ?_⟩
  simpa only [ofChain_contact] using C.contacts

theorem incidence_ofChain : GateIncidence (ofChain C) :=
  ⟨C.source_on, C.sink_on, C.gate_on⟩

end GateData

theorem axisPower_sub (j : Fin n) (t : ℝ) :
    axisPower (C.disk j.castSucc) t - axisPower (C.disk j.succ) t =
      2 * (x (C.disk j.succ).center - x (C.disk j.castSucc).center) *
        (t - x (C.contact j.castSucc.succ)) := by
  have he := power_eq_on_chord (C.gate_on j upper) (C.gate_on j lower)
    (openSegment_subset_segment ℝ _ _ (C.contact_mem j))
  have h := (C.disk j.castSucc).powerDiff_sub_of_y_eq (C.disk j.succ)
    (p := !₂[t, 0]) (q := C.contact j.castSucc.succ) (C.axis _).symm
  rw [Disk.powerDiff_apply, Disk.powerDiff_apply, he, sub_self, sub_zero,
    power_eq_axisPower _ (axis_width C j.castSucc) rfl,
    power_eq_axisPower _ (axis_width C j.succ) rfl] at h
  exact h

theorem axisPower_contact_neg (j : Fin n) :
    axisPower (C.disk j.castSucc) (x (C.contact j.castSucc.succ)) < 0 ∧
      axisPower (C.disk j.succ) (x (C.contact j.castSucc.succ)) < 0 := by
  have h := (GateData.order_ofChain C).contact_interior (GateData.incidence_ofChain C) j
  rw [GateData.ofChain_contact] at h
  rw [← power_eq_axisPower _ (axis_width C j.castSucc) (C.axis _),
    ← power_eq_axisPower _ (axis_width C j.succ) (C.axis _),
    Disk.power_neg_iff, Disk.power_neg_iff]
  exact h

theorem axisPower_next_at_ends (j : Fin n) :
    0 < axisPower (C.disk j.succ) (axisLeft (C.disk j.castSucc)) ∧
      axisPower (C.disk j.succ) (axisRight (C.disk j.castSucc)) < 0 := by
  have hs := mul_pos zero_lt_two (sub_pos.mpr (C.centers j.castSucc_lt_succ))
  obtain ⟨hl, hr⟩ := (axisPower_neg_iff _ (axis_width C _) _).mp (axisPower_contact_neg C j).1
  have left := axisPower_sub C j (axisLeft (C.disk j.castSucc))
  have right := axisPower_sub C j (axisRight (C.disk j.castSucc))
  have h₁ := left.trans_lt (mul_neg_of_pos_of_neg hs (sub_neg.mpr hl))
  have h₂ := (mul_pos hs (sub_pos.mpr hr)).trans_eq right.symm
  simpa only [axisPower, sub_self, zero_mul, mul_zero, zero_sub, neg_lt_zero, neg_pos]
    using And.intro h₁ h₂

theorem axis_endpoints_succ (j : Fin n) :
    axisLeft (C.disk j.castSucc) < axisLeft (C.disk j.succ) ∧
      axisRight (C.disk j.castSucc) < axisRight (C.disk j.succ) := by
  obtain ⟨hl, hr⟩ := axisPower_next_at_ends C j
  obtain ⟨ha, hb⟩ := axisPower_contact_neg C j
  have h₁ := (axisPower_neg_iff _ (axis_width C j.castSucc) _).mp ha
  have h₂ := (axisPower_neg_iff _ (axis_width C j.succ) _).mp hb
  have hout := (sub_mul_sub_pos_iff _ (axisLeft_lt_axisRight _ (axis_width C j.succ)).le).mp hl
  exact ⟨hout.resolve_right (h₁.1.trans h₂.2).not_gt,
    ((axisPower_neg_iff _ (axis_width C j.succ) _).mp hr).2⟩

theorem strictMono_axisLeft : StrictMono fun i => axisLeft (C.disk i) :=
  Fin.strictMono_iff_lt_succ.mpr fun j => (axis_endpoints_succ C j).1

theorem strictMono_axisRight : StrictMono fun i => axisRight (C.disk i) :=
  Fin.strictMono_iff_lt_succ.mpr fun j => (axis_endpoints_succ C j).2

theorem axis_terminals :
    axisLeft (C.disk 0) = x (C.pos .source) ∧
      axisRight (C.disk (Fin.last n)) = x (C.pos .sink) := by
  obtain ⟨hu, hv⟩ := (GateData.order_ofChain C).terminal_points (GateData.incidence_ofChain C) upper
  exact ⟨congrArg x hu.symm, congrArg x hv.symm⟩

theorem axis_interval_bounds (i : Fin (n + 1)) :
    x (C.pos .source) ≤ axisLeft (C.disk i) ∧ axisLeft (C.disk i) < axisRight (C.disk i) ∧
      axisRight (C.disk i) ≤ x (C.pos .sink) := by
  rw [← (axis_terminals C).1, ← (axis_terminals C).2]
  exact ⟨(strictMono_axisLeft C).monotone (Fin.zero_le i), axisLeft_lt_axisRight _ (axis_width C i),
    (strictMono_axisRight C).monotone (Fin.le_last i)⟩

theorem center_between_terminals (i : Fin (n + 1)) :
    x (C.pos .source) < x (C.disk i).center ∧ x (C.disk i).center < x (C.pos .sink) := by
  obtain ⟨hl, _, hr⟩ := axis_interval_bounds C i
  obtain ⟨ha, hb⟩ := axis_center_mem _ (axis_width C i)
  exact ⟨hl.trans_lt ha, hb.trans_le hr⟩

theorem axis_interval_unit (hu : x (C.pos .source) = 0) (hv : x (C.pos .sink) = 1)
    (i : Fin (n + 1)) :
    let O := C.disk i
    (axisLeft (C.disk 0) = 0 ∧ 0 ≤ axisLeft O ∧ axisLeft O < axisRight O ∧
      axisRight O ≤ 1 ∧ axisRight (C.disk (Fin.last n)) = 1) ∧
    (0 < x O.center ∧ x O.center = (axisLeft O + axisRight O) / 2 ∧ x O.center < 1) ∧
    O.radius ^ 2 = y O.center ^ 2 + (axisRight O - axisLeft O) ^ 2 / 4 := by
  obtain ⟨hs, ht⟩ := axis_terminals C
  obtain ⟨hl, hw, hr⟩ := axis_interval_bounds C i
  obtain ⟨ha, hb⟩ := center_between_terminals C i
  exact ⟨⟨hs.trans hu, hu ▸ hl, hw, hv ▸ hr, ht.trans hv⟩,
    ⟨hu ▸ ha, center_eq_axis_midpoint _, hv ▸ hb⟩,
    radius_sq_axis _ (axis_width C i)⟩

theorem paired_rotation_bounds {i j : Fin (n + 1)} (hij : i < j) :
    let a := x (C.disk i).center - x (C.pos .source)
    let b := x (C.pos .sink) - x (C.disk j).center
    0 < a ∧ 0 < b ∧ a + b < C.L := by
  refine ⟨sub_pos.mpr (center_between_terminals C i).1,
    sub_pos.mpr (center_between_terminals C j).2, ?_⟩
  rw [C.L_eq]
  linarith only [C.centers hij]

end DelaunayChains.SaturatedGates
