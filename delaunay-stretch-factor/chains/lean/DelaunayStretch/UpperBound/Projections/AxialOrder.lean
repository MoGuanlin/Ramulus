module

public import DelaunayStretch.UpperBound.Projections.WedgeRedraw
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction
open SignedCircleCosts Real Set Side Ladder

variable {n : ℕ} (A : DiskChain n)

theorem contact_interior (j : Fin n) :
    A.contact j.castSucc.succ ∈ (A.disk j.castSucc).openDisk ∩ (A.disk j.succ).openDisk := by
  have hne : A.pos (.gate j upper) ≠ A.pos (.gate j lower) :=
    fun he => ((A.straddle j).2.trans (A.straddle j).1).ne (congrArg y he.symm)
  have inside {O : Disk} (h : ∀ s, A.pos (.gate j s) ∈ O.circle) :
      A.contact j.castSucc.succ ∈ O.openDisk :=
    openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall (h upper))
      (Metric.sphere_subset_closedBall (h lower)) hne (A.contact_mem j)
  exact ⟨inside fun s => (A.gate_on j s).1, inside fun s => (A.gate_on j s).2⟩

theorem power_eq_at_contact (j : Fin n) :
    (A.disk j.castSucc).power (A.contact j.castSucc.succ) =
      (A.disk j.succ).power (A.contact j.castSucc.succ) := by
  have htip (s : Side) :
      (A.disk j.castSucc).powerDiff (A.disk j.succ) (A.pos (.gate j s)) = 0 := by
    rw [Disk.powerDiff_apply, (Disk.power_eq_zero_iff _ _).mpr (A.gate_on j s).1,
      (Disk.power_eq_zero_iff _ _).mpr (A.gate_on j s).2, sub_self]
  have hc := A.contact_mem j
  rw [openSegment_eq_image_lineMap] at hc
  obtain ⟨t, _, ht⟩ := hc
  rw [← sub_eq_zero, ← Disk.powerDiff_apply, ← ht, AffineMap.apply_lineMap, htip, htip,
    AffineMap.lineMap_same_apply]

theorem power_sub_on_axis (j : Fin n) {p : Pt} (hp : y p = 0) :
    (A.disk j.castSucc).power p - (A.disk j.succ).power p =
      2 * (x (A.disk j.succ).center - x (A.disk j.castSucc).center) *
        (x p - x (A.contact j.castSucc.succ)) := by
  have h := (A.disk j.castSucc).powerDiff_sub_of_y_eq (A.disk j.succ)
    (hp.trans (A.axis j.castSucc.succ).symm)
  rwa [Disk.powerDiff_apply, Disk.powerDiff_apply, power_eq_at_contact A, sub_self, sub_zero] at h

def axialLeft (O : Disk) : ℝ := x O.center - O.radius * cos (centerAngle O)

def axialRight (O : Disk) : ℝ := x O.center + O.radius * cos (centerAngle O)

theorem axialLeft_lt_right (i : Fin (n + 1)) :
    axialLeft (A.disk i) < axialRight (A.disk i) := by
  have h := mul_pos (A.disk i).radius_pos
    (cos_pos_of_mem_Ioo (abs_lt.mp (centerAngle_spec A i).1))
  exact (sub_lt_self _ h).trans (lt_add_of_pos_right _ h)

theorem power_on_axis (i : Fin (n + 1)) {p : Pt} (hp : y p = 0) :
    (A.disk i).power p = (x p - axialLeft (A.disk i)) * (x p - axialRight (A.disk i)) := by
  rw [Disk.power, dist_sq_coordinates, hp, (centerAngle_spec A i).2, axialLeft, axialRight]
  linear_combination (A.disk i).radius ^ 2 * sin_sq_add_cos_sq (centerAngle (A.disk i))

theorem axial_circle_iff (i : Fin (n + 1)) {p : Pt} (hp : y p = 0) :
    p ∈ (A.disk i).circle ↔ x p = axialLeft (A.disk i) ∨ x p = axialRight (A.disk i) := by
  rw [← Disk.power_eq_zero_iff, power_on_axis A i hp, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem axial_interior_iff (i : Fin (n + 1)) {p : Pt} (hp : y p = 0) :
    p ∈ (A.disk i).openDisk ↔ x p ∈ Ioo (axialLeft (A.disk i)) (axialRight (A.disk i)) := by
  rw [← Disk.power_neg_iff, power_on_axis A i hp, mul_neg_iff]
  simp only [sub_pos, sub_neg, mem_Ioo]
  exact or_iff_left fun h => (axialLeft_lt_right A i).not_ge (h.2.trans h.1).le

theorem axial_interlacing (j : Fin n) :
    axialLeft (A.disk j.castSucc) < axialLeft (A.disk j.succ) ∧
    axialLeft (A.disk j.succ) < x (A.contact j.castSucc.succ) ∧
    x (A.contact j.castSucc.succ) < axialRight (A.disk j.castSucc) ∧
    axialRight (A.disk j.castSucc) < axialRight (A.disk j.succ) := by
  obtain ⟨hc, hd⟩ := contact_interior A j
  have hl := ((axial_interior_iff A j.succ (A.axis _)).mp hd).1
  have hr := ((axial_interior_iff A j.castSucc (A.axis _)).mp hc).2
  have hs := mul_pos zero_lt_two (sub_pos.mpr (A.centers j.castSucc_lt_succ))
  refine ⟨?_, hl, hr, ?_⟩
  · let p : Pt := !₂[axialLeft (A.disk j.succ), 0]
    have hy : y p = 0 := rfl
    have hz := (Disk.power_eq_zero_iff _ p).mpr ((axial_circle_iff A j.succ hy).mpr (.inl rfl))
    have hn := power_sub_on_axis A j hy
    rw [hz, sub_zero] at hn
    have hneg := hn.trans_lt (mul_neg_of_pos_of_neg hs (sub_neg.mpr hl))
    have hi := (Disk.power_neg_iff _ p).mp hneg
    exact ((axial_interior_iff A j.castSucc hy).mp hi).1
  · let p : Pt := !₂[axialRight (A.disk j.castSucc), 0]
    have hy : y p = 0 := rfl
    have hz := (Disk.power_eq_zero_iff _ p).mpr ((axial_circle_iff A j.castSucc hy).mpr (.inr rfl))
    have hn := power_sub_on_axis A j hy
    rw [hz, zero_sub] at hn
    have hpos := (mul_pos hs (sub_pos.mpr hr)).trans_eq hn.symm
    have hi := (Disk.power_neg_iff _ p).mp (neg_pos.mp hpos)
    exact ((axial_interior_iff A j.succ hy).mp hi).2

theorem axialLeft_strictMono : StrictMono fun i => axialLeft (A.disk i) :=
  Fin.strictMono_iff_lt_succ.mpr fun j => (axial_interlacing A j).1

theorem axialRight_strictMono : StrictMono fun i => axialRight (A.disk i) :=
  Fin.strictMono_iff_lt_succ.mpr fun j => (axial_interlacing A j).2.2.2

theorem axialLeft_zero : axialLeft (A.disk 0) = x (A.pos .source) := by
  simpa [axialLeft, tip, x_chordPoint, halfWidth] using congrArg x ((GateAt.source A).tips upper)

theorem axialRight_last : axialRight (A.disk (Fin.last n)) = x (A.pos .sink) := by
  simpa [axialRight, tip, x_chordPoint, halfWidth] using congrArg x ((GateAt.sink A).tips upper)

theorem axial_bounds (i : Fin (n + 1)) :
    x (A.pos .source) ≤ axialLeft (A.disk i) ∧ axialRight (A.disk i) ≤ x (A.pos .sink) := by
  rw [← axialLeft_zero A, ← axialRight_last A]
  exact ⟨(axialLeft_strictMono A).monotone (Fin.zero_le i),
    (axialRight_strictMono A).monotone (Fin.le_last i)⟩

theorem centerAngle_reversed (O : Disk) : centerAngle (reversed O) = -centerAngle O := by
  simp [centerAngle, reversed, y, neg_div, arcsin_neg]

theorem centerAngle_reflected (O : Disk) : centerAngle (reflected O) = -centerAngle O := by
  simp [centerAngle, reflected, y, neg_div, arcsin_neg]

theorem axialRight_reversed (O : Disk) : axialRight (reversed O) = -axialLeft O := by
  rw [axialRight, centerAngle_reversed, cos_neg, axialLeft]
  change -x O.center + O.radius * cos (centerAngle O) = _
  ring

theorem axialRight_reflected (O : Disk) : axialRight (reflected O) = axialRight O := by
  rw [axialRight, centerAngle_reflected, cos_neg]
  rfl

structure AxialBound (O : Disk) (v : ℝ) : Prop where
  angle : |centerAngle O| < π / 2
  height : y O.center = O.radius * sin (centerAngle O)
  endpoint : x O.center + O.radius * cos (centerAngle O) ≤ v

namespace AxialBound

theorem to_sink (i : Fin (n + 1)) : AxialBound (A.disk i) (x (A.pos .sink)) :=
  ⟨(centerAngle_spec A i).1, (centerAngle_spec A i).2, (axial_bounds A i).2⟩

theorem to_source (i : Fin (n + 1)) : AxialBound (reversed (A.disk i)) (x (-A.pos .source)) := by
  obtain ⟨hγ, hy⟩ := centerAngle_spec A i
  constructor
  · rwa [centerAngle_reversed, abs_neg]
  · rw [centerAngle_reversed, sin_neg, mul_neg]
    exact congrArg Neg.neg hy
  · change axialRight (reversed (A.disk i)) ≤ -x (A.pos .source)
    rw [axialRight_reversed]
    exact neg_le_neg (axial_bounds A i).1

theorem reflect {O : Disk} {v : ℝ} (h : AxialBound O v) : AxialBound (reflected O) v := by
  constructor
  · rw [centerAngle_reflected, abs_neg]
    exact h.angle
  · rw [centerAngle_reflected, sin_neg, mul_neg]
    exact congrArg Neg.neg h.height
  · change axialRight (reflected O) ≤ v
    rw [axialRight_reflected]
    exact h.endpoint

end AxialBound

end DelaunayStretch.MarkReduction
