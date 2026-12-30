module

public import DelaunayStretch.LowerBound.RailExposure
public import DelaunayStretch.LowerBound.RailLabels
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Ladder
open scoped InnerProductSpace

def railNormal (s : Side) (B : ℝ) : Pt := !₂[cos B, sideSign s * sin B]

def normalValue (R : ODERootData) (s : Side) (B : ℝ) (p : Pt) : ℝ :=
  ⟪p - (rootDisk R).center, railNormal s B⟫_ℝ

section Projection

variable (R : ODERootData) (s : Side) (B : ℝ)

theorem inner_railNormal (A : ℝ) :
    ⟪railNormal s A, railNormal s B⟫_ℝ = cos (A - B) := by
  cases s <;> simp [railNormal, sideSign, PiLp.inner_apply, Fin.sum_univ_two, cos_sub, mul_comm]

theorem norm_railNormal : ‖railNormal s B‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_railNormal, sub_self, cos_zero, sqrt_one]

theorem normalValue_eq (p : Pt) :
    normalValue R s B p = x p * cos B + sideSign s * (y p + R.y₀) * sin B := by
  simp [normalValue, railNormal, rootDisk, PiLp.inner_apply, Fin.sum_univ_two, x, y]
  ring

theorem normalValue_upper (p : Pt) :
    normalValue R upper B p = x p * cos B + (y p + R.y₀) * sin B := by
  rw [normalValue_eq, sideSign, one_mul]

theorem normalValue_lower (p : Pt) :
    normalValue R lower B p = x p * cos B - (y p + R.y₀) * sin B := by
  rw [normalValue_eq, sideSign, neg_one_mul, neg_mul, ← sub_eq_add_neg]

theorem normalValue_sub (p q : Pt) :
    normalValue R s B p - normalValue R s B q = ⟪p - q, railNormal s B⟫_ℝ := by
  rw [normalValue, normalValue, ← inner_sub_left, sub_sub_sub_cancel_right]

theorem abs_normalValue_sub_le_dist (p q : Pt) :
    |normalValue R s B p - normalValue R s B q| ≤ dist p q := by
  rw [normalValue_sub, dist_eq_norm]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_railNormal, mul_one])

theorem lipschitzWith_normalValue : LipschitzWith 1 (normalValue R s B) :=
  LipschitzWith.mk_one fun p q => by
    rw [Real.dist_eq]
    exact abs_normalValue_sub_le_dist R s B p q

theorem isMaxOn_normalValue_iff_inner {K : Set Pt} {p : Pt} :
    IsMaxOn (normalValue R s B) K p ↔ ∀ q ∈ K, 0 ≤ ⟪p - q, railNormal s B⟫_ℝ := by
  simp only [isMaxOn_iff, ← normalValue_sub R, sub_nonneg]

theorem normalValue_mirror (p : Pt) :
    normalValue R s (π - B) p = normalValue R s B (mirrorPoint p) := by
  rw [normalValue_eq, normalValue_eq, x_mirrorPoint, y_mirrorPoint, cos_pi_sub, sin_pi_sub,
    mul_neg, neg_mul]

end Projection

section Circle

variable (O : Disk) (s : Side) (R : ODERootData) (B : ℝ)

theorem arcPoint_sub_center (t : ℝ) :
    O.arcPoint s t - O.center = O.radius • railNormal s (π / 2 - t) := by
  apply pt_ext <;> cases s <;>
    simp [Disk.arcPoint, railNormal, sideSign, x, y, cos_pi_div_two_sub, sin_pi_div_two_sub]

theorem normalValue_arcPoint (t : ℝ) :
    normalValue R s B (O.arcPoint s t) =
      normalValue R s B O.center + O.radius * cos (π / 2 - t - B) := by
  rw [← sub_eq_iff_eq_add', normalValue_sub, arcPoint_sub_center, real_inner_smul_left,
    inner_railNormal]

theorem hasDerivAt_normalValue_arcPoint (t : ℝ) :
    HasDerivAt (fun u => normalValue R s B (O.arcPoint s u))
      (O.radius * sin (π / 2 - t - B)) t := by
  simp_rw [normalValue_arcPoint]
  have h := (((hasDerivAt_id' t).const_sub (π / 2)).sub_const B).cos
  exact ((h.const_mul O.radius).const_add (normalValue R s B O.center)).congr_deriv
    (by rw [mul_neg_one, neg_neg])

end Circle

namespace TwoWingChain

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ}
  {s : Side} {B : ℝ} {p : Pt}

theorem rightRail_subset_diskUnion (n : ℕ) (s : Side) :
    rightRail C n s ⊆ (twoWingChain C n).diskUnion :=
  fun _ hp => railCurve_subset_diskUnion C n (fullRail_subset_railCurve C n s (Or.inr hp))

theorem mirrorPoint_mem_diskUnion (hp : p ∈ (twoWingChain C n).diskUnion) :
    mirrorPoint p ∈ (twoWingChain C n).diskUnion := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  apply (twoWingChain C n).closedDisk_subset_diskUnion i.rev
  rwa [disk_rev, ← Disk.power_nonpos_iff, mirrorDisk_power, mirrorPoint_mirrorPoint,
    Disk.power_nonpos_iff]

theorem isMaxOn_normalValue_mirror
    (h : IsMaxOn (normalValue R s B) (twoWingChain C n).diskUnion p) :
    IsMaxOn (normalValue R s (π - B)) (twoWingChain C n).diskUnion (mirrorPoint p) := by
  rw [isMaxOn_iff]
  intro q hq
  rw [normalValue_mirror, normalValue_mirror, mirrorPoint_mirrorPoint]
  exact h (mirrorPoint_mem_diskUnion C hq)

theorem exists_rightRail_at_height (hn : 0 < n) (hp : p ∈ (twoWingChain C n).diskUnion) :
    ∃ t, ∃ q ∈ rightRail C n t, y q = y p ∧ x p ≤ x q := by
  obtain ⟨q, hq, hy, hx⟩ :=
    (exists_frontier_horizontal (twoWingChain C n).isCompact_diskUnion hp).2
  rw [frontier_diskUnion C hn] at hq
  obtain ⟨t, ht⟩ : ∃ t, q ∈ fullRail C n t :=
    hq.elim (fun h => ⟨upper, h⟩) (fun h => ⟨lower, h⟩)
  rcases ht with ⟨r, hr, rfl⟩ | hr
  · have h := rightRail_x_nonneg C hr
    exact ⟨t, r, hr, hy, hx.trans ((neg_nonpos.mpr h).trans h)⟩
  · exact ⟨t, q, hr, hy, hx⟩

theorem exists_rightRail_normalValue_ge (hn : 0 < n) (s : Side) (hB : 0 ≤ cos B)
    (hp : p ∈ (twoWingChain C n).diskUnion) :
    ∃ t, ∃ q ∈ rightRail C n t, normalValue R s B p ≤ normalValue R s B q := by
  obtain ⟨t, q, hq, hy, hx⟩ := exists_rightRail_at_height C hn hp
  refine ⟨t, q, hq, ?_⟩
  rw [normalValue_eq, normalValue_eq, hy]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hx hB) _

theorem isMaxOn_normalValue_iff_rightRail (hn : 0 < n) (hB : 0 ≤ cos B) :
    IsMaxOn (normalValue R s B) (twoWingChain C n).diskUnion p ↔
      ∀ t, IsMaxOn (normalValue R s B) (rightRail C n t) p := by
  constructor
  · exact fun h t _ hq => h (rightRail_subset_diskUnion C n t hq)
  · intro h q hq
    obtain ⟨t, r, hr, hle⟩ := exists_rightRail_normalValue_ge C hn s hB hq
    exact hle.trans (h t hr)

theorem exists_isMaxOn_normalValue (hn : 0 < n) (s : Side) (hB : 0 ≤ cos B) :
    ∃ t, ∃ p ∈ rightRail C n t, IsMaxOn (normalValue R s B) (twoWingChain C n).diskUnion p := by
  have h₀ := rightRail_subset_diskUnion C n s (rootStart_mem_rightRail C n s)
  obtain ⟨p, hp, hm⟩ := (twoWingChain C n).isCompact_diskUnion.exists_isMaxOn ⟨_, h₀⟩
    (lipschitzWith_normalValue R s B).continuous.continuousOn
  obtain ⟨t, q, hq, hle⟩ := exists_rightRail_normalValue_ge C hn s hB hp
  exact ⟨t, q, hq, fun _ hr => (hm hr).trans hle⟩

end TwoWingChain

section Root

variable (R : ODERootData)

theorem normalValue_rootDisk (s : Side) (B t : ℝ) :
    normalValue R s B ((rootDisk R).arcPoint s t) = cos (π / 2 - t - B) := by
  rw [normalValue_arcPoint, normalValue, sub_self, inner_zero_left, zero_add,
    show (rootDisk R).radius = 1 from rfl, one_mul]

theorem normalValue_rootStart (s : Side) (B : ℝ) :
    normalValue R s B (rootStart R s) = sin B := by
  rw [rootStart, normalValue_rootDisk, sub_zero, cos_pi_div_two_sub]

theorem normalValue_rootTop : normalValue R upper (π / 2) (rootTop R) = 1 := by
  rw [← rootStart_upper, normalValue_rootStart, sin_pi_div_two]

def upperRightSupport : Pt := (rootDisk R).arcPoint upper (π / 2 - 0.60)

theorem upperRightSupport_position : π / 2 - 0.60 ∈ Ioo 0 (rootPos R upper) := by
  obtain ⟨hl, hu⟩ := R.upper_support_angle
  rw [ODERootData.rootEnd] at hl
  rw [rootPos]
  exact ⟨sub_pos.mpr hu, by linarith only [hl]⟩

theorem upperRightSupport_mem_rootHalf : upperRightSupport R ∈ rootHalf R upper :=
  mem_image_of_mem _ (Ioo_subset_Icc_self (upperRightSupport_position R))

theorem upperRightSupport_arcPos :
    (rootDisk R).arcPos upper (upperRightSupport R) = π / 2 - 0.60 := by
  apply Disk.arcPos_arcPoint
  exact ⟨(neg_lt_zero.mpr pi_pos).trans (upperRightSupport_position R).1,
    by linarith only [pi_pos]⟩

theorem upperRightSupport_x_pos : 0 < x (upperRightSupport R) := by
  rw [upperRightSupport, Disk.x_arcPoint, sin_pi_div_two_sub]
  change 0 < 0 + 1 * cos 0.60
  rw [zero_add, one_mul]
  exact cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos], R.upper_support_angle.2⟩

theorem upperRightSupport_value : normalValue R upper 0.60 (upperRightSupport R) = 1 := by
  rw [upperRightSupport, normalValue_rootDisk, sub_sub_cancel, sub_self, cos_zero]

theorem normalValue_rootExit :
    normalValue R upper 0.60 ((rootRightGate R).endpoint upper) = cos (0.60 - R.rootEnd) := by
  rw [← rootDisk_right_arcPoint, normalValue_rootDisk, rootPos, ODERootData.rootEnd,
    ← cos_neg, neg_sub]

theorem normalValue_rootExit_lt :
    normalValue R upper 0.60 ((rootRightGate R).endpoint upper) < 0.88 := by
  rw [normalValue_rootExit]
  exact R.upper_support_after_root

end Root

variable {R : ODERootData} {p q : Pt}

theorem normalValue_le_one_of_mem_rootDisk (s : Side) (B : ℝ)
    (hp : p ∈ (rootDisk R).closedDisk) : normalValue R s B p ≤ 1 := by
  have h := real_inner_le_norm (p - (rootDisk R).center) (railNormal s B)
  rw [norm_railNormal, mul_one, ← dist_eq_norm] at h
  exact h.trans hp

theorem upper_normalValue_lt_one_of_dist_le
    (hq : normalValue R upper 0.60 q ≤ normalValue R upper 0.60 ((rootRightGate R).endpoint upper))
    (hd : dist p q ≤ 0.064) : normalValue R upper 0.60 p < 1 := by
  have h := (abs_le.mp ((abs_normalValue_sub_le_dist R upper 0.60 p q).trans hd)).2
  rw [normalValue_rootExit] at hq
  linarith only [h, hq, R.upper_support_with_tail]

namespace TwoWingChain

variable (C : LowerNumericCertificate R) {n : ℕ}

theorem rootTop_support (hn : 0 < n) :
    rootTop R ∈ (twoWingChain C n).diskUnion ∧
      IsMaxOn (normalValue R upper (π / 2)) (twoWingChain C n).diskUnion (rootTop R) := by
  refine ⟨?_, isMaxOn_iff.mpr fun p hp => ?_⟩
  · rw [← rootStart_upper]
    exact rightRail_subset_diskUnion C n upper (rootStart_mem_rightRail C n upper)
  · rw [normalValue_rootTop, normalValue_upper, cos_pi_div_two, sin_pi_div_two, mul_zero,
      zero_add, mul_one]
    exact (diskUnion_coordinate_bounds C hn hp).2.2

theorem upperRightSupport_mem_diskUnion (n : ℕ) :
    upperRightSupport R ∈ (twoWingChain C n).diskUnion :=
  rightRail_subset_diskUnion C n upper (Or.inl (upperRightSupport_mem_rootHalf R))

theorem upper_normalValue_lt_one_of_lower (hn : 0 < n) (hp : p ∈ rightRail C n lower) :
    normalValue R upper 0.60 p < 1 := by
  have hy : y p ≤ 0 := neg_nonneg.mp (rightRail_height_nonneg C hn hp)
  rw [normalValue_upper]
  exact Calibration.upper_support_lt_one (rightRail_coordinate_bounds C hn hp).1.2.le
    (by linarith only [hy, R.y₀_mem.2])

theorem isMaxOn_upperRightSupport_iff (hn : 0 < n) :
    IsMaxOn (normalValue R upper 0.60) (twoWingChain C n).diskUnion (upperRightSupport R) ↔
      ∀ i, ∀ p ∈ CappedWing.arc C n i upper, normalValue R upper 0.60 p ≤ 1 := by
  have hc : 0 ≤ cos 0.60 :=
    (cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos], R.upper_support_angle.2⟩).le
  rw [isMaxOn_normalValue_iff_rightRail C hn hc]
  constructor
  · intro h i p hp
    exact (h upper (Or.inr (mem_iUnion.mpr ⟨i, hp⟩))).trans_eq (upperRightSupport_value R)
  · intro h t
    rw [isMaxOn_iff, upperRightSupport_value]
    intro p hp
    cases t with
    | lower => exact (upper_normalValue_lt_one_of_lower C hn hp).le
    | upper =>
      rcases hp with hr | hw
      · have he := (mem_rootHalf_iff.mp hr).1
        exact normalValue_le_one_of_mem_rootDisk _ _ (((rootDisk R).mem_circle p).mp he).le
      obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      exact h i p hi

end TwoWingChain
end DelaunayStretch.LowerBound
