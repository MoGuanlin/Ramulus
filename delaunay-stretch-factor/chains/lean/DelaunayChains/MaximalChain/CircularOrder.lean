module

public import DelaunayChains.ChainReduction.OneDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side EuclideanGeometry
open scoped Real

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1))

theorem tag_height (k : Fin (n + 2)) (s : Side) : 0 ≤ s.height (C.pos (tag k s)) := by
  cases k using Fin.cases with
  | zero => exact ((s.height_eq_zero_iff _).mpr C.source_axis).ge
  | succ k =>
    cases k using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last]
      exact ((s.height_eq_zero_iff _).mpr C.sink_axis).ge
    | cast j =>
      rw [tag_gate]
      cases s
      · exact (C.straddle j).1.le
      · exact neg_nonneg.mpr (C.straddle j).2.le

theorem contacts_in_disk :
    C.contact i.castSucc ∈ (C.disk i).closedDisk ∧ C.contact i.succ ∈ (C.disk i).closedDisk := by
  have inside (k : Fin (n + 2)) (h : ∀ s, C.pos (tag k s) ∈ (C.disk i).circle) :
      C.contact k ∈ (C.disk i).closedDisk :=
    (convex_closedBall _ _).segment_subset (Metric.sphere_subset_closedBall (h upper))
      (Metric.sphere_subset_closedBall (h lower)) (C.contact_mem_G k)
  exact ⟨inside _ (C.entrance_on i), inside _ (C.exit_on i)⟩

theorem axis_width : |y (C.disk i).center| < (C.disk i).radius := by
  obtain ⟨hl, hr⟩ := contacts_in_disk C i
  have aux (k : Fin (n + 2)) (hk : C.contact k ∈ (C.disk i).closedDisk)
      (hne : x (C.contact k) ≠ x (C.disk i).center) : |y (C.disk i).center| < (C.disk i).radius := by
    have h := ((C.disk i).power_nonpos_iff _).mpr hk
    rw [Disk.power, dist_sq_coordinates, C.axis, zero_sub, neg_sq, sub_nonpos] at h
    exact abs_lt_of_sq_lt_sq ((lt_add_of_pos_left _ (sq_pos_of_ne_zero
      (sub_ne_zero.mpr hne))).trans_le h) (C.disk i).radius_pos.le
  by_cases he : x (C.contact i.castSucc) = x (C.disk i).center
  · exact aux _ hr ((C.contacts i.castSucc_lt_succ).ne' ∘ fun h => h.trans he.symm)
  · exact aux _ hl he

def entryArg : Side → ℝ
  | upper => (C.disk i).arcPos upper (C.pos (tag i.castSucc upper))
  | lower => -π - (C.disk i).arcPos lower (C.pos (tag i.castSucc lower))

def exitArg : Side → ℝ
  | upper => (C.disk i).arcPos upper (C.pos (tag i.succ upper))
  | lower => π - (C.disk i).arcPos lower (C.pos (tag i.succ lower))

theorem terminal_caps :
    entryArg C 0 lower = entryArg C 0 upper ∧
    exitArg C (Fin.last n) upper = exitArg C (Fin.last n) lower := by
  have left : x (C.pos .source) < x (C.disk 0).center := by
    have h := (C.disk 0).abs_sub_x_le (contacts_in_disk C 0).2 C.source_on
      ((C.axis _).trans C.source_axis.symm)
    have ht := C.contacts (Fin.succ_pos (0 : Fin (n + 1)))
    simp only [C.start] at ht
    by_contra! he
    rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
    linarith only [ht, (le_abs_self _).trans h]
  have right : x (C.disk (Fin.last n)).center < x (C.pos .sink) := by
    have h := (C.disk _).abs_sub_x_le (contacts_in_disk C (Fin.last n)).1 C.sink_on
      ((C.axis _).trans C.sink_axis.symm)
    have ht := C.contacts (Fin.castSucc_lt_last (Fin.last n))
    simp only [C.finish] at ht
    by_contra! he
    rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
    linarith only [ht, (neg_le_abs _).trans h]
  simp only [entryArg, exitArg, Fin.castSucc_zero, Fin.succ_last, tag_zero, tag_last,
    Disk.arcPos_left _ _ C.source_on C.source_axis left,
    Disk.arcPos_right _ _ C.sink_on C.sink_axis right]
  constructor <;> linarith only [(C.disk 0).arcHalfAngle_add, (C.disk (Fin.last n)).arcHalfAngle_add]

theorem lower_lift (O : Disk) (t : ℝ) :
    O.arcPoint upper (π - t) = O.arcPoint lower t ∧
    O.arcPoint upper (-π - t) = O.arcPoint lower t := by
  rw [show -π - t = π - t - 2 * π by ring]
  simp [Disk.arcPoint, Real.sin_sub_two_pi, Real.cos_sub_two_pi, Real.sin_pi_sub,
    Real.cos_pi_sub, ← sub_eq_add_neg]

theorem entry_point (s : Side) :
    (C.disk i).arcPoint upper (entryArg C i s) = C.pos (tag i.castSucc s) := by
  cases s
  · exact (C.disk i).arcPoint_arcPos upper (C.entrance_on i upper)
  · rw [entryArg, (lower_lift _ _).2, Disk.arcPoint_arcPos _ _ (C.entrance_on i lower)]

theorem exit_point (s : Side) :
    (C.disk i).arcPoint upper (exitArg C i s) = C.pos (tag i.succ s) := by
  cases s
  · exact (C.disk i).arcPoint_arcPos upper (C.exit_on i upper)
  · rw [exitArg, (lower_lift _ _).1, Disk.arcPoint_arcPos _ _ (C.exit_on i lower)]

theorem circular_order :
    entryArg C i lower ≤ -(C.disk i).arcHalfAngle upper ∧
    -(C.disk i).arcHalfAngle upper ≤ entryArg C i upper ∧
    entryArg C i upper ≤ exitArg C i upper ∧
    exitArg C i upper ≤ (C.disk i).arcHalfAngle upper ∧
    (C.disk i).arcHalfAngle upper ≤ exitArg C i lower ∧
    exitArg C i lower ≤ entryArg C i lower + 2 * π := by
  have a (s) := ((C.disk i).arcPos_mem_iff s (axis_width C i) (C.entrance_on i s)).mpr
    (tag_height C _ s)
  have b (s) := ((C.disk i).arcPos_mem_iff s (axis_width C i) (C.exit_on i s)).mpr
    (tag_height C _ s)
  refine ⟨?_, (a upper).1, C.ordered i upper, (b upper).2, ?_, ?_⟩
  · rw [entryArg]
    linarith only [(a lower).1, (C.disk i).arcHalfAngle_add]
  · rw [exitArg]
    linarith only [(b lower).2, (C.disk i).arcHalfAngle_add]
  · rw [exitArg, entryArg]
    linarith only [C.ordered i lower]

theorem angle_of_lifts (O : Disk) {a b : ℝ} (hab : a ≤ b) (hba : b ≤ a + 2 * π) :
    ∠ (O.arcPoint upper a) O.center (O.arcPoint upper b) =
      min (b - a) (2 * π - (b - a)) := by
  have hn (t : ℝ) : ‖O.arcPoint upper t - O.center‖ = O.radius := by
    rw [← dist_eq_norm]
    exact (O.mem_circle _).mp (O.arcPoint_mem_circle _ _)
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    Disk.inner_arcPoint_sub, hn, hn, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 O.radius_pos.ne')]
  rcases le_total (b - a) π with h | h
  · rw [Real.arccos_cos (sub_nonneg.mpr hab) h, min_eq_left (by linarith only [h])]
  · rw [← Real.cos_two_pi_sub (b - a), Real.arccos_cos (by linarith only [hba])
      (by linarith only [h]), min_eq_right (by linarith only [h])]

theorem chord_le_sweep (O : Disk) {a b : ℝ} (hab : a ≤ b) (hba : b ≤ a + 2 * π) :
    dist (O.arcPoint upper a) (O.arcPoint upper b) ≤ O.radius * (b - a) := by
  rw [O.chord_eq_two_mul_sin (O.arcPoint_mem_circle _ _) (O.arcPoint_mem_circle _ _)]
  refine (mul_le_mul_of_nonneg_left (Real.sin_le (div_nonneg (angle_nonneg ..) zero_le_two))
    (mul_pos zero_lt_two O.radius_pos).le).trans ?_
  rw [angle_of_lifts O hab hba, mul_comm 2 O.radius, mul_assoc, mul_div_cancel₀ _ two_ne_zero]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) O.radius_pos.le

end DelaunayChains.MaximalChain
