module

public import DelaunayDirect.DelaunayCompletion.CapFolds
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.StraightCap

open Real
open scoped InnerProductSpace EuclideanGeometry

variable (C : StraightCap) {k j : ℕ} {P : Pt}

theorem other_base_face :
    0 < orient C.X (C.A (C.m - 1)) C.Y ∧ ∠ C.Y C.X (C.A (C.m - 1)) = C.φ := by
  constructor
  · have ho := C.orient_below_row C.side.count_pos (Nat.sub_lt C.side.count_pos Nat.one_pos)
      (C.A_mem_row (C.m - 1))
    rw [C.A_m, C.B_m] at ho
    rwa [orient_swap, neg_pos]
  · have hv := C.A_step (C.m - 1)
    rw [Nat.sub_add_cancel C.side.count_pos, C.A_m] at hv
    rw [← C.angle_X]
    apply EuclideanGeometry.angle_smul_right_of_pos _ (one_div_pos.mpr C.m_pos)
    rw [vsub_eq_sub, vsub_eq_sub, C.Z_sub_X, hv, smul_smul, ← mul_assoc,
      div_mul_cancel₀ _ C.m_pos.ne', one_mul]

private theorem opposite_lt_of_endpoint {X P Y : Pt} {φ : ℝ}
    (ho : orient X P Y ≠ 0) (he : ∠ P Y X = φ) : ∠ X P Y < π - φ := by
  have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi Y (ne_of_orient_ne_zero ho).symm
  rw [orient_cyclic] at ho
  rw [lt_sub_iff_add_lt, ← he, ← hs]
  apply lt_add_of_pos_right
  rw [EuclideanGeometry.angle_comm]
  exact (oppositeAngle_mem_Ioo ho).1

theorem base_opposite_lt (hp : P ∈ C.rowSites (C.m - 1)) :
    ∠ C.X P C.Y < π - C.φ := by
  rcases hp with rfl | hp
  · obtain ⟨ho, he⟩ := C.other_base_face
    rw [EuclideanGeometry.angle_comm]
    apply opposite_lt_of_endpoint
    · rw [orient_cyclic, orient_reverse, neg_ne_zero]
      exact ho.ne'
    · rw [EuclideanGeometry.angle_comm, he]
  · rw [Set.mem_singleton_iff.mp hp]
    exact opposite_lt_of_endpoint C.base_face.1.ne' C.base_face.2

theorem base_strict_fold (hp : P ∈ C.rowSites (C.m - 1)) :
    C.ω + ∠ C.X P C.Y < π := by
  rw [add_comm]
  exact (add_le_add le_rfl C.side.le_angle).trans_lt (lt_sub_iff_add_lt.mp (C.base_opposite_lt hp))

theorem prescribed_base_strict_fold : C.ω + ∠ C.X (C.B (C.m - 1)) C.Y < π :=
  C.base_strict_fold (C.B_mem_row _)

theorem base_strict_excess {D : Pt} {L : Pt →ᵃ[ℝ] ℝ} (hL : InterpolatesSqNorm L C.X C.Y D)
    (hD : 0 < orient C.X C.Y D) (hω : ∠ C.X D C.Y = C.ω)
    (hp : P ∈ C.rowSites (C.m - 1)) : L P < ‖P‖ ^ 2 := by
  have ho := C.orient_below_row C.side.count_pos (Nat.sub_lt C.side.count_pos Nat.one_pos) hp
  rw [C.A_m, C.B_m] at ho
  rw [hL.strict_fold_iff hD ho, hω]
  exact C.base_strict_fold hp

def dirA : Pt := -unitDir (C.α - C.φ)

def dirB : Pt := unitDir (C.α + C.φ)

@[simp] theorem norm_dirA : ‖C.dirA‖ = 1 := by rw [dirA, norm_neg, norm_unitDir]

@[simp] theorem norm_dirB : ‖C.dirB‖ = 1 := norm_unitDir _

theorem A_sub_Z (k : ℕ) : C.A k - C.Z = (k * C.h) • C.dirA := by
  rw [← neg_sub, C.Z_sub_A, dirA, smul_neg]

theorem leg_inner_lt_one : ⟪C.dirA, C.dirB⟫_ℝ < 1 := by
  apply (inner_lt_one_iff_real_of_norm_eq_one C.norm_dirA C.norm_dirB).mpr
  intro he
  have h := C.A_sub_Z C.m
  rw [C.A_m, he, dirB, ← C.B_sub_Z C.m, C.B_m] at h
  exact ne_of_orient_ne_zero C.orient_neg.ne (sub_left_inj.mp h)

private theorem leg_dot {u v : Pt} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ℝ) (hj : j = k ∨ j = k + 1) :
    ⟪(k * h) • u - (j * h) • v, ((k + 1 : ℕ) * h) • u - (j * h) • v⟫_ℝ =
      h ^ 2 * j * (2 * k + 1) * (1 - ⟪u, v⟫_ℝ) := by
  calc
    _ = h ^ 2 * ((k : ℝ) * (k + 1) + (j : ℝ) ^ 2 - j * (2 * k + 1) * ⟪u, v⟫_ℝ) := by
      simp only [Nat.cast_add, Nat.cast_one, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq u,
        real_inner_self_eq_norm_sq v, hu, hv, real_inner_comm u v]
      ring
    _ = _ := by rcases hj with rfl | rfl <;> push_cast <;> ring

theorem leg_dots (hj : j = k ∨ j = k + 1) :
    ⟪C.A k - C.B j, C.A (k + 1) - C.B j⟫_ℝ =
      C.h ^ 2 * j * (2 * k + 1) * (1 - ⟪C.dirA, C.dirB⟫_ℝ) ∧
    ⟪C.B k - C.A j, C.B (k + 1) - C.A j⟫_ℝ =
      C.h ^ 2 * j * (2 * k + 1) * (1 - ⟪C.dirA, C.dirB⟫_ℝ) := by
  constructor
  · rw [← sub_sub_sub_cancel_right (C.A k) (C.B j) C.Z,
      ← sub_sub_sub_cancel_right (C.A (k + 1)) (C.B j) C.Z, C.A_sub_Z, C.A_sub_Z, C.B_sub_Z]
    exact leg_dot C.norm_dirA C.norm_dirB C.h hj
  · rw [← sub_sub_sub_cancel_right (C.B k) (C.A j) C.Z,
      ← sub_sub_sub_cancel_right (C.B (k + 1)) (C.A j) C.Z, C.B_sub_Z, C.B_sub_Z, C.A_sub_Z,
      ← real_inner_comm C.dirA C.dirB]
    exact leg_dot C.norm_dirB C.norm_dirA C.h hj

theorem leg_dots_pos (hj : j = k ∨ j = k + 1) (hpos : 0 < j) :
    0 < ⟪C.A k - C.B j, C.A (k + 1) - C.B j⟫_ℝ ∧
    0 < ⟪C.B k - C.A j, C.B (k + 1) - C.A j⟫_ℝ := by
  obtain ⟨ha, hb⟩ := C.leg_dots hj
  rw [ha, hb, and_self]
  exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos C.step_pos) (Nat.cast_pos.mpr hpos))
    (by positivity)) (sub_pos.mpr C.leg_inner_lt_one)

theorem leg_orient_pos (hk : k < C.m) (hj : j = k ∨ j = k + 1) (hpos : 0 < j) :
    0 < orient (C.A (k + 1)) (C.A k) (C.B j) ∧
    0 < orient (C.B k) (C.B (k + 1)) (C.A j) := by
  rcases hj with hj | hj <;> subst j
  · have hk' : k ∈ Set.Ico 1 C.m := ⟨hpos, hk⟩
    rw [orient_cyclic (C.A (k + 1)), ← orient_cyclic (C.A k) (C.B k) (C.B (k + 1))]
    exact ⟨(C.trapezoid_pos hk').1, (C.other_trapezoid_pos hk').1⟩
  · rw [orient_swap (C.A (k + 1)), neg_pos,
      ← orient_cyclic (C.A (k + 1)) (C.B k) (C.B (k + 1))]
    exact ⟨C.orient_below_row hpos (Nat.lt_succ_self k) (C.A_mem_row k), C.upper_pos k⟩

private theorem acute_of_dot_pos {X Y P : Pt} (ho : 0 < orient X Y P)
    (hd : 0 < ⟪X - P, Y - P⟫_ℝ) : ∠ X P Y ∈ Set.Ioo 0 (π / 2) := by
  refine ⟨(oppositeAngle_mem_Ioo ho.ne').1, ?_⟩
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← not_le,
    ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]
  exact hd.not_ge

theorem leg_angles_acute (hk : k < C.m) (hj : j = k ∨ j = k + 1) (hpos : 0 < j) :
    ∠ (C.A (k + 1)) (C.B j) (C.A k) ∈ Set.Ioo 0 (π / 2) ∧
    ∠ (C.B k) (C.A j) (C.B (k + 1)) ∈ Set.Ioo 0 (π / 2) := by
  obtain ⟨ha, hb⟩ := C.leg_orient_pos hk hj hpos
  obtain ⟨da, db⟩ := C.leg_dots_pos hj hpos
  rw [real_inner_comm] at da
  exact ⟨acute_of_dot_pos ha da, acute_of_dot_pos hb db⟩

def pathOpposite (s : ℕ) : Pt :=
  if s < C.m then C.B (max 1 (C.m - (s + 1))) else C.A (s - C.m + 1)

theorem path_face (i : Fin (2 * C.m)) :
    0 < orient (C.path i) (C.path (i.val + 1)) (C.pathOpposite i) ∧
    ∠ (C.path i) (C.pathOpposite i) (C.path (i.val + 1)) ∈ Set.Ioo 0 (π / 2) := by
  obtain ⟨s, hs⟩ := i
  by_cases h : s < C.m
  · rw [pathOpposite, ite_eq_left h, C.path_first h.le, C.path_first h,
      show C.m - s = C.m - (s + 1) + 1 by omega]
    let k := C.m - (s + 1)
    have hk : k < C.m := by omega
    have hj : max 1 k = k ∨ max 1 k = k + 1 := by omega
    have hp : 0 < max 1 k := by omega
    exact ⟨(C.leg_orient_pos hk hj hp).1, (C.leg_angles_acute hk hj hp).1⟩
  · have hm : C.m ≤ s := le_of_not_gt h
    rw [pathOpposite, ite_eq_right h, C.path_second hm, C.path_second (by omega : C.m ≤ s + 1),
      show s + 1 - C.m = s - C.m + 1 by omega]
    have hk : s - C.m < C.m := by omega
    exact ⟨(C.leg_orient_pos hk (Or.inr rfl) (Nat.succ_pos _)).2,
      (C.leg_angles_acute hk (Or.inr rfl) (Nat.succ_pos _)).2⟩

end DelaunayDirect.DelaunayCompletion.StraightCap
