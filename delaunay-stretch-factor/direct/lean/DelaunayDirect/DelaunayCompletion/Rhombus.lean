module

public import DelaunayDirect.DelaunayCompletion.SortingRun
public import DelaunayDirect.DelaunayCompletion.FoldSimilarity
import Mathlib.Geometry.Euclidean.Triangle

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Real
open scoped EuclideanGeometry

structure Rhombus where
  X : Pt
  Y : Pt
  Z : Pt
  h : ℝ
  α : ℝ
  β : ℝ
  step_pos : 0 < h
  first : Y - X = h • unitDir α
  second : Z - Y = h • unitDir β
  drop : α - β ∈ Set.Ioo 0 (π / 2)

namespace Rhombus

variable (R : Rhombus)

def Y' : Pt := R.X + (R.Z - R.Y)

def δ : ℝ := R.α - R.β

theorem corner_eq : R.Y' = R.X + R.Z - R.Y := (add_sub_assoc _ _ _).symm

theorem swap_vectors : R.Y' - R.X = R.Z - R.Y ∧ R.Z - R.Y' = R.Y - R.X := by
  rw [Y', add_sub_cancel_left, add_comm R.X, ← sub_sub, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

theorem new_steps :
    R.Y' - R.X = R.h • unitDir R.β ∧ R.Z - R.Y' = R.h • unitDir R.α :=
  ⟨R.swap_vectors.1.trans R.second, R.swap_vectors.2.trans R.first⟩

theorem side_lengths :
    dist R.X R.Y = R.h ∧ dist R.Y R.Z = R.h ∧
    dist R.X R.Y' = R.h ∧ dist R.Y' R.Z = R.h :=
  ⟨dist_of_sub_eq_unitDir R.step_pos.le R.first, dist_of_sub_eq_unitDir R.step_pos.le R.second,
    dist_of_sub_eq_unitDir R.step_pos.le R.new_steps.1,
    dist_of_sub_eq_unitDir R.step_pos.le R.new_steps.2⟩

theorem drop_lt_pi : R.δ < π := R.drop.2.trans (half_lt_self pi_pos)

theorem det_eq : det₂ (R.Y - R.X) (R.Z - R.Y) = -(R.h ^ 2 * sin R.δ) := by
  rw [R.first, R.second, det₂_smul_left, det₂_unitDir_smul, ← neg_sub R.α R.β,
    sin_neg, ← mul_assoc, ← sq, mul_neg, δ]

theorem det_neg : det₂ (R.Y - R.X) (R.Z - R.Y) < 0 := by
  rw [R.det_eq, neg_lt_zero]
  exact mul_pos (sq_pos_of_pos R.step_pos) (sin_pos_of_pos_of_lt_pi R.drop.1 R.drop_lt_pi)

theorem face_areas :
    orient R.X R.Y' R.Y = -det₂ (R.Y - R.X) (R.Z - R.Y) ∧
    orient R.Y' R.Z R.Y = -det₂ (R.Y - R.X) (R.Z - R.Y) := by
  rw [orient_swap R.X, orient_eq_det₂, R.swap_vectors.1, orient_cyclic R.Y',
    orient_swap R.Z, orient_eq_det₂, ← neg_sub R.Z R.Y', ← neg_sub R.Z R.Y, R.swap_vectors.2]
  simp only [det₂, x, y, PiLp.neg_apply, neg_mul_neg, and_self]

theorem faces_pos : 0 < orient R.X R.Y' R.Y ∧ 0 < orient R.Y' R.Z R.Y := by
  rw [R.face_areas.1, R.face_areas.2, and_self, neg_pos]
  exact R.det_neg

theorem corner_right : orient R.X R.Y R.Y' < 0 ∧ orient R.Y R.Z R.Y' < 0 := by
  rw [orient_swap R.X, neg_lt_zero, orient_reverse R.Z, neg_lt_zero,
    ← orient_cyclic R.Y' R.Z R.Y]
  exact R.faces_pos

theorem diagonal_angles : ∠ R.Y R.X R.Y' = R.δ ∧ ∠ R.Y R.Z R.Y' = R.δ := by
  have hx : ∠ R.Y R.X R.Y' = R.δ := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, R.first, R.new_steps.1,
      InnerProductGeometry.angle_smul_left_of_pos _ _ R.step_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ R.step_pos,
      angle_unitDir, δ, arccos_cos R.drop.1.le R.drop_lt_pi.le]
  refine ⟨hx, ?_⟩
  rw [← hx, EuclideanGeometry.angle_comm R.Y R.Z]
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  rw [← neg_sub R.Z R.Y', ← neg_sub R.Z R.Y, InnerProductGeometry.angle_neg_neg,
    R.swap_vectors.2, R.swap_vectors.1]

private theorem isosceles_angles {A B C : Pt} {θ : ℝ} (hab : A ≠ B)
    (hd : dist A B = dist A C) (ha : ∠ B A C = θ) :
    ∠ A B C = (π - θ) / 2 ∧ ∠ A C B = (π - θ) / 2 := by
  have he := EuclideanGeometry.angle_eq_angle_of_dist_eq hd
  have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hab.symm
  rw [EuclideanGeometry.angle_comm B C A, EuclideanGeometry.angle_comm C A B, ha, he] at hs
  rw [he, and_self, eq_div_iff two_ne_zero, mul_two, eq_sub_iff_add_eq]
  exact hs

theorem side_angles :
    ∠ R.X R.Y' R.Y = (π - R.δ) / 2 ∧ ∠ R.Y R.Y' R.Z = (π - R.δ) / 2 ∧
    ∠ R.X R.Y R.Y' = (π - R.δ) / 2 ∧ ∠ R.Y' R.Y R.Z = (π - R.δ) / 2 := by
  obtain ⟨hxy, hyz, hxw, hwz⟩ := R.side_lengths
  rw [dist_comm] at hyz hwz
  obtain ⟨hx, hx'⟩ := isosceles_angles (dist_pos.mp (R.step_pos.trans_eq hxy.symm))
    (hxy.trans hxw.symm) R.diagonal_angles.1
  obtain ⟨hz, hz'⟩ := isosceles_angles (dist_pos.mp (R.step_pos.trans_eq hyz.symm))
    (hyz.trans hwz.symm) R.diagonal_angles.2
  rw [EuclideanGeometry.angle_comm R.Y R.Y' R.Z, EuclideanGeometry.angle_comm R.Y' R.Y R.Z]
  exact ⟨hx', hz', hx, hz⟩

theorem side_angle_acute : (π - R.δ) / 2 ∈ Set.Ioo 0 (π / 2) :=
  ⟨half_pos (sub_pos.mpr R.drop_lt_pi),
    div_lt_div_of_pos_right (sub_lt_self π R.drop.1) two_pos⟩

theorem diagonal_strict_fold : ∠ R.Y R.X R.Y' + ∠ R.Y R.Z R.Y' < π := by
  rw [R.diagonal_angles.1, R.diagonal_angles.2]
  exact (add_lt_add R.drop.2 R.drop.2).trans_eq (add_halves π)

variable {P Q : Pt}

theorem attaching_strict_folds (hp : ∠ R.X P R.Y ∈ Set.Ioo 0 (π / 2))
    (hq : ∠ R.Y Q R.Z ∈ Set.Ioo 0 (π / 2)) :
    ∠ R.X P R.Y + ∠ R.X R.Y' R.Y < π ∧ ∠ R.Y Q R.Z + ∠ R.Y R.Y' R.Z < π := by
  rw [R.side_angles.1, R.side_angles.2.1]
  exact ⟨(add_lt_add hp.2 R.side_angle_acute.2).trans_eq (add_halves π),
    (add_lt_add hq.2 R.side_angle_acute.2).trans_eq (add_halves π)⟩

theorem boundary_acute :
    ∠ R.X R.Y R.Y' ∈ Set.Ioo 0 (π / 2) ∧ ∠ R.Y' R.Y R.Z ∈ Set.Ioo 0 (π / 2) := by
  rw [R.side_angles.2.2.1, R.side_angles.2.2.2, and_self]
  exact R.side_angle_acute

variable {L K : Pt →ᵃ[ℝ] ℝ}

theorem diagonal_strict_excess (hL : InterpolatesSqNorm L R.Y' R.Z R.Y) : L R.X < ‖R.X‖ ^ 2 := by
  have hL' : InterpolatesSqNorm L R.Y R.Y' R.Z := ⟨hL.third, hL.first, hL.second⟩
  have hz : 0 < orient R.Y R.Y' R.Z := by
    rw [orient_cyclic]
    exact R.faces_pos.2
  have hx : orient R.Y R.Y' R.X < 0 := by
    rw [orient_reverse, neg_lt_zero, ← orient_cyclic R.X]
    exact R.faces_pos.1
  rw [hL'.strict_fold_iff hz hx, add_comm]
  exact R.diagonal_strict_fold

theorem attaching_strict_excess (hL : InterpolatesSqNorm L R.X R.Y P)
    (hK : InterpolatesSqNorm K R.Y R.Z Q) (hP : 0 < orient R.X R.Y P)
    (hQ : 0 < orient R.Y R.Z Q) (hp : ∠ R.X P R.Y ∈ Set.Ioo 0 (π / 2))
    (hq : ∠ R.Y Q R.Z ∈ Set.Ioo 0 (π / 2)) :
    L R.Y' < ‖R.Y'‖ ^ 2 ∧ K R.Y' < ‖R.Y'‖ ^ 2 := by
  rw [hL.strict_fold_iff hP R.corner_right.1, hK.strict_fold_iff hQ R.corner_right.2]
  exact R.attaching_strict_folds hp hq

end Rhombus

open SortingRun

variable {M : ℕ} {β : ℤ → ℝ} {rs xs ys : List ℤ} {r : ℤ} {h : ℝ} {X Y Z : Pt}

namespace SortingRun.Acute

def rhombus (ha : Acute M β rs) (step : rs = xs ++ r :: ys) (hh : 0 < h)
    (hu : Y - X = h • unitDir (replay M β xs r))
    (hv : Z - Y = h • unitDir (replay M β xs (r + 1))) : Rhombus :=
  ⟨X, Y, Z, h, _, _, hh, hu, hv, ha xs r ys step⟩

theorem exchanged_steps (ha : Acute M β rs) (step : rs = xs ++ r :: ys) (hM : 2 ≤ M)
    (hh : 0 < h) (hu : Y - X = h • unitDir (replay M β xs r))
    (hv : Z - Y = h • unitDir (replay M β xs (r + 1))) :
    let Y' := X + Z - Y
    let γ := replay M β (xs ++ [r])
    Y' - X = h • unitDir (γ r) ∧ Z - Y' = h • unitDir (γ (r + 1)) := by
  let R := ha.rhombus step hh hu hv
  dsimp only
  rw [replay_append, replay_cons, replay_nil, PeriodicSwap.exchange, Function.comp_apply,
    Function.comp_apply, PeriodicSwap.move_left, PeriodicSwap.move_right hM]
  have he := R.new_steps
  rw [R.corner_eq] at he
  exact he

end SortingRun.Acute

theorem SortingInvariant.exchanged_steps_add_mul (hs : SortingInvariant M β)
    (hr : Strict M β (xs ++ r :: ys)) (hh : 0 < h)
    (hu : Y - X = h • unitDir (replay M β xs r))
    (hv : Z - Y = h • unitDir (replay M β xs (r + 1))) (q : ℤ) :
    let Y' := X + Z - Y
    let γ := replay M β (xs ++ [r])
    Y' - X = h • unitDir (γ (r + q * M)) ∧ Z - Y' = h • unitDir (γ (r + 1 + q * M)) := by
  intro Y' γ
  have hr' : Strict M β ((xs ++ [r]) ++ ys) := by simpa using hr
  have turn := (hs.run (strict_append.mp hr').1).1.turn
  have per : Function.Periodic (fun k => unitDir (γ k)) (M : ℤ) := by
    intro k
    simp only [γ, turn, unitDir, cos_add_two_pi, sin_add_two_pi]
  have shift (k : ℤ) : unitDir (γ (k + q * M)) = unitDir (γ k) := per.int_mul q k
  rw [shift, shift]
  exact (hs.acute hr).exchanged_steps (xs := xs) (r := r) (ys := ys) rfl hs.two_le hh hu hv

end DelaunayDirect.DelaunayCompletion
