module

public import DelaunayDirect.Basic
public import DelaunayDirect.UpperDirect.TerminalComparison
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set AffineMap EuclideanGeometry

theorem dist_lineMap_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X A B : E) (z : ℝ) :
    dist (lineMap A B z) X ^ 2 = (1 - z) * dist X A ^ 2 + z * dist X B ^ 2 -
      z * (1 - z) * dist A B ^ 2 := by
  rw [dist_comm _ X]
  simp only [dist_eq_norm, lineMap_apply_module, norm_sub_sq_real, norm_add_sq_real,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

theorem dist_lineMap_eq_of_sides {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X A B : E} {X' A' B' : F}
    (hXA : dist X' A' = dist X A) (hAB : dist A' B' = dist A B)
    (hXB : dist X' B' = dist X B) (z : ℝ) :
    dist (lineMap A' B' z) X' = dist (lineMap A B z) X := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_lineMap_sq, dist_lineMap_sq, hXA, hAB, hXB]

def triangleAngles (X A B : Point) : Fin 3 → ℝ :=
  ![0, 2 * ∠ X B A, 2 * ∠ X B A + 2 * ∠ A X B]

def triangleRadius (X A B : Point) : ℝ :=
  dist A B / sin (∠ A X B) / 2

def triangleVertex (X A B : Point) (i : Fin 3) : ℂ :=
  circleMap 0 (triangleRadius X A B) (triangleAngles X A B i)

def triangleGain (X A B : Point) : ℝ :=
  commonGain (triangleRadius X A B) (triangleAngles X A B)

variable {X A B : Point}

section Realization

variable (hn : ¬ Collinear ℝ ({X, A, B} : Set Point))
include hn

private theorem triangle_angle_sum : ∠ X B A + ∠ A X B + ∠ X A B = π := by
  rw [add_right_comm, ← angle_comm B A X]
  exact angle_add_angle_add_angle_eq_pi A (ne₁₃_of_not_collinear hn).symm

private theorem triangle_noncollinear_at_X : ¬ Collinear ℝ ({A, X, B} : Set Point) := by
  rwa [insert_comm A X]

theorem triangleAngles_ordered : Ordered (triangleAngles X A B) := by
  have hB : 0 < ∠ X B A := angle_pos_of_not_collinear (by rwa [pair_comm B A])
  have hX := angle_pos_of_not_collinear (triangle_noncollinear_at_X hn)
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
  · intro i
    fin_cases i
    · exact mul_pos two_pos hB
    · exact lt_add_of_pos_right _ (mul_pos two_pos hX)
  · change 2 * ∠ X B A + 2 * ∠ A X B < 0 + 2 * π
    linarith only [triangle_angle_sum hn, angle_pos_of_not_collinear hn]

theorem triangleRadius_pos : 0 < triangleRadius X A B :=
  half_pos (div_pos (dist_pos.mpr (ne₂₃_of_not_collinear hn))
    (sin_pos_of_not_collinear (triangle_noncollinear_at_X hn)))

theorem oppositeAngle_triangle :
    oppositeAngle (triangleAngles X A B) = ![∠ X B A, ∠ A X B, ∠ X A B] := by
  funext i
  fin_cases i
  · change (2 * ∠ X B A - 0) / 2 = ∠ X B A
    ring
  · change (2 * ∠ X B A + 2 * ∠ A X B - 2 * ∠ X B A) / 2 = ∠ A X B
    ring
  · change (0 + 2 * π - (2 * ∠ X B A + 2 * ∠ A X B)) / 2 = ∠ X A B
    linarith only [triangle_angle_sum hn]

theorem triangle_chord (i : Fin 3) :
    chord (triangleRadius X A B) (gap (triangleAngles X A B) i) =
      ![dist X A, dist A B, dist X B] i := by
  have hs := sin_pos_of_not_collinear (triangle_noncollinear_at_X hn)
  have h₀ := law_sin X B A
  rw [dist_comm B A, dist_comm A X] at h₀
  have h₂ := law_sin A X B
  rw [dist_comm B A, angle_comm B A X] at h₂
  change 2 * (dist A B / sin (∠ A X B) / 2) * sin (oppositeAngle (triangleAngles X A B) i) = _
  rw [oppositeAngle_triangle hn, mul_div_cancel₀ _ two_ne_zero, div_mul_eq_mul_div,
    div_eq_iff hs.ne']
  fin_cases i
  · exact (mul_comm _ _).trans (h₀.trans (mul_comm _ _))
  · rfl
  · exact (mul_comm _ _).trans (h₂.symm.trans (mul_comm _ _))

theorem triangle_sides :
    dist (triangleVertex X A B 0) (triangleVertex X A B 1) = dist X A ∧
    dist (triangleVertex X A B 1) (triangleVertex X A B 2) = dist A B ∧
    dist (triangleVertex X A B 0) (triangleVertex X A B 2) = dist X B := by
  have hd (i : Fin 3) :
      dist (triangleVertex X A B i) (triangleVertex X A B (i + 1)) =
        ![dist X A, dist A B, dist X B] i :=
    ((triangleAngles_ordered hn).dist_eq_chord 0 (triangleRadius_pos hn) i).trans
      (triangle_chord hn i)
  exact ⟨hd 0, hd 1, (dist_comm _ _).trans (hd 2)⟩

theorem triangle_angle :
    ∠ (triangleVertex X A B 1) (triangleVertex X A B 0) (triangleVertex X A B 2) = ∠ A X B :=
  ((triangleAngles_ordered hn).angle_eq_oppositeAngle 0 (triangleRadius_pos hn)
    (i := 1) (j := 0) (by decide) (by decide)).trans (congrFun (oppositeAngle_triangle hn) 1)

theorem sideBounds_triangle_iff (x a b : ℝ) :
    SideBounds (triangleRadius X A B) (triangleAngles X A B) ![x, a, b] ↔
      |a - x| ≤ dist X A ∧ |b - a| ≤ dist A B ∧ |b - x| ≤ dist X B := by
  unfold SideBounds
  simp_rw [triangle_chord hn]
  constructor
  · intro hh
    exact ⟨hh 0, hh 1, (abs_sub_comm b x).trans_le (hh 2)⟩
  · rintro ⟨h₀, h₁, h₂⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact (abs_sub_comm x b).trans_le h₂

theorem dist_triangle_mark (z : ℝ) :
    dist (mark 0 (triangleRadius X A B) (triangleAngles X A B) 1 z) (triangleVertex X A B 0) =
      dist (lineMap A B z) X := by
  obtain ⟨hXA, hAB, hXB⟩ := triangle_sides hn
  exact dist_lineMap_eq_of_sides hXA hAB hXB z

theorem exitAt_triangle_mark (R : SideReading) (a b z : ℝ) :
    exitAt R (triangleVertex X A B 0) (triangleVertex X A B 1) (triangleVertex X A B 2)
      (mark 0 (triangleRadius X A B) (triangleAngles X A B) 1 z) a b =
        exitAt R X A B (lineMap A B z) a b := by
  change exitAt R _ _ _ (lineMap (triangleVertex X A B 1) (triangleVertex X A B 2) z) a b = _
  rw [exitAt, exitAt, triangle_angle hn, dist_lineMap_left, dist_lineMap_left,
    (triangle_sides hn).2.1]

theorem triangleGain_pos : 0 < triangleGain X A B :=
  commonGain_pos (triangleRadius_pos hn) (triangleAngles_ordered hn)

end Realization

namespace PentagonComparison

variable {P : ℝ} {R : SideReading} (hc : PentagonComparison P R) (he : EndpointExact R)
variable (hn : ¬ Collinear ℝ ({X, A, B} : Set Point))
include hc he hn

theorem triangle_comparison_with_gain {x a b : ℝ}
    (hXA : |a - x| ≤ dist X A) (hAB : |b - a| ≤ dist A B) (hXB : |b - x| ≤ dist X B)
    {Y : Point} (hY : Y ∈ segment ℝ A B) :
    exitAt R X A B Y a b - x + triangleGain X A B ≤ P * dist Y X := by
  rw [segment_eq_image_lineMap] at hY
  obtain ⟨z, hz, rfl⟩ := hY
  rw [← exitAt_triangle_mark hn, ← dist_triangle_mark hn]
  exact hc.first_comparison_at he 0 (triangleRadius_pos hn) (triangleAngles_ordered hn)
    ((sideBounds_triangle_iff hn x a b).mpr ⟨hXA, hAB, hXB⟩) (lineMap_mem_segment ℝ _ _ hz)

end PentagonComparison

end DelaunayDirect.TerminalRefinement
