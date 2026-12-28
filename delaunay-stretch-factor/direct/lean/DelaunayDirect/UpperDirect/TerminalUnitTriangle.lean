module

public import DelaunayDirect.UpperDirect.TerminalClosedComparison
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set AffineMap EuclideanGeometry

variable {α ψ b c x y P : ℝ} {A B C : Point} {f : ℝ → ℝ → ℝ → ℝ}

def unitVertex (φ : ℝ) : ℂ := circleMap 0 (sin φ) φ

@[simp] theorem unitVertex_zero : unitVertex 0 = 0 := by
  simp [unitVertex, circleMap]

theorem dist_zero_unitVertex {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    dist 0 (unitVertex φ) = sin φ := by
  rw [dist_zero_left, unitVertex, norm_circleMap_zero,
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)]

theorem unitVertex_eq_circleMap (φ : ℝ) :
    unitVertex φ = circleMap (Complex.I / 2) (1 / 2) (2 * φ - π / 2) := by
  rw [← sub_left_inj (a := Complex.I / 2), circleMap_sub_center, unitVertex]
  apply Complex.ext
  · simp [circleMap_zero_re, cos_sub_pi_div_two, sin_two_mul]
    ring
  · simp [circleMap_zero_im, sin_sub_pi_div_two, cos_two_mul_eq_one_sub]
    ring

theorem dist_unitVertex (α ψ : ℝ) :
    dist (unitVertex α) (unitVertex ψ) = |sin (ψ - α)| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [dist_comm, dist_eq_norm, unitVertex_eq_circleMap, unitVertex_eq_circleMap,
    norm_circleMap_sub_circleMap_sq, sub_sub_sub_cancel_right, ← mul_sub,
    cos_two_mul_eq_one_sub, sq_abs]
  ring

theorem unitTriangle_sides (ha : 0 < α) (h : α < ψ) (hp : ψ < π) :
    dist 0 (unitVertex α) = sin α ∧
    dist (unitVertex α) (unitVertex ψ) = sin (ψ - α) ∧
    dist 0 (unitVertex ψ) = sin ψ := by
  refine ⟨dist_zero_unitVertex ⟨ha.le, (h.trans hp).le⟩, ?_,
    dist_zero_unitVertex ⟨(ha.trans h).le, hp.le⟩⟩
  rw [dist_unitVertex, abs_of_pos (sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
    ((sub_lt_self _ ha).trans hp))]

theorem unitTriangle_angles (ha : 0 < α) (h : α < ψ) (hp : ψ < π) :
    ∠ 0 (unitVertex ψ) (unitVertex α) = α ∧
    π - ∠ 0 (unitVertex α) (unitVertex ψ) = ψ ∧
    ∠ (unitVertex α) 0 (unitVertex ψ) = ψ - α := by
  let φ : Fin 3 → ℝ := ![0, α, ψ]
  let θ := fun i => 2 * φ i - π / 2
  have hθ : Ordered θ := by
    refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
    · intro i
      apply sub_lt_sub_right
      apply mul_lt_mul_of_pos_left _ two_pos
      fin_cases i
      · exact ha
      · exact h
    · change 2 * ψ - π / 2 < 2 * 0 - π / 2 + 2 * π
      linarith only [hp]
  have hang (i j : Fin 3) (hji : j ≠ i) (hji' : j ≠ i + 1) :
      ∠ (unitVertex (φ i)) (unitVertex (φ j)) (unitVertex (φ (i + 1))) =
        oppositeAngle θ i := by
    simp only [unitVertex_eq_circleMap]
    exact hθ.angle_eq_oppositeAngle _ (half_pos zero_lt_one) hji hji'
  have h₀ : ∠ (unitVertex 0) (unitVertex ψ) (unitVertex α) =
      (2 * α - π / 2 - (2 * 0 - π / 2)) / 2 := hang 0 2 (by decide) (by decide)
  have h₁ : ∠ (unitVertex α) (unitVertex 0) (unitVertex ψ) =
      (2 * ψ - π / 2 - (2 * α - π / 2)) / 2 := hang 1 0 (by decide) (by decide)
  have h₂ : ∠ (unitVertex ψ) (unitVertex α) (unitVertex 0) =
      (2 * 0 - π / 2 + 2 * π - (2 * ψ - π / 2)) / 2 := hang 2 1 (by decide) (by decide)
  rw [unitVertex_zero] at h₀ h₁ h₂
  rw [h₀, angle_comm 0 (unitVertex α), h₂, h₁]
  exact ⟨by ring, by ring, by ring⟩

theorem unitTriangle_not_collinear (ha : 0 < α) (h : α < ψ) (hp : ψ < π) :
    ¬ Collinear ℝ ({0, unitVertex α, unitVertex ψ} : Set ℂ) := by
  have hne {φ : ℝ} (hφ : φ ∈ Ioo 0 π) : unitVertex φ ≠ 0 :=
    circleMap_ne_center (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
  rw [insert_comm, collinear_iff_eq_or_eq_or_sin_eq_zero, (unitTriangle_angles ha h hp).2.2]
  exact not_or.mpr ⟨hne ⟨ha, h.trans hp⟩, not_or.mpr ⟨hne ⟨ha.trans h, hp⟩,
    (sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) ((sub_lt_self _ ha).trans hp)).ne'⟩⟩

theorem dist_affine_marks_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C : E) (x y : ℝ) :
    dist (lineMap A C y) (lineMap A B x) ^ 2 =
      x * (x - y) * dist A B ^ 2 + x * y * dist B C ^ 2 + y * (y - x) * dist A C ^ 2 := by
  rw [dist_lineMap_sq, dist_lineMap_sq, dist_lineMap_sq, dist_self, dist_comm C A, dist_comm C B]
  ring

def triangleDiameter (A B C : Point) : ℝ := 2 * triangleRadius A B C

section Normalization

variable (hn : ¬ Collinear ℝ ({A, B, C} : Set Point))
include hn

theorem triangleDiameter_pos : 0 < triangleDiameter A B C :=
  mul_pos two_pos (triangleRadius_pos hn)

theorem triangle_angle_gap : π - ∠ A B C - ∠ A C B = ∠ B A C := by
  have hs := angle_add_angle_add_angle_eq_pi B (ne₁₃_of_not_collinear hn).symm
  rw [angle_comm C B A] at hs
  linarith only [hs]

theorem triangle_reading_angles :
    0 < ∠ A C B ∧ ∠ A C B < π - ∠ A B C ∧ π - ∠ A B C < π := by
  refine ⟨angle_pos_of_not_collinear (by rwa [pair_comm C B]), sub_pos.mp ?_,
    sub_lt_self _ (angle_pos_of_not_collinear hn)⟩
  rw [triangle_angle_gap hn]
  exact angle_pos_of_not_collinear (by rwa [insert_comm B A])

theorem triangle_lengths :
    dist A B = triangleDiameter A B C * sin (∠ A C B) ∧
    dist B C = triangleDiameter A B C * sin (π - ∠ A B C - ∠ A C B) ∧
    dist A C = triangleDiameter A B C * sin (π - ∠ A B C) := by
  have hs (i : Fin 3) : ![dist A B, dist B C, dist A C] i =
      triangleDiameter A B C * sin (![∠ A C B, ∠ B A C, ∠ A B C] i) := by
    rw [← oppositeAngle_triangle hn]
    exact (triangle_chord hn i).symm
  rw [triangle_angle_gap hn, sin_pi_sub]
  exact ⟨hs 0, hs 1, hs 2⟩

theorem dist_triangle_marks (x y : ℝ) :
    dist (lineMap A C y) (lineMap A B x) = triangleDiameter A B C *
      dist (y • unitVertex (π - ∠ A B C)) (x • unitVertex (∠ A C B)) := by
  obtain ⟨ha, h, hp⟩ := triangle_reading_angles hn
  obtain ⟨hu, huv, hv⟩ := unitTriangle_sides ha h hp
  obtain ⟨hab, hbc, hac⟩ := triangle_lengths hn
  have hm (t : ℝ) (z : ℂ) : t • z = lineMap 0 z t := by simp [lineMap_apply_module]
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (triangleDiameter_pos hn).le dist_nonneg)).mp
  rw [hm, hm, dist_affine_marks_sq, mul_pow, dist_affine_marks_sq, hu, huv, hv, hab, hbc, hac]
  ring

theorem triangle_strict_labels_iff (b c : ℝ) :
    (|b| < dist A B ∧ |c - b| < dist B C ∧ |c| < dist A C) ↔
      |b / triangleDiameter A B C| < sin (∠ A C B) ∧
      |c / triangleDiameter A B C - b / triangleDiameter A B C| <
        sin (π - ∠ A B C - ∠ A C B) ∧
      |c / triangleDiameter A B C| < sin (π - ∠ A B C) := by
  obtain ⟨hab, hbc, hac⟩ := triangle_lengths hn
  have hd := triangleDiameter_pos hn
  rw [← sub_div]
  simp only [abs_div, abs_of_pos hd, div_lt_iff₀' hd, hab, hbc, hac]

end Normalization

theorem readSide_div_of_length {D L φ : ℝ} (hd : 0 < D) (hl : L = D * sin φ) (b z : ℝ) :
    readSide f L 0 b φ z / D = sin φ * f (readingParam φ) (b / D / sin φ) z := by
  rw [readSide, ofNormalized, sub_zero, zero_add, hl, ← div_div, mul_assoc,
    mul_div_cancel_left₀ _ hd.ne']

def UnitTriangleComparison (P : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃α ψ : ℝ⦄, 0 < α → α < ψ → ψ < π →
    ∀ ⦃b c : ℝ⦄, |b| < sin α → |c - b| < sin (ψ - α) → |c| < sin ψ →
    ∀ ⦃x y : ℝ⦄, x ∈ Ioo 0 1 → y ∈ Ioo 0 1 →
      sin ψ * f (readingParam ψ) (c / sin ψ) y -
        sin α * f (readingParam α) (b / sin α) x ≤
          P * dist (y • unitVertex ψ) (x • unitVertex α)

theorem UnitTriangleComparison.interior (hc : UnitTriangleComparison P f) :
    InteriorTriangleComparison P (readSide f) := by
  intro A B C hn b c hab hbc hac x y hx hy
  obtain ⟨ha, h, hp⟩ := triangle_reading_angles hn
  obtain ⟨hb, hcb, hc'⟩ := (triangle_strict_labels_iff hn b c).mp ⟨hab, hbc, hac⟩
  obtain ⟨hAB, _, hAC⟩ := triangle_lengths hn
  have hd := triangleDiameter_pos hn
  rw [← div_le_div_iff_of_pos_right hd, sub_div, readSide_div_of_length hd hAC,
    readSide_div_of_length hd hAB, dist_triangle_marks hn, mul_left_comm P,
    mul_div_cancel_left₀ _ hd.ne']
  exact hc ha h hp hb hcb hc' hx hy

theorem InteriorTriangleComparison.complex {R : SideReading} (hc : InteriorTriangleComparison P R)
    {A B C : ℂ} (hn : ¬ Collinear ℝ ({A, B, C} : Set ℂ))
    (hab : |b| < dist A B) (hbc : |c - b| < dist B C) (hac : |c| < dist A C)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    R (dist A C) 0 c (π - ∠ A B C) y - R (dist A B) 0 b (∠ A C B) x ≤
      P * dist (lineMap A C y) (lineMap A B x) := by
  let e : ℂ →ᵃⁱ[ℝ] Point := Complex.orthonormalBasisOneI.repr.toLinearIsometry.toAffineIsometry
  have hn' : ¬ Collinear ℝ ({e A, e B, e C} : Set Point) := by
    simpa only [collinear_iff_eq_or_eq_or_sin_eq_zero, e.map_eq_iff, e.angle_map] using hn
  have hm (U V : ℂ) (t : ℝ) : lineMap (e U) (e V) t = e (lineMap U V t) :=
    (e.toAffineMap.apply_lineMap U V t).symm
  have h := hc hn' (hab.trans_eq (e.dist_map A B).symm) (hbc.trans_eq (e.dist_map B C).symm)
    (hac.trans_eq (e.dist_map A C).symm) hx hy
  simpa only [hm, e.dist_map, e.angle_map] using h

theorem InteriorTriangleComparison.unitTriangle (hc : InteriorTriangleComparison P (readSide f)) :
    UnitTriangleComparison P f := by
  intro α ψ ha h hp b c hab hbc hac x y hx hy
  obtain ⟨hu, huv, hv⟩ := unitTriangle_sides ha h hp
  obtain ⟨hin, hout, _⟩ := unitTriangle_angles ha h hp
  have H := hc.complex (unitTriangle_not_collinear ha h hp) (hab.trans_eq hu.symm)
    (hbc.trans_eq huv.symm) (hac.trans_eq hv.symm) hx hy
  simpa only [hu, hv, hin, hout, readSide, ofNormalized, sub_zero, zero_add,
    lineMap_apply_module, smul_zero] using H

theorem interiorTriangleComparison_iff_unit :
    InteriorTriangleComparison P (readSide f) ↔ UnitTriangleComparison P f :=
  ⟨InteriorTriangleComparison.unitTriangle, UnitTriangleComparison.interior⟩

theorem ReadingLocallyLipschitz.triangleComparison_iff_unit (hf : ReadingLocallyLipschitz f) :
    TriangleComparison P (readSide f) ↔ UnitTriangleComparison P f :=
  hf.triangleComparison_iff_interior.trans interiorTriangleComparison_iff_unit

end DelaunayDirect.TerminalRefinement
