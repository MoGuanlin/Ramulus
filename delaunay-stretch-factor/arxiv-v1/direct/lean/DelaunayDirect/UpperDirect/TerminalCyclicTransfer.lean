module

public import DelaunayDirect.UpperDirect.TerminalRemainder
import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

variable {R : SideReading} {P : ℝ}

def entryAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : SideReading) (X A B Y : E) (a b : ℝ) : ℝ :=
  R (dist A B) a b (∠ A X B) (dist Y A / dist A B)

theorem TriangleComparison.complex (hc : TriangleComparison P R)
    {A B C : ℂ} (hn : ¬ Collinear ℝ ({A, B, C} : Set ℂ))
    {a b c : ℝ} (hAB : |b - a| ≤ dist A B) (hBC : |c - b| ≤ dist B C)
    (hAC : |c - a| ≤ dist A C) {Y Z : ℂ} (hy : Y ∈ segment ℝ A B)
    (hz : Z ∈ segment ℝ A C) :
    exitAt R B A C Z a c - entryAt R C A B Y a b ≤ P * dist Z Y := by
  let e : ℂ →ᵃⁱ[ℝ] Point := Complex.orthonormalBasisOneI.repr.toLinearIsometry.toAffineIsometry
  have hn' : ¬ Collinear ℝ ({e A, e B, e C} : Set Point) := by
    simpa only [collinear_iff_eq_or_eq_or_sin_eq_zero, e.map_eq_iff, e.angle_map] using hn
  have hseg {U V W : ℂ} (hw : W ∈ segment ℝ U V) : e W ∈ segment ℝ (e U) (e V) :=
    ((mem_segment_iff_wbtw.mp hw).map e.toAffineMap).mem_segment
  have h := hc hn' (hAB.trans_eq (e.dist_map A B).symm) (hBC.trans_eq (e.dist_map B C).symm)
    (hAC.trans_eq (e.dist_map A C).symm) (hseg hy) (hseg hz)
  simpa only [exitAt, entryAt, e.dist_map, e.angle_map] using h

section Reversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B Y : E}

theorem chord_fractions (hne : A ≠ B) (hy : Y ∈ segment ℝ A B) :
    dist Y A / dist A B ∈ Icc (0 : ℝ) 1 ∧
    dist Y B / dist B A = 1 - dist Y A / dist A B := by
  have hd := dist_pos.mpr hne
  have he := dist_add_dist_of_mem_segment hy
  refine ⟨⟨div_nonneg dist_nonneg dist_nonneg, (div_le_one hd).mpr ?_⟩, ?_⟩
  · rw [dist_comm Y, ← he]
    exact le_add_of_nonneg_right dist_nonneg
  · rw [dist_comm B, one_sub_div hd.ne', dist_comm Y A, eq_sub_of_add_eq' he]

theorem OrientationIndependent.reverse_at (hr : OrientationIndependent R)
    (hne : A ≠ B) {a b φ : ℝ} (hab : |b - a| ≤ dist A B) (hφ : φ ∈ Ioo 0 π)
    (hy : Y ∈ segment ℝ A B) :
    R (dist B A) b a φ (dist Y B / dist B A) =
      R (dist A B) a b φ (dist Y A / dist A B) := by
  obtain ⟨hf, hrev⟩ := chord_fractions hne hy
  rw [hrev, dist_comm B]
  exact hr (dist_pos.mpr hne) hab hφ hf

end Reversal

section Diagonal

variable {ι : Type*} {v : ι → ℂ} {h : ι → ℝ} {A B C D E F : ι} {Y Z W : ℂ}

structure TriangleBounds (v : ι → ℂ) (h : ι → ℝ) (A B C : ι) : Prop where
  noncollinear : ¬ Collinear ℝ ({v A, v B, v C} : Set ℂ)
  ab : |h B - h A| ≤ dist (v A) (v B)
  bc : |h C - h B| ≤ dist (v B) (v C)
  ac : |h C - h A| ≤ dist (v A) (v C)

theorem segment_eq_of_pair (v : ι → ℂ) (hs : s(A, C) = s(D, E)) :
    segment ℝ (v A) (v C) = segment ℝ (v D) (v E) := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_symm ℝ _ _

theorem TriangleBounds.distinct (hu : TriangleBounds v h A B C) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C :=
  ⟨fun e => ne₁₂_of_not_collinear hu.noncollinear (congrArg v e),
   fun e => ne₁₃_of_not_collinear hu.noncollinear (congrArg v e),
   fun e => ne₂₃_of_not_collinear hu.noncollinear (congrArg v e)⟩

theorem TriangleBounds.comparison (hu : TriangleBounds v h A B C)
    (hc : TriangleComparison P R) (hy : Y ∈ segment ℝ (v A) (v B))
    (hz : Z ∈ segment ℝ (v A) (v C)) :
    exitAt R (v B) (v A) (v C) Z (h A) (h C) -
      entryAt R (v C) (v A) (v B) Y (h A) (h B) ≤ P * dist Z Y :=
  hc.complex hu.noncollinear hu.ab hu.bc hu.ac hy hz

theorem OrientationIndependent.diagonal_eq (hr : OrientationIndependent R)
    (hn : ¬ Collinear ℝ ({v A, v B, v C} : Set ℂ)) (hac : |h C - h A| ≤ dist (v A) (v C))
    (hs : s(A, C) = s(D, E))
    (ht : ∠ (v A) (v B) (v C) + ∠ (v D) (v F) (v E) = π)
    (hz : Z ∈ segment ℝ (v A) (v C)) :
    exitAt R (v B) (v A) (v C) Z (h A) (h C) =
      entryAt R (v F) (v D) (v E) Z (h D) (h E) := by
  rw [exitAt, entryAt, eq_sub_of_add_eq' ht]
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hr.reverse_at (ne₁₃_of_not_collinear hn) hac
      ⟨sub_pos.mpr (angle_lt_pi_of_not_collinear hn),
        sub_lt_self _ (angle_pos_of_not_collinear hn)⟩ hz).symm

theorem comparison_trans {a b c : ℝ} (hb : Wbtw ℝ Y Z W)
    (h₁ : b - a ≤ P * dist Z Y) (h₂ : c - b ≤ P * dist W Z) :
    c - a ≤ P * dist W Y := by
  simpa only [sub_add_sub_cancel, ← mul_add, hb.symm.dist_add_dist] using add_le_add h₂ h₁

theorem TriangleComparison.across_diagonal (hc : TriangleComparison P R)
    (hr : OrientationIndependent R) (hu : TriangleBounds v h A B C)
    (hv : TriangleBounds v h D E F) (hs : s(A, C) = s(D, E))
    (ht : ∠ (v A) (v B) (v C) + ∠ (v D) (v F) (v E) = π)
    (hy : Y ∈ segment ℝ (v A) (v B)) (hz : Z ∈ segment ℝ (v A) (v C))
    (hw : W ∈ segment ℝ (v D) (v F)) (hb : Wbtw ℝ Y Z W) :
    exitAt R (v E) (v D) (v F) W (h D) (h F) -
      entryAt R (v C) (v A) (v B) Y (h A) (h B) ≤ P * dist W Y := by
  have h₁ := hu.comparison hc hy hz
  rw [hr.diagonal_eq hu.noncollinear hu.ac hs ht hz] at h₁
  exact comparison_trans hb h₁ (hv.comparison hc ((segment_eq_of_pair v hs) ▸ hz) hw)

end Diagonal

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ} {i j A B C D E F : Fin (n + 1)}
  {ρ x y : ℝ}

theorem mark_mem_of_pair (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ)
    (hs : s(A, B) = s(i, i + 1)) (hx : x ∈ Icc 0 1) :
    mark c ρ θ i x ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ B)) := by
  rw [segment_eq_of_pair (fun k => circleMap c ρ (θ k)) hs]
  exact lineMap_mem_segment ℝ _ _ hx

namespace Ordered

variable (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
include hθ hρ

theorem angle_eq_oppositeAngle_of_pair (hs : s(A, B) = s(i, i + 1))
    (hCA : C ≠ A) (hCB : C ≠ B) :
    ∠ (circleMap c ρ (θ A)) (circleMap c ρ (θ C)) (circleMap c ρ (θ B)) =
      oppositeAngle θ i := by
  rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> subst A B
  · exact hθ.angle_eq_oppositeAngle c hρ hCA hCB
  · rw [angle_comm]
    exact hθ.angle_eq_oppositeAngle c hρ hCB hCA

variable [NeZero n]

variable (hh : SideBounds ρ θ h) (hr : OrientationIndependent R)
include hh hr

theorem reading_at_mark (hs : s(A, B) = s(i, i + 1)) (hx : x ∈ Icc 0 1)
    {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    let v k := circleMap c ρ (θ k)
    R (dist (v A) (v B)) (h A) (h B) φ (dist (mark c ρ θ i x) (v A) / dist (v A) (v B)) =
      sideValue R ρ θ h i φ x := by
  dsimp only
  have hd := hθ.dist_eq_chord c hρ i
  have hne := dist_pos.mp ((chord_pos hρ (hθ.gap_mem i)).trans_eq hd.symm)
  have hrev := hr.reverse_at hne ((hθ.sideBounds_iff c hρ h).mp hh i) hφ
    (mark_mem_of_pair c ρ θ rfl hx)
  rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> subst A B
  · rw [hθ.fraction_mark c hρ i hx, hd]
    rfl
  · rw [hrev, hθ.fraction_mark c hρ i hx, hd]
    rfl

theorem readings_mark (hs : s(A, B) = s(i, i + 1))
    (hCA : C ≠ A) (hCB : C ≠ B) (hx : x ∈ Icc 0 1) :
    let v k := circleMap c ρ (θ k)
    let Y := mark c ρ θ i x
    entryAt R (v C) (v A) (v B) Y (h A) (h B) = sideValue R ρ θ h i (oppositeAngle θ i) x ∧
    exitAt R (v C) (v A) (v B) Y (h A) (h B) = sideValue R ρ θ h i (π - oppositeAngle θ i) x := by
  dsimp only [entryAt, exitAt]
  rw [hθ.angle_eq_oppositeAngle_of_pair c hρ hs hCA hCB]
  have ha := hθ.oppositeAngle_mem i
  exact ⟨hθ.reading_at_mark c hρ hh hr hs hx ha,
    hθ.reading_at_mark c hρ hh hr hs hx ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩⟩

variable (hc : TriangleComparison P R)
include hc

theorem comparison_one_face (hu : TriangleBounds (fun k => circleMap c ρ (θ k)) h A B C)
    (hi : s(A, B) = s(i, i + 1)) (hj : s(A, C) = s(j, j + 1))
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  obtain ⟨hab, hac, hbc⟩ := hu.distinct
  rw [← (hθ.readings_mark c hρ hh hr hi hac.symm hbc.symm hx).1,
    ← (hθ.readings_mark c hρ hh hr hj hab.symm hbc hy).2]
  exact hu.comparison hc (mark_mem_of_pair c ρ θ hi hx) (mark_mem_of_pair c ρ θ hj hy)

theorem comparison_two_faces (hu : TriangleBounds (fun k => circleMap c ρ (θ k)) h A B C)
    (hv : TriangleBounds (fun k => circleMap c ρ (θ k)) h D E F)
    (hi : s(A, B) = s(i, i + 1)) (hs : s(A, C) = s(D, E)) (hj : s(D, F) = s(j, j + 1))
    (ht : let v k := circleMap c ρ (θ k)
          ∠ (v A) (v B) (v C) + ∠ (v D) (v F) (v E) = π)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) {Z : ℂ}
    (hz : Z ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ C)))
    (hb : Wbtw ℝ (mark c ρ θ i x) Z (mark c ρ θ j y)) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  obtain ⟨_, hac, hbc⟩ := hu.distinct
  obtain ⟨hde, _, hef⟩ := hv.distinct
  rw [← (hθ.readings_mark c hρ hh hr hi hac.symm hbc.symm hx).1,
    ← (hθ.readings_mark c hρ hh hr hj hde.symm hef hy).2]
  exact hc.across_diagonal hr hu hv hs ht (mark_mem_of_pair c ρ θ hi hx) hz
    (mark_mem_of_pair c ρ θ hj hy) hb

end Ordered

end DelaunayDirect.TerminalRefinement
