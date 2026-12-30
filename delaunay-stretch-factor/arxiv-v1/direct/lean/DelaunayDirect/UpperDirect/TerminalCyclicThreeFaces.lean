module

public import DelaunayDirect.UpperDirect.TerminalCyclicSeparation

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

theorem OppositeArcs.extend {ι : Type*} [LinearOrder ι] {D E B F K : ι}
    (h₁ : OppositeArcs D E B F) (h₂ : OppositeArcs D F E K) :
    OppositeArcs D E B K := by
  simp only [OppositeArcs, uIoo_eq_union, mem_union, mem_Ioo, mem_uIcc] at h₁ h₂ ⊢
  grind

theorem convex_wOppSide {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : AffineSubspace ℝ V} {x p : V} (hx : x ∉ s) (hp : p ∈ s) :
    Convex ℝ {y | s.WOppSide x y} := by
  rw [AffineSubspace.setOfPred_wOppSide_eq_image2 hx hp, ← Set.image_prod]
  exact ((convex_Iic (0 : ℝ)).prod s.convex).linear_image
    ((LinearMap.fst ℝ ℝ V).smulRight (x - p) + LinearMap.snd ℝ ℝ V)

namespace Ordered

variable {n : ℕ} {θ : Fin (n + 1) → ℝ} {ρ : ℝ}
  {A B C D E F G H K : Fin (n + 1)} (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
include hθ hρ

theorem wOppSide_of_three_faces (hs : s(A, C) = s(D, E)) (ht : s(D, F) = s(G, H))
    (ho₁ : OppositeArcs A C B F) (ho₂ : OppositeArcs D F E K)
    {Y W : ℂ} (hy : Y ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ B)))
    (hw : W ∈ segment ℝ (circleMap c ρ (θ G)) (circleMap c ρ (θ K))) :
    let v t := circleMap c ρ (θ t)
    line[ℝ, v A, v C].WOppSide Y W := by
  let v t := circleMap c ρ (θ t)
  have ha := left_mem_affineSpan_pair ℝ (v A) (v C)
  have hd : v D ∈ segment ℝ (v A) (v C) := by
    rw [segment_eq_of_pair v hs]
    exact left_mem_segment _ _ _
  have hg : v G ∈ segment ℝ (v D) (v F) := by
    rw [segment_eq_of_pair v ht]
    exact left_mem_segment _ _ _
  have hf := hθ.sOppSide_of_oppositeArcs c hρ ho₁
  have hk := hθ.sOppSide_of_oppositeArcs c hρ (((ho₁.of_pair hs).extend ho₂).of_pair hs.symm)
  have hconv := convex_wOppSide hf.left_notMem ha
  have hbd := AffineSubspace.wOppSide_of_right_mem (v B) (mem_segment_iff_wbtw.mp hd).mem_affineSpan
  have hbg := hconv.segment_subset hbd hf.wOppSide hg
  have hbw := hconv.segment_subset hbg hk.wOppSide hw
  exact ((mem_segment_iff_wbtw.mp hy).wSameSide₂₃ ha).trans_wOppSide hbw hf.left_notMem

theorem exists_two_diagonal_marks (hs : s(A, C) = s(D, E)) (ht : s(D, F) = s(G, H))
    (ho₁ : OppositeArcs A C B F) (ho₂ : OppositeArcs D F E K)
    {Y W : ℂ} (hy : Y ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ B)))
    (hw : W ∈ segment ℝ (circleMap c ρ (θ G)) (circleMap c ρ (θ K))) :
    let v t := circleMap c ρ (θ t)
    ∃ Z ∈ segment ℝ (v A) (v C), ∃ T ∈ segment ℝ (v D) (v F),
      Wbtw ℝ Y Z W ∧ Wbtw ℝ Z T W := by
  let v t := circleMap c ρ (θ t)
  have hop := hθ.wOppSide_of_three_faces c hρ hs ht ho₁ ho₂ hy hw
  have hball (t : Fin (n + 1)) := circleMap_mem_closedBall c hρ.le (θ t)
  obtain ⟨Z, hz, hb⟩ := exists_chord_mark_of_wOppSide
    (circleMap_mem_sphere c hρ.le (θ A)) (circleMap_mem_sphere c hρ.le (θ C))
    ((hθ.vertices_injective c hρ).ne ho₁.distinct.2.1) hop
    ((convex_closedBall c ρ).segment_subset (hball A) (hball B) hy)
    ((convex_closedBall c ρ).segment_subset (hball G) (hball K) hw)
  obtain ⟨T, hT, hb'⟩ := hθ.exists_diagonal_mark c hρ ht ho₂ ((segment_eq_of_pair v hs) ▸ hz) hw
  exact ⟨Z, hz, T, hT, hb, hb'⟩

end Ordered

variable {P : ℝ} {R : SideReading}

theorem TriangleComparison.across_two_diagonals {ι : Type*} {v : ι → ℂ} {h : ι → ℝ}
    {A B C D E F G H K : ι} {Y Z T W : ℂ} (hc : TriangleComparison P R)
    (hr : OrientationIndependent R) (hu : TriangleBounds v h A B C)
    (hv : TriangleBounds v h D E F) (hw : TriangleBounds v h G H K)
    (hs : s(A, C) = s(D, E)) (ht : s(D, F) = s(G, H))
    (hα : ∠ (v A) (v B) (v C) + ∠ (v D) (v F) (v E) = π)
    (hβ : ∠ (v D) (v E) (v F) + ∠ (v G) (v K) (v H) = π)
    (hY : Y ∈ segment ℝ (v A) (v B)) (hZ : Z ∈ segment ℝ (v A) (v C))
    (hT : T ∈ segment ℝ (v D) (v F)) (hW : W ∈ segment ℝ (v G) (v K))
    (hb : Wbtw ℝ Y Z W) (hb' : Wbtw ℝ Z T W) :
    exitAt R (v H) (v G) (v K) W (h G) (h K) -
      entryAt R (v C) (v A) (v B) Y (h A) (h B) ≤ P * dist W Y := by
  have h₁ := hu.comparison hc hY hZ
  rw [hr.diagonal_eq hu.noncollinear hu.ac hs hα hZ] at h₁
  exact comparison_trans hb h₁ (hc.across_diagonal hr hv hw ht hβ
    ((segment_eq_of_pair v hs) ▸ hZ) hT hW hb')

theorem Ordered.comparison_three_faces_of_chord_bounds {n : ℕ} [NeZero n]
    {θ h : Fin (n + 1) → ℝ} {ρ x y : ℝ} {i j A B C D E F G H K : Fin (n + 1)}
    (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ) (hh : SideBounds ρ θ h)
    (hr : OrientationIndependent R) (hc : TriangleComparison P R)
    (hi : s(A, B) = s(i, i + 1)) (hs : s(A, C) = s(D, E)) (ht : s(D, F) = s(G, H))
    (hj : s(G, K) = s(j, j + 1)) (ho₁ : OppositeArcs A C B F) (ho₂ : OppositeArcs D F E K)
    (hbc : |h C - h B| ≤ dist (circleMap c ρ (θ B)) (circleMap c ρ (θ C)))
    (hac : |h C - h A| ≤ dist (circleMap c ρ (θ A)) (circleMap c ρ (θ C)))
    (hef : |h F - h E| ≤ dist (circleMap c ρ (θ E)) (circleMap c ρ (θ F)))
    (hdf : |h F - h D| ≤ dist (circleMap c ρ (θ D)) (circleMap c ρ (θ F)))
    (hhk : |h K - h H| ≤ dist (circleMap c ρ (θ H)) (circleMap c ρ (θ K)))
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  let v t := circleMap c ρ (θ t)
  obtain ⟨hAB, hAC, hBC⟩ := ho₁.distinct
  obtain ⟨hDE, hDF, hEF⟩ := ho₂.distinct
  obtain ⟨hGK, hGH, hKH⟩ := (ho₂.symm.of_pair ht).distinct
  have hu : TriangleBounds v h A B C :=
    ⟨hθ.not_collinear c hρ hAB hAC hBC, hθ.side_bound_of_pair c hρ hh hi, hbc, hac⟩
  have hv : TriangleBounds v h D E F :=
    ⟨hθ.not_collinear c hρ hDE hDF hEF, label_bound_of_pair v hs hac, hef, hdf⟩
  have hw : TriangleBounds v h G H K :=
    ⟨hθ.not_collinear c hρ hGH hGK hKH.symm, label_bound_of_pair v ht hdf, hhk,
      hθ.side_bound_of_pair c hρ hh hj⟩
  have hY := mark_mem_of_pair c ρ θ hi hx
  have hW := mark_mem_of_pair c ρ θ hj hy
  obtain ⟨Z, hz, T, hT, hb, hb'⟩ := hθ.exists_two_diagonal_marks c hρ hs ht ho₁ ho₂ hY hW
  rw [← (hθ.readings_mark c hρ hh hr hi hAC.symm hBC.symm hx).1,
    ← (hθ.readings_mark c hρ hh hr hj hGH.symm hKH.symm hy).2]
  exact hc.across_two_diagonals hr hu hv hw hs ht
    (hθ.angle_add_angle_eq_pi_of_pair c hρ hs ho₁)
    (hθ.angle_add_angle_eq_pi_of_pair c hρ ht ho₂) hY hz hT hW hb hb'

end DelaunayDirect.TerminalRefinement
