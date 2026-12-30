module

public import DelaunayDirect.UpperDirect.TerminalCyclicAngles
public import Mathlib.Analysis.Convex.Side
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

theorem OppositeArcs.cross {ι : Type*} [LinearOrder ι] {i j k l : ι}
    (ho : OppositeArcs i j k l) : OppositeArcs k l i j := by
  simp only [OppositeArcs, uIoo_eq_union, mem_union, mem_Ioo, mem_uIcc] at ho ⊢
  grind

section Separation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A B C F : V}

theorem sOppSide_of_angle_split (hb : ¬ Collinear ℝ ({B, A, C} : Set V))
    (hf : ¬ Collinear ℝ ({F, A, C} : Set V)) (hlt : ∠ B A F < π)
    (hs : ∠ B A F = ∠ B A C + ∠ C A F) : line[ℝ, A, C].SOppSide B F := by
  refine ⟨?_, fun h => hb (collinear_insert_of_mem_affineSpan_pair h),
    fun h => hf (collinear_insert_of_mem_affineSpan_pair h)⟩
  have hca := sub_ne_zero.mpr (ne₂₃_of_not_collinear hb).symm
  simp only [angle, vsub_eq_sub] at hlt hs
  have hm := ((InnerProductGeometry.angle_eq_angle_add_angle_iff hca).mp hs).resolve_left hlt.ne
  obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hm
  rw [NNReal.smul_def, NNReal.smul_def] at huv
  have hp : 0 < (u : ℝ) + v := by
    by_contra! hn
    have hu : (u : ℝ) = 0 := le_antisymm ((le_add_of_nonneg_right v.2).trans hn) u.2
    have hv : (v : ℝ) = 0 := le_antisymm ((le_add_of_nonneg_left u.2).trans hn) v.2
    exact hca (by simpa only [hu, hv, zero_smul, add_zero] using huv.symm)
  refine AffineSubspace.wOppSide_iff_exists_wbtw.mpr
    ⟨_, smul_vsub_vadd_mem_affineSpan_pair ((u : ℝ) + v)⁻¹ A C, mem_segment_iff_wbtw.mp ?_⟩
  refine mem_segment_iff_div.mpr ⟨u, v, u.2, v.2, hp, ?_⟩
  apply smul_right_injective _ hp.ne'
  dsimp only [vadd_eq_add, vsub_eq_sub]
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne', smul_add, smul_smul, mul_inv_cancel₀ hp.ne', one_smul,
    ← huv, smul_sub, smul_sub, add_smul]
  abel

theorem wOppSide_of_closed_marks {D Y W : V} (hop : line[ℝ, A, C].SOppSide B F)
    (hd : D ∈ line[ℝ, A, C]) (hy : Y ∈ segment ℝ A B) (hw : W ∈ segment ℝ D F) :
    line[ℝ, A, C].WOppSide Y W := by
  have h₁ := (mem_segment_iff_wbtw.mp hy).wSameSide₂₃ (left_mem_affineSpan_pair ℝ A C)
  have h₂ := (mem_segment_iff_wbtw.mp hw).wSameSide₃₂ hd
  exact (h₁.trans_sOppSide hop).trans_wSameSide h₂ hop.right_notMem

theorem exists_chord_mark_of_wOppSide {c Y W : V} {ρ : ℝ} (ha : A ∈ Metric.sphere c ρ)
    (hc : C ∈ Metric.sphere c ρ) (hac : A ≠ C) (hop : line[ℝ, A, C].WOppSide Y W)
    (hy : Y ∈ Metric.closedBall c ρ) (hw : W ∈ Metric.closedBall c ρ) :
    ∃ Z ∈ segment ℝ A C, Wbtw ℝ Y Z W := by
  obtain ⟨Z, hz, hb⟩ := AffineSubspace.wOppSide_iff_exists_wbtw.mp hop
  have hd := (convex_closedBall c ρ).mem_of_wbtw hb hy hw
  have hcol : Collinear ℝ ({A, Z, C} : Set V) := by
    rw [insert_comm]
    exact collinear_insert_of_mem_affineSpan_pair hz
  exact ⟨Z, (hcol.wbtw_of_dist_eq_of_dist_le (Metric.mem_sphere.mp ha)
    (Metric.mem_closedBall.mp hd) (Metric.mem_sphere.mp hc) hac).mem_segment, hb⟩

end Separation

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ} {ρ : ℝ}
  {i j A B C D E F : Fin (n + 1)}

namespace Ordered

variable (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
include hθ hρ

theorem angle_split_of_oppositeArcs (ho : OppositeArcs A C B F) :
    let v t := circleMap c ρ (θ t)
    ∠ (v B) (v A) (v F) = ∠ (v B) (v A) (v C) + ∠ (v C) (v A) (v F) := by
  let v t := circleMap c ρ (θ t)
  have hv := hθ.vertices_injective c hρ
  obtain ⟨hab, hac, _⟩ := ho.distinct
  have hu := angle_add_angle_add_angle_eq_pi (v C) (hv.ne hab)
  have hw := angle_add_angle_add_angle_eq_pi (v F) (hv.ne hac)
  have ht := angle_le_angle_add_angle (v C) (v F) (v A) (v B)
  rw [angle_comm (v C) (v B) (v A)] at hu
  rw [angle_comm (v F) (v C) (v B)] at ht
  refine le_antisymm (angle_le_angle_add_angle _ _ _ _) ?_
  linarith only [hu, hw, ht, hθ.angle_add_angle_eq_pi c hρ ho,
    hθ.angle_add_angle_eq_pi c hρ ho.cross]

theorem sOppSide_of_oppositeArcs (ho : OppositeArcs A C B F) :
    let v t := circleMap c ρ (θ t)
    line[ℝ, v A, v C].SOppSide (v B) (v F) := by
  obtain ⟨hab, hac, hbc⟩ := ho.distinct
  obtain ⟨haf, _, hfc⟩ := ho.symm.distinct
  exact sOppSide_of_angle_split (hθ.not_collinear c hρ hab.symm hbc hac)
    (hθ.not_collinear c hρ haf.symm hfc hac)
    (hθ.inscribedAngle_mem c hρ ho.cross.distinct.2.1 hab haf).2
    (hθ.angle_split_of_oppositeArcs c hρ ho)

theorem exists_diagonal_mark (hs : s(A, C) = s(D, E)) (ho : OppositeArcs A C B F)
    {Y W : ℂ} (hy : Y ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ B)))
    (hw : W ∈ segment ℝ (circleMap c ρ (θ D)) (circleMap c ρ (θ F))) :
    ∃ Z ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ C)), Wbtw ℝ Y Z W := by
  let v t := circleMap c ρ (θ t)
  have hd : v D ∈ line[ℝ, v A, v C] := by
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _
  have hop := wOppSide_of_closed_marks (hθ.sOppSide_of_oppositeArcs c hρ ho) hd hy hw
  have hball (t : Fin (n + 1)) := circleMap_mem_closedBall c hρ.le (θ t)
  exact exists_chord_mark_of_wOppSide (circleMap_mem_sphere c hρ.le (θ A))
    (circleMap_mem_sphere c hρ.le (θ C)) ((hθ.vertices_injective c hρ).ne ho.distinct.2.1) hop
    ((convex_closedBall c ρ).segment_subset (hball A) (hball B) hy)
    ((convex_closedBall c ρ).segment_subset (hball D) (hball F) hw)

theorem exists_strict_chord_intersection (ho : OppositeArcs A C B F) :
    let v t := circleMap c ρ (θ t)
    ∃ Z, Sbtw ℝ (v A) Z (v C) ∧ Sbtw ℝ (v B) Z (v F) := by
  obtain ⟨Z, hz, hbf⟩ := hθ.exists_diagonal_mark c hρ rfl ho
    (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hac := mem_segment_iff_wbtw.mp hz
  have h₁ := hθ.sOppSide_of_oppositeArcs c hρ ho
  have h₂ := hθ.sOppSide_of_oppositeArcs c hρ ho.cross
  exact ⟨Z, ⟨hac, ne_of_mem_of_not_mem hbf.mem_affineSpan h₂.left_notMem,
    ne_of_mem_of_not_mem hbf.mem_affineSpan h₂.right_notMem⟩,
    ⟨hbf, ne_of_mem_of_not_mem hac.mem_affineSpan h₁.left_notMem,
    ne_of_mem_of_not_mem hac.mem_affineSpan h₁.right_notMem⟩⟩

theorem comparison_two_faces_of_chord_bounds [NeZero n] (hh : SideBounds ρ θ h)
    {P x y : ℝ} {R : SideReading} (hr : OrientationIndependent R) (hc : TriangleComparison P R)
    (hi : s(A, B) = s(i, i + 1)) (hs : s(A, C) = s(D, E)) (hj : s(D, F) = s(j, j + 1))
    (ho : OppositeArcs A C B F)
    (hbc : |h C - h B| ≤ dist (circleMap c ρ (θ B)) (circleMap c ρ (θ C)))
    (hac : |h C - h A| ≤ dist (circleMap c ρ (θ A)) (circleMap c ρ (θ C)))
    (hef : |h F - h E| ≤ dist (circleMap c ρ (θ E)) (circleMap c ρ (θ F)))
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  obtain ⟨Z, hz, hb⟩ := hθ.exists_diagonal_mark c hρ hs ho
    (mark_mem_of_pair c ρ θ hi hx) (mark_mem_of_pair c ρ θ hj hy)
  exact hθ.comparison_two_faces_of_oppositeArcs c hρ hh hr hc hi hs hj ho hbc hac hef hx hy hz hb

end Ordered

end DelaunayDirect.TerminalRefinement
