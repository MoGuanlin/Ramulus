module

public import DelaunayDirect.UpperDirect.TerminalIncidentTriangle
public import DelaunayDirect.UpperDirect.TerminalHinge
import Mathlib.Analysis.Convex.StrictConvexBetween

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open AffineMap EuclideanGeometry Set

private theorem exists_side_on_line {A B Y Z Q : Point} (hy : Sbtw ℝ A Y B)
    (hs : line[ℝ, A, B].SSameSide Z Q) :
    ∃ W ∈ line[ℝ, Y, Q], line[ℝ, A, B].SSameSide W Q ∧
      (W = Z ∨ Sbtw ℝ A W Z ∨ Sbtw ℝ B W Z) := by
  have hY := left_mem_affineSpan_pair ℝ Y Q
  have hA : A ∉ line[ℝ, Y, Q] := by
    intro ha
    have hb := AffineSubspace.right_mem_of_wbtw hy.wbtw ha hY hy.left_ne
    apply hs.right_notMem
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hy.left_ne_right]
    exact right_mem_affineSpan_pair _ _ _
  have hop := hy.sOppSide_of_notMem_of_mem hA hY
  have hyq : Y ≠ Q := fun he => hs.right_notMem (he ▸ hy.wbtw.mem_affineSpan)
  have hside {V W : Point} (hv : V ∈ line[ℝ, A, B]) (hw : Sbtw ℝ V W Z) :
      line[ℝ, A, B].SSameSide W Q := by
    obtain ⟨t, ht, rfl⟩ := hw.mem_image_Ioo
    exact (AffineSubspace.sSameSide_lineMap_left hv hs.left_notMem ht.1).trans hs
  by_cases hz : Z ∈ line[ℝ, Y, Q]
  · exact ⟨Z, hz, hs, Or.inl rfl⟩
  rcases sSameSide_or_sOppSide hyq hA hz with haz | haz
  · obtain ⟨W, hw, hbz⟩ := (hop.symm.trans_sSameSide haz).exists_sbtw
    exact ⟨W, hw, hside (right_mem_affineSpan_pair _ _ _) hbz, Or.inr (Or.inr hbz)⟩
  · obtain ⟨W, hw, haw⟩ := haz.exists_sbtw
    exact ⟨W, hw, hside (left_mem_affineSpan_pair _ _ _) haw, Or.inr (Or.inl haw)⟩

variable {S : Finset Point} {D : LegalDelaunay S} {X Q A B Z : S} {Y : Point}

namespace IncidentTriangle

theorem exists_exit (h : IncidentTriangle D A B Q Z)
    (hy : Sbtw ℝ (A : Point) Y (B : Point)) :
    ∃ W : Point, Wbtw ℝ Y W (Q : Point) ∧ W ≠ Y ∧
      (W = Z ∨ Sbtw ℝ (A : Point) W (Z : Point) ∨ Sbtw ℝ (B : Point) W (Z : Point)) := by
  obtain ⟨W, hw, hs, hmark⟩ := exists_side_on_line hy h.side
  have hY := hy.wbtw.mem_affineSpan
  refine ⟨W, ?_, fun he => hs.left_notMem (he.symm ▸ hY), hmark⟩
  rcases (collinear_insert_of_mem_affineSpan_pair hw).wbtw_or_wbtw_or_wbtw with hb | hb | hb
  · exact (hs.not_wOppSide (hb.wOppSide₁₃ hY)).elim
  · by_cases he : (Q : Point) = W
    · subst W
      exact wbtw_self_right _ _ _
    have hq : Sbtw ℝ Y (Q : Point) W :=
      ⟨hb, fun he => hs.right_notMem (he.symm ▸ hY), he⟩
    obtain ⟨c, hc, hz⟩ := h.onCircle
    have chord {U V P : Point} (hu : U ∈ c) (hv : V ∈ c) (hp : Sbtw ℝ U P V) :
        dist P c.center ≤ c.radius :=
      (hp.wbtw.dist_le_max_dist c.center).trans (max_le (mem_sphere.mp hu).le (mem_sphere.mp hv).le)
    have hdist : dist W c.center ≤ c.radius := by
      rcases hmark with rfl | ha | hb
      · exact (mem_sphere.mp hz).le
      · exact chord hc.left_mem hz ha
      · exact chord hc.right_mem hz hb
    have hdy := chord hc.left_mem hc.right_mem hy
    exact ((hq.dist_lt_max_dist c.center).not_ge
      ((max_le hdy hdist).trans (hc.empty Q))).elim
  · exact hb.symm

theorem eq_of_clear (h : IncidentTriangle D A B Q Z)
    (hy : Sbtw ℝ (A : Point) Y (B : Point))
    (ha : Disjoint (openSegment ℝ Y (Q : Point)) (segment ℝ (A : Point) (Z : Point)))
    (hb : Disjoint (openSegment ℝ Y (Q : Point)) (segment ℝ (B : Point) (Z : Point))) :
    Q = Z := by
  obtain ⟨W, hw, hwy, hmark⟩ := h.exists_exit hy
  have he : W = (Q : Point) := by
    by_contra hne
    have hm : W ∈ openSegment ℝ Y (Q : Point) := by
      rw [openSegment_eq_image_lineMap]
      exact (show Sbtw ℝ Y W (Q : Point) from ⟨hw, hwy, hne⟩).mem_image_Ioo
    rcases hmark with rfl | h₁ | h₂
    · exact disjoint_left.mp ha hm (right_mem_segment _ _ _)
    · exact disjoint_left.mp ha hm h₁.wbtw.mem_segment
    · exact disjoint_left.mp hb hm h₂.wbtw.mem_segment
  subst W
  rcases hmark with he | h₁ | h₂
  · exact Subtype.ext he
  · exact ((D.clear h.edgeAZ).2 Q h₁).elim
  · exact ((D.clear h.edgeBZ).2 Q h₂).elim

end IncidentTriangle

namespace Crossing

variable {t : ℝ} (cut : Crossing D X Q A B t)
include cut

theorem first_triangle (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hclear : ∀ ⦃C E : S⦄, D.graph.Adj C E →
      Disjoint (openSegment ℝ (X : Point) (lineMap (X : Point) (Q : Point) t))
        (segment ℝ (C : Point) (E : Point))) :
    IncidentTriangle D A B X X := by
  obtain ⟨Z, hz, _⟩ := (cut.incidentTriangles h hne).1
  have he := hz.eq_of_clear cut.onEdge
    (by rw [openSegment_symm]; exact hclear hz.edgeAZ)
    (by rw [openSegment_symm]; exact hclear hz.edgeBZ)
  subst Z
  exact hz

theorem last_triangle (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hclear : ∀ ⦃C E : S⦄, D.graph.Adj C E →
      Disjoint (openSegment ℝ (lineMap (X : Point) (Q : Point) t) (Q : Point))
        (segment ℝ (C : Point) (E : Point))) :
    IncidentTriangle D A B Q Q := by
  obtain ⟨Z, hz, _⟩ := (cut.incidentTriangles h hne).2
  have he := hz.eq_of_clear cut.onEdge (hclear hz.edgeAZ) (hclear hz.edgeBZ)
  subst Z
  exact hz

def firstExit (hx : IncidentTriangle D A B X X) : FirstExit D X Q :=
  ⟨A, B, lineMap (X : Point) (Q : Point) t, hx.edgeAZ.symm, cut.edge, hx.edgeBZ.symm,
    cut.onEdge.wbtw.mem_segment, cut.onQuery.wbtw⟩

end Crossing

namespace OrderedCuts

variable {n : ℕ} (s : OrderedCuts D X Q n)

theorem exists_firstExit (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ e : FirstExit D X Q, e.Y = s.point 0 ∧ Crossing D X Q e.A e.B (s.fraction 0) ∧
      IncidentTriangle D e.A e.B X X := by
  obtain ⟨A, B, cut⟩ := (mem_crossingFractions_iff h).mp s.first.1
  have hx := cut.first_triangle h hne (fun _ _ e => s.first_clear e)
  exact ⟨cut.firstExit hx, rfl, cut, hx⟩

theorem last_triangle (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    {i : Fin n} (hi : i.succ = Fin.last n) (cut : Crossing D X Q A B (s.fraction i.castSucc)) :
    IncidentTriangle D A B Q Q := by
  apply cut.last_triangle h hne
  intro C E e
  have hd := s.clear i e
  rw [hi, s.point_last] at hd
  exact hd

theorem exists_last_transit (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    {i : Fin n} (hi : i.succ = Fin.last n) {u : FaceExit D}
    (cut : Crossing D X Q u.A u.B (s.fraction i.castSucc))
    (hx : line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (u.X : Point) (X : Point)) :
    ∃ v : FaceExit D, v.Y = s.point i.succ ∧ v.B = Q ∧ Transit u v := by
  have hq := s.last_triangle h hne hi cut
  let v : FaceExit D := ⟨u.B, u.A, Q, Q, cut.edge.symm, hq.edgeAZ, hq.edgeBZ,
    right_mem_segment _ _ _⟩
  refine ⟨v, ?_, rfl, Transit.of_crossing h hne cut rfl hx hq.side⟩
  rw [hi, s.point_last]

end OrderedCuts

end DelaunayDirect.TerminalRefinement
