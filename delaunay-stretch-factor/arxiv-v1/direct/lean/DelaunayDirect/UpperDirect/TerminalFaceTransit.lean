module

public import DelaunayDirect.UpperDirect.TerminalFaceClearance

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open AffineMap Set

variable {S : Finset Point} {D : LegalDelaunay S} {X Q A B Z : S} {n : ℕ}

namespace OrderedCuts

variable (s : OrderedCuts D X Q n) {i j : Fin n}

theorem point_onQuery (h : Consecutive X Q) (i : Fin n) :
    Sbtw ℝ (X : Point) (s.point i.castSucc) (Q : Point) :=
  sbtw_lineMap_iff.mpr ⟨Subtype.coe_ne_coe.mpr h.1, (s.mem i).1⟩

theorem sbtw_before (h : Consecutive X Q) (i : Fin n) :
    Sbtw ℝ (X : Point) (s.point i.castSucc) (s.point i.succ) := by
  have hy := s.point_onQuery h i
  exact ⟨hy.wbtw.trans_right_left (s.between i), hy.ne_left,
    (s.point_injective h).ne Fin.castSucc_lt_succ.ne⟩

theorem exit_eq_point_succ (h : Consecutive X Q) (hij : i.succ = j.castSucc)
    (cut : Crossing D X Q A B (s.fraction i.castSucc)) (hz : IncidentTriangle D A B Q Z)
    {W : Point} (hw : Wbtw ℝ (s.point i.castSucc) W (Q : Point))
    (hwy : W ≠ s.point i.castSucc)
    (hm : W = Z ∨ Sbtw ℝ (A : Point) W (Z : Point) ∨ Sbtw ℝ (B : Point) W (Z : Point)) :
    W = s.point i.succ := by
  have hray := hw.sameRay_vsub_left.trans (s.between i).sameRay_vsub_left.symm
    (fun he => (cut.onQuery.right_ne (vsub_eq_zero_iff_eq.mp he)).elim)
  by_contra hne
  rcases wbtw_total_of_sameRay_vsub_left hray with hearly | hlate
  · have hw' : Sbtw ℝ (s.point i.castSucc) W (s.point i.succ) := ⟨hearly, hwy, hne⟩
    have hmem : W ∈ openSegment ℝ (s.point i.castSucc) (s.point i.succ) := by
      rw [openSegment_eq_image_lineMap]
      exact hw'.mem_image_Ioo
    rcases hm with rfl | ha | hb
    · exact disjoint_left.mp (s.clear i hz.edgeAZ) hmem (right_mem_segment _ _ _)
    · exact disjoint_left.mp (s.clear i hz.edgeAZ) hmem ha.wbtw.mem_segment
    · exact disjoint_left.mp (s.clear i hz.edgeBZ) hmem hb.wbtw.mem_segment
  · have hs : Sbtw ℝ (s.point i.castSucc) (s.point i.succ) W :=
      ⟨hlate, (s.sbtw_before h i).right_ne, Ne.symm hne⟩
    obtain ⟨C, E, e, he⟩ := (s.mem j).2
    have hd := hz.exit_clear cut.onEdge hm e
    rw [openSegment_eq_image_lineMap] at hd
    apply disjoint_left.mp hd hs.mem_image_Ioo
    rw [hij]
    exact he

theorem next_side (h : Consecutive X Q) (hij : i.succ = j.castSucc)
    (cut : Crossing D X Q A B (s.fraction i.castSucc)) (hz : IncidentTriangle D A B Q Z) :
    Sbtw ℝ (A : Point) (s.point i.succ) (Z : Point) ∨
      Sbtw ℝ (B : Point) (s.point i.succ) (Z : Point) := by
  obtain ⟨W, hw, hwy, hm⟩ := hz.exists_exit cut.onEdge
  have he := s.exit_eq_point_succ h hij cut hz hw hwy hm
  subst W
  refine hm.resolve_left fun he => h.2 Z ?_
  rw [← he, hij]
  exact s.point_onQuery h j

end OrderedCuts

theorem Crossing.source_side {t : ℝ} (d : Crossing D X Q A Z t)
    (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) {Y : Point}
    (hy : Sbtw ℝ (A : Point) Y (B : Point))
    (hbefore : Sbtw ℝ (X : Point) Y (lineMap (X : Point) (Q : Point) t)) :
    line[ℝ, (A : Point), (Z : Point)].SSameSide (B : Point) (X : Point) := by
  have hx := (d.transverse h hne).1.left_notMem
  have he := affineSpan_pair_eq_of_right_mem_of_ne d.onEdge.wbtw.mem_affineSpan d.onEdge.ne_left
  rw [← he] at hx ⊢
  exact sSameSide_of_crossing hx hy hbefore.symm

theorem IncidentTriangle.at_exit (hz : IncidentTriangle D A B Q Z)
    (hs : line[ℝ, (A : Point), (Z : Point)].SSameSide (B : Point) (X : Point)) :
    IncidentTriangle D A Z X B := by
  obtain ⟨c, hc, hz'⟩ := hz.onCircle
  exact ⟨hz.edgeAZ, hz.edgeAB, hz.edgeBZ.symm, hs, c,
    ⟨hz.edgeAZ.ne, hc.left_mem, hz', hc.empty, B, hc.right_mem, hs⟩, hc.right_mem⟩

def Crossing.faceExit {t : ℝ} (d : Crossing D X Q A B t) (hz : IncidentTriangle D A B X Z) :
    FaceExit D :=
  ⟨Z, A, B, lineMap (X : Point) (Q : Point) t, hz.edgeAZ.symm, d.edge, hz.edgeBZ.symm,
    d.onEdge.wbtw.mem_segment⟩

namespace OrderedCuts

variable (s : OrderedCuts D X Q n) {i j : Fin n}

theorem next_crossing (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hij : i.succ = j.castSucc) (cut : Crossing D X Q A B (s.fraction i.castSucc))
    (hz : IncidentTriangle D A B Q Z) :
    (Crossing D X Q A Z (s.fraction j.castSucc) ∧ IncidentTriangle D A Z X B) ∨
      (Crossing D X Q B Z (s.fraction j.castSucc) ∧ IncidentTriangle D B Z X A) := by
  have hbefore := s.sbtw_before h i
  have hside := s.next_side h hij cut hz
  rw [hij] at hbefore hside
  rcases hside with ha | hb
  · have d : Crossing D X Q A Z (s.fraction j.castSucc) := ⟨hz.edgeAZ, s.point_onQuery h j, ha⟩
    exact Or.inl ⟨d, hz.at_exit (d.source_side h hne cut.onEdge hbefore)⟩
  · have d : Crossing D X Q B Z (s.fraction j.castSucc) := ⟨hz.edgeBZ, s.point_onQuery h j, hb⟩
    exact Or.inr ⟨d, hz.swap.at_exit (d.source_side h hne cut.onEdge.symm hbefore)⟩

theorem exists_next_transit_of_triangle (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hij : i.succ = j.castSucc) {u : FaceExit D}
    (cut : Crossing D X Q u.A u.B (s.fraction i.castSucc))
    (hx : line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (u.X : Point) (X : Point))
    (hz : IncidentTriangle D u.A u.B Q Z) :
    ∃ v : FaceExit D, v.Y = s.point i.succ ∧ v.B = Z ∧ Transit u v ∧
      Crossing D X Q v.A v.B (s.fraction j.castSucc) ∧
      IncidentTriangle D v.A v.B X v.X := by
  rcases s.next_crossing h hne hij cut hz with ⟨d, hb⟩ | ⟨d, ha⟩
  · exact ⟨d.faceExit hb, congrArg s.point hij.symm, rfl,
      Transit.of_crossing h hne cut rfl hx hz.side, d, hb⟩
  · exact ⟨d.faceExit ha, congrArg s.point hij.symm, rfl,
      Transit.of_crossing h hne cut Sym2.eq_swap hx hz.side, d, ha⟩

theorem exists_next_transit (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hij : i.succ = j.castSucc) {u : FaceExit D}
    (cut : Crossing D X Q u.A u.B (s.fraction i.castSucc))
    (hx : line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (u.X : Point) (X : Point)) :
    ∃ v : FaceExit D, v.Y = s.point i.succ ∧ Transit u v ∧
      Crossing D X Q v.A v.B (s.fraction j.castSucc) ∧
      line[ℝ, (v.A : Point), (v.B : Point)].SSameSide (v.X : Point) (X : Point) := by
  obtain ⟨Z, hz, _⟩ := (cut.incidentTriangles h hne).2
  obtain ⟨v, hv, _, tr, d, hvx⟩ := s.exists_next_transit_of_triangle h hne hij cut hx hz
  exact ⟨v, hv, tr, d, hvx.side⟩

end OrderedCuts

end DelaunayDirect.TerminalRefinement
