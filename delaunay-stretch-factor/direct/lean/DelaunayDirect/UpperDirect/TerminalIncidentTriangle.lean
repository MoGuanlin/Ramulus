module

public import DelaunayDirect.UpperDirect.TerminalCellChords

@[expose] public section

noncomputable section

namespace DelaunayDirect

open EuclideanGeometry Set
open scoped RealInnerProductSpace

namespace TerminalRefinement

section Plane

variable {A B Q Y Z W n : Point}

theorem sOppSide_iff_inner_neg (hab : A ≠ B) (hb : ⟪n, B - A⟫ = 0)
    (hq : 0 < ⟪n, Q - A⟫) :
    line[ℝ, A, B].SOppSide Y Q ↔ ⟪n, Y - A⟫ < 0 := by
  have ho := ((sSameSide_iff_inner_pos hab hb hq).mpr hq).left_notMem
  have ha := left_mem_affineSpan_pair ℝ A B
  let R := (-1 : ℝ) • (Q - A) + A
  have hr : line[ℝ, A, B].SOppSide R Q :=
    AffineSubspace.sOppSide_smul_vsub_vadd_left ho ha ha neg_one_lt_zero
  have hnr : 0 < ⟪-n, R - A⟫ := by
    simpa only [R, add_sub_cancel_right, inner_neg_left, real_inner_smul_right, neg_one_mul,
      neg_neg] using hq
  have h : line[ℝ, A, B].SOppSide Y Q ↔ line[ℝ, A, B].SSameSide Y R :=
    ⟨fun h => h.trans hr.symm, fun h => h.trans_sOppSide hr⟩
  rw [h, sSameSide_iff_inner_pos hab (by rw [inner_neg_left, hb, neg_zero]) hnr,
    inner_neg_left, neg_pos]

theorem sSameSide_or_sOppSide (hab : A ≠ B) (hy : Y ∉ line[ℝ, A, B])
    (hq : Q ∉ line[ℝ, A, B]) :
    line[ℝ, A, B].SSameSide Y Q ∨ line[ℝ, A, B].SOppSide Y Q := by
  obtain ⟨n, hb, hnq⟩ := exists_normal_toward hab hq
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hnq
  rw [sSameSide_iff_inner_pos hab hb hnq, sOppSide_iff_inner_neg hab hb hnq]
  exact lt_or_gt_of_ne (Ne.symm ((inner_sub_eq_zero_iff_mem_line hab hn hb).not.mpr hy))

theorem sSameSide_of_crossing (hz : Z ∉ line[ℝ, A, B]) (haw : Sbtw ℝ A Y W)
    (hbz : Sbtw ℝ B Y Z) : line[ℝ, A, B].SSameSide W Z := by
  have ha := left_mem_affineSpan_pair ℝ A B
  have hb := right_mem_affineSpan_pair ℝ A B
  have hy : Y ∉ line[ℝ, A, B] :=
    fun h => hz (AffineSubspace.right_mem_of_wbtw hbz.wbtw hb h hbz.left_ne)
  exact ⟨(haw.wbtw.wSameSide₃₂ ha).trans (hbz.wbtw.wSameSide₂₃ hb) hy,
    fun hw => hy (AffineSubspace.mem_of_wbtw haw.wbtw ha hw), hz⟩

end Plane

variable {S : Finset Point} {A B Q : S} {c : Sphere Point}

theorem IncidentCircle.exists_contact_order (hc : IncidentCircle A B Q c) :
    ∃ f : S → ℝ,
      (∀ Z : S, (Z : Point) ∈ c →
        (0 < f Z ↔ line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point))) ∧
      ∀ Z : S, (Z : Point) ∈ c → 0 < f Z →
        ∀ W : S, (W : Point) ∈ c → W ≠ A → W ≠ Z →
          f W ≠ f Z ∧
          (f W < f Z ↔ line[ℝ, (A : Point), (Z : Point)].SSameSide (W : Point) (B : Point)) := by
  have hab := Subtype.coe_ne_coe.mpr hc.ne
  obtain ⟨_, _, hs⟩ := hc.contact
  obtain ⟨n, hb, hq⟩ := exists_normal_toward hab hs.right_notMem
  let H (Y : S) := ⟪c.center - A, (Y : Point) - A⟫
  have hH (Y : S) (hy : (Y : Point) ∈ c) (hne : Y ≠ A) : 0 < H Y := by
    unfold H
    rw [real_inner_comm]
    exact inner_vsub_center_vsub_pos hc.left_mem hy (Subtype.coe_ne_coe.mpr hne.symm)
  let f (Y : S) := ⟪n, (Y : Point) - A⟫ / H Y
  have hpos (Z : S) (hz : (Z : Point) ∈ c) :
      0 < f Z ↔ line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point) := by
    rw [sSameSide_iff_inner_pos hab hb hq]
    by_cases hza : Z = A
    · subst Z
      simp [f]
    exact div_pos_iff_of_pos_right (hH Z hz hza)
  refine ⟨f, hpos, ?_⟩
  intro Z hz hp W hw hwa hwz
  have haz : A ≠ Z := by
    rintro rfl
    exact ((hpos _ hz).mp hp).left_notMem (left_mem_affineSpan_pair _ _ _)
  let m := f Z • (c.center - A) - n
  have hm (Y : S) : ⟪m, (Y : Point) - A⟫ = f Z * H Y - ⟪n, (Y : Point) - A⟫ := by
    simp only [m, H, inner_sub_left, real_inner_smul_left]
  have hmz : ⟪m, (Z : Point) - A⟫ = 0 := by
    rw [hm, sub_eq_zero]
    exact div_mul_cancel₀ _ (hH Z hz haz.symm).ne'
  have hmb : 0 < ⟪m, (B : Point) - A⟫ := by
    rw [hm, hb, sub_zero]
    exact mul_pos hp (hH B hc.right_mem hc.ne.symm)
  have hmne : m ≠ 0 := fun he => by simp [he] at hmb
  have haz' := Subtype.coe_ne_coe.mpr haz
  have hw' := hH W hw hwa
  constructor
  · intro he
    have hline : (W : Point) ∈ line[ℝ, (A : Point), (Z : Point)] := by
      rw [← inner_sub_eq_zero_iff_mem_line haz' hmne hmz, hm, sub_eq_zero]
      exact (div_eq_iff_mul_eq hw'.ne').mp he
    rw [mem_chord_line_iff hc.left_mem hz hw haz'] at hline
    exact hline.elim (Subtype.coe_ne_coe.mpr hwa) (Subtype.coe_ne_coe.mpr hwz)
  · rw [sSameSide_iff_inner_pos haz' hmz hmb, hm, sub_pos]
    exact div_lt_iff₀ hw'

theorem IncidentCircle.exists_cell_side (hc : IncidentCircle A B Q c) :
    ∃ C : S, (C : Point) ∈ c ∧
      line[ℝ, (A : Point), (B : Point)].SSameSide (C : Point) (Q : Point) ∧
      ∀ W : S, (W : Point) ∈ c → W ≠ A → W ≠ C →
        line[ℝ, (A : Point), (C : Point)].SSameSide (W : Point) (B : Point) := by
  obtain ⟨f, hpos, hord⟩ := hc.exists_contact_order
  obtain ⟨Z, hz, hs⟩ := hc.contact
  let V := {Y : S // (Y : Point) ∈ c}
  have : Nonempty V := ⟨⟨Z, hz⟩⟩
  obtain ⟨⟨C, hC⟩, hmax⟩ := Finite.exists_max (fun Y : V => f Y.val)
  have hp : 0 < f C := ((hpos Z hz).mpr hs).trans_le (hmax ⟨Z, hz⟩)
  refine ⟨C, hC, (hpos C hC).mp hp, fun W hw hwa hwc => ?_⟩
  obtain ⟨hne, hlt⟩ := hord C hC hp W hw hwa hwc
  exact hlt.mp ((hmax ⟨W, hw⟩).lt_of_ne hne)

end TerminalRefinement

open TerminalRefinement

variable {S : Finset Point} {A B Q Z U V : S} {c : Sphere Point} {D : LegalDelaunay S}

theorem LegalDelaunay.sSameSide_of_cell_edges (D : LegalDelaunay S)
    (e : D.graph.Adj U V) (e' : D.graph.Adj A B) (hc : EmptyCircle S c)
    (hu : (U : Point) ∈ c) (hv : (V : Point) ∈ c)
    (ha : (A : Point) ∈ c) (hb : (B : Point) ∈ c)
    (ha' : (A : Point) ∉ line[ℝ, (U : Point), (V : Point)])
    (hb' : (B : Point) ∉ line[ℝ, (U : Point), (V : Point)]) :
    line[ℝ, (U : Point), (V : Point)].SSameSide (A : Point) (B : Point) := by
  refine (sSameSide_or_sOppSide (Subtype.coe_ne_coe.mpr e.ne) ha' hb').resolve_right fun hop => ?_
  exact (D.not_adj_chord_iff hc hu hv e.ne).mpr ⟨A, B, e', ha, hb, hop⟩ e

namespace TerminalRefinement.IncidentCircle

theorem exists_separating_neighbor (hc : IncidentCircle A B Q c) (e : D.graph.Adj A B)
    (hz : (Z : Point) ∈ c)
    (hs : line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point))
    (ez : D.graph.Adj A Z) (hne : ¬ D.graph.Adj B Z) :
    ∃ W : S, (W : Point) ∈ c ∧
      line[ℝ, (A : Point), (B : Point)].SSameSide (W : Point) (Q : Point) ∧
      D.graph.Adj A W ∧ line[ℝ, (A : Point), (W : Point)].SOppSide (B : Point) (Z : Point) := by
  have hbz : B ≠ Z := by
    rintro rfl
    exact hs.left_notMem (right_mem_affineSpan_pair _ _ _)
  obtain ⟨_, U, V, cut, hu, hv, _⟩ :=
    D.exists_crossing_of_missing_chord hc.empty hc.right_mem hz hbz hne
  have h := hc.empty.consecutive hbz hc.right_mem hz
  have hop := (cut.transverse h hne).1
  have ha : (A : Point) ∈ line[ℝ, (U : Point), (V : Point)] := by
    by_contra ho
    have hb := D.sSameSide_of_cell_edges cut.edge e hc.empty hu hv hc.left_mem hc.right_mem
      ho hop.left_notMem
    have hz' := D.sSameSide_of_cell_edges cut.edge ez hc.empty hu hv hc.left_mem hz
      ho hop.right_notMem
    exact hop.not_sSameSide (hb.symm.trans hz')
  rcases (mem_chord_line_iff hu hv hc.left_mem (Subtype.coe_ne_coe.mpr cut.edge.ne)).mp ha with
    hA | hA
  · obtain rfl : A = U := Subtype.ext hA
    exact ⟨V, hv, (sSameSide_of_crossing hs.left_notMem cut.onEdge cut.onQuery).trans hs,
      cut.edge, hop⟩
  · obtain rfl : A = V := Subtype.ext hA
    exact ⟨U, hu, (sSameSide_of_crossing hs.left_notMem cut.swap.onEdge cut.onQuery).trans hs,
      cut.swap.edge, (cut.swap.transverse h hne).1⟩

theorem existsUnique_triangle (hc : IncidentCircle A B Q c) (e : D.graph.Adj A B) :
    ∃! Z : S, (Z : Point) ∈ c ∧
      line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point) ∧
      D.graph.Adj A Z ∧ D.graph.Adj B Z := by
  obtain ⟨C, hC, hsC, hside⟩ := hc.exists_cell_side
  have hac : A ≠ C := by
    rintro rfl
    exact hsC.left_notMem (left_mem_affineSpan_pair _ _ _)
  have ec := D.adj_of_cell_side hc.empty hc.left_mem hC hac hside
  obtain ⟨f, hpos, hord⟩ := hc.exists_contact_order
  let T := {Y : S // (Y : Point) ∈ c ∧ 0 < f Y ∧ D.graph.Adj A Y}
  have : Nonempty T := ⟨⟨C, hC, (hpos C hC).mpr hsC, ec⟩⟩
  obtain ⟨⟨Z, hz, hp, ez⟩, hmin⟩ := Finite.exists_min (fun Y : T => f Y.val)
  have hs := (hpos Z hz).mp hp
  have hbz : B ≠ Z := by
    rintro rfl
    exact hs.left_notMem (right_mem_affineSpan_pair _ _ _)
  refine ⟨Z, ⟨hz, hs, ez, ?_⟩, ?_⟩
  · by_contra hne
    obtain ⟨W, hw, hsw, ew, hop⟩ := hc.exists_separating_neighbor e hz hs ez hne
    have hzw : Z ≠ W := by
      rintro rfl
      exact hop.right_notMem (right_mem_affineSpan_pair _ _ _)
    have hpw := (hpos W hw).mpr hsw
    obtain ⟨hd, hlt⟩ := hord W hw hpw Z hz ez.ne.symm hzw
    exact hop.symm.not_sSameSide (hlt.mp ((hmin ⟨W, hw, hpw, ew⟩).lt_of_ne hd))
  · rintro W ⟨hw, hsw, ew, ebw⟩
    by_contra hwz
    have hoff (Y : S) (hy : (Y : Point) ∈ c) (hya : Y ≠ A) (hyz : Y ≠ Z) :
        (Y : Point) ∉ line[ℝ, (A : Point), (Z : Point)] := by
      rw [mem_chord_line_iff hc.left_mem hz hy (Subtype.coe_ne_coe.mpr ez.ne)]
      exact not_or.mpr ⟨Subtype.coe_ne_coe.mpr hya, Subtype.coe_ne_coe.mpr hyz⟩
    have hwb := D.sSameSide_of_cell_edges ez ebw.symm hc.empty hc.left_mem hz hw hc.right_mem
      (hoff W hw ew.ne.symm hwz) (hoff B hc.right_mem e.ne.symm hbz)
    have hlt := (hord Z hz hp W hw ew.ne.symm hwz).2.mpr hwb
    exact hlt.not_ge (hmin ⟨W, hw, (hpos W hw).mpr hsw, ew⟩)

end TerminalRefinement.IncidentCircle

namespace TerminalRefinement

structure IncidentTriangle (D : LegalDelaunay S) (A B Q Z : S) : Prop where
  edgeAB : D.graph.Adj A B
  edgeAZ : D.graph.Adj A Z
  edgeBZ : D.graph.Adj B Z
  side : line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point)
  onCircle : ∃ c, IncidentCircle A B Q c ∧ (Z : Point) ∈ c

namespace IncidentTriangle

theorem mem (h : IncidentTriangle D A B Q Z) (hc : IncidentCircle A B Q c) : (Z : Point) ∈ c := by
  obtain ⟨d, hd, hz⟩ := h.onCircle
  exact hd.unique hc ▸ hz

theorem unique (h : IncidentTriangle D A B Q Z) (h' : IncidentTriangle D A B Q U) : Z = U := by
  obtain ⟨c, hc, hz⟩ := h.onCircle
  exact (hc.existsUnique_triangle h.edgeAB).unique ⟨hz, h.side, h.edgeAZ, h.edgeBZ⟩
    ⟨h'.mem hc, h'.side, h'.edgeAZ, h'.edgeBZ⟩

theorem swap (h : IncidentTriangle D A B Q Z) : IncidentTriangle D B A Q Z := by
  obtain ⟨c, hc, hz⟩ := h.onCircle
  refine ⟨h.edgeAB.symm, h.edgeBZ, h.edgeAZ, ?_, c, hc.swap, hz⟩
  simpa only [pair_comm (B : Point) (A : Point)] using h.side

end IncidentTriangle

end TerminalRefinement

theorem LegalDelaunay.existsUnique_incidentTriangle (D : LegalDelaunay S) (e : D.graph.Adj A B)
    (hq : (Q : Point) ∉ line[ℝ, (A : Point), (B : Point)]) :
    ∃! Z : S, IncidentTriangle D A B Q Z := by
  obtain ⟨c, hc, _⟩ := D.existsUnique_incidentCircle e hq
  obtain ⟨Z, ⟨hz, hs, ez, eb⟩, _⟩ := hc.existsUnique_triangle e
  have h : IncidentTriangle D A B Q Z := ⟨e, ez, eb, hs, c, hc, hz⟩
  exact ⟨Z, h, fun _ h' => h'.unique h⟩

theorem TerminalRefinement.Crossing.incidentTriangles {X : S} {t : ℝ}
    (cut : Crossing D X Q A B t) (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    (∃! Z : S, IncidentTriangle D A B X Z) ∧ (∃! W : S, IncidentTriangle D A B Q W) := by
  have hop := (cut.transverse h hne).1
  exact ⟨D.existsUnique_incidentTriangle cut.edge hop.left_notMem,
    D.existsUnique_incidentTriangle cut.edge hop.right_notMem⟩

end DelaunayDirect
