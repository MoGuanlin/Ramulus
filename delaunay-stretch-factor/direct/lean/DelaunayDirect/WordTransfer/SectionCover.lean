module

public import DelaunayDirect.WordTransfer.SideParameters
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public noncomputable section

namespace DelaunayDirect.WordTransfer

namespace QueryFrame

def axisSection (F : QueryFrame) (T : Triangle) : Set ℝ :=
  Set.Icc 0 (dist F.u F.v) ∩ F.axis ⁻¹' T.region

theorem compact_axisSection (F : QueryFrame) (T : Triangle) :
    IsCompact (F.axisSection T) :=
  isCompact_Icc.inter_right (T.isClosed_region.preimage F.axis.continuous_of_finiteDimensional)

theorem convex_axisSection (F : QueryFrame) (T : Triangle) :
    Convex ℝ (F.axisSection T) :=
  (convex_Icc _ _).inter ((convex_convexHull ℝ _).affine_preimage F.axis)

structure RightSection (F : QueryFrame) (T : Triangle) (a b : ℝ) : Prop where
  start : a ∈ F.axisSection T
  lt : a < b
  last : IsGreatest (F.axisSection T) b

namespace RightSection

variable {F : QueryFrame} {L R : Triangle} {a b c : ℝ} (h : F.RightSection L a b)

include h

theorem covers : Set.Icc a b ⊆ F.axisSection L :=
  (F.convex_axisSection L).ordConnected.out h.start h.last.1

theorem left_mem : F.axis a ∈ L.region := h.start.2

theorem right_mem : F.axis b ∈ L.region := h.last.1.2

theorem end_pos : 0 < b := h.start.1.1.trans_lt h.lt

theorem end_le : b ≤ dist F.u F.v := h.last.1.1.2

theorem not_subset_of_next (h' : F.RightSection R b c) : ¬ R.region ⊆ L.region :=
  fun sub => h'.lt.not_ge (h.last.2 ⟨h'.last.1.1, sub h'.right_mem⟩)

end RightSection

end QueryFrame

variable {S : Finset Pt} {D : DelaunayTriangulation S} {u v : S}
  {L R : Triangle} {a b : ℝ}

theorem common_edge_of_non_site (hL : L ∈ D.triangles) (hR : R ∈ D.triangles)
    {P : Pt} (hp : P ∈ L.region ∩ R.region) (hn : P ∉ S) (hproper : ¬ R.region ⊆ L.region) :
    ∃ A B : Pt, A ≠ B ∧ (L.vertices : Set Pt) ∩ (R.vertices : Set Pt) = {A, B} ∧
      Wbtw ℝ A P B := by
  classical
  rw [D.common_face L hL R hR, ← Finset.coe_inter] at hp
  have lo : 1 < (L.vertices ∩ R.vertices).card := by
    apply lt_of_not_ge
    intro h
    have hc : Convex ℝ (↑(L.vertices ∩ R.vertices) : Set Pt) :=
      (Finset.card_le_one_iff_subsingleton.mp h).convex
    rw [hc.convexHull_eq, Finset.coe_inter] at hp
    exact hn (D.vertices_subset L hL hp.1)
  have hi : (L.vertices ∩ R.vertices).card < 3 := by
    rw [← R.card_vertices]
    apply Finset.card_lt_card
    refine ⟨Finset.inter_subset_right, fun h => hproper (convexHull_mono ?_)⟩
    exact fun _ hz => (Finset.mem_inter.mp (h hz)).1
  have hcard : (L.vertices ∩ R.vertices).card = 2 := by omega
  obtain ⟨A, B, hne, he⟩ := Finset.card_eq_two.mp hcard
  rw [he, Finset.coe_insert, Finset.coe_singleton, convexHull_pair, mem_segment_iff_wbtw] at hp
  exact ⟨A, B, hne, by rw [← Finset.coe_inter, he, Finset.coe_insert, Finset.coe_singleton], hp⟩

namespace Consecutive

theorem section_cover (huv : Consecutive u v) (D : DelaunayTriangulation S) :
    Set.Icc 0 (dist u v) ⊆ ⋃ T ∈ D.triangles, huv.frame.axisSection T := by
  intro t ht
  have hp : Wbtw ℝ u.val (huv.frame.axis t) v.val := by
    apply huv.frame.wbtw_iff.mpr
    rw [huv.frame.X_axis]
    exact ⟨huv.frame.Y_axis t, ht⟩
  obtain ⟨T, hT, hx⟩ := exists_triangle_of_wbtw D hp
  exact Set.mem_iUnion₂.mpr ⟨T, hT, ht, hx⟩

theorem exists_rightSection (huv : Consecutive u v) (D : DelaunayTriangulation S)
    (ha : 0 ≤ a) (hav : a < dist u v) :
    ∃ T ∈ D.triangles, ∃ b, huv.frame.RightSection T a b := by
  classical
  let right := D.triangles.filter fun T => ∃ t ∈ huv.frame.axisSection T, a < t
  have closed : IsClosed (⋃ T ∈ right, huv.frame.axisSection T) :=
    isClosed_biUnion_finset fun T _ => (huv.frame.compact_axisSection T).isClosed
  have cover : Set.Ioo a (dist u v) ⊆ ⋃ T ∈ right, huv.frame.axisSection T := by
    intro t ht
    obtain ⟨T, hT, h⟩ := Set.mem_iUnion₂.mp
      (huv.section_cover D (show t ∈ Set.Icc 0 (dist u v) from ⟨ha.trans ht.1.le, ht.2.le⟩))
    exact Set.mem_iUnion₂.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, t, h, ht.1⟩, h⟩
  have all := closure_minimal cover closed
  rw [closure_Ioo hav.ne] at all
  obtain ⟨T, hr, hstart⟩ := Set.mem_iUnion₂.mp (all (Set.left_mem_Icc.mpr hav.le))
  obtain ⟨hT, t, ht, hat⟩ := Finset.mem_filter.mp hr
  obtain ⟨b, hb⟩ := (huv.frame.compact_axisSection T).exists_isGreatest ⟨t, ht⟩
  exact ⟨T, hT, b, hstart, hat.trans_le (hb.2 ht), hb⟩

theorem next_section (huv : Consecutive u v) (hn : ¬ D.graph.Adj u v)
    (hL : L ∈ D.triangles) (hl : huv.frame.RightSection L a b) (hb : b < dist u v) :
    ∃ R ∈ D.triangles, ∃ c, huv.frame.RightSection R b c ∧
      huv.frame.axis b ∈ crossings D u v ∧
      ∃ s : huv.frame.CrossedSide, s.Incident L ∧ s.Incident R ∧
        Sbtw ℝ s.A (huv.frame.axis b) s.B := by
  obtain ⟨R, hR, c, hr⟩ := huv.exists_rightSection D hl.end_pos.le hb
  have hp : Sbtw ℝ u.val (huv.frame.axis b) v.val := by
    apply huv.frame.sbtw_iff.mpr
    rw [huv.frame.X_axis]
    exact ⟨huv.frame.Y_axis b, hl.end_pos, hb⟩
  obtain ⟨A, B, hne, he, hbetween⟩ := common_edge_of_non_site hL hR
    ⟨hl.right_mem, hr.left_mem⟩ (huv.notMem hp) (hl.not_subset_of_next hr)
  have ha : A ∈ (L.vertices : Set Pt) ∩ (R.vertices : Set Pt) := by simp [he]
  have hb' : B ∈ (L.vertices : Set Pt) ∩ (R.vertices : Set Pt) := by simp [he]
  let i : S := ⟨A, D.vertices_subset L hL ha.1⟩
  let j : S := ⟨B, D.vertices_subset L hL hb'.1⟩
  have hij : D.graph.Adj i j := ⟨fun h => hne (congrArg Subtype.val h), L, hL, ha.1, hb'.1⟩
  refine ⟨R, hR, c, hr, ⟨hp, i, j, hij, hbetween⟩, ?_⟩
  rcases huv.order_crossing hn hL ha.1 hb'.1 hp hbetween with ⟨hs, hx⟩ | ⟨hs, hx⟩
  · exact ⟨⟨A, B, hs⟩, ⟨ha.1, hb'.1⟩, ⟨ha.2, hb'.2⟩, hx⟩
  · exact ⟨⟨B, A, hs⟩, ⟨hb'.1, ha.1⟩, ⟨hb'.2, ha.2⟩, hx⟩

end Consecutive

end DelaunayDirect.WordTransfer
