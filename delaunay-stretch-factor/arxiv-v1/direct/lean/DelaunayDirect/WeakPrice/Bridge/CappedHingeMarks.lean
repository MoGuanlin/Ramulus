module

public import DelaunayDirect.WeakPrice.Bridge.CappedInteriorTravel

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open AffineMap Polygon

theorem FanCap.Base.coe_fanPolygon_hinges {b : ℕ} {X : Type} [DecidableEq X]
    {F : FanCap b} {G : WeightedGraph X} (B : F.Base G) {P : Polygon X}
    (h : s(B.u, B.v) ∈ P.boundary) :
    ((B.fanPolygon h).hinges : Set (Sym2 (F.WithFan X))) =
      Set.range B.nextSpoke ∪ Sym2.map Sum.inl '' (P.hinges : Set (Sym2 X)) := by
  rw [B.fanPolygon_hinges h, FanCap.oldPolygon, hinges_relabel, Finset.coe_union,
    Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_map]
  rfl

namespace Core

variable {b n : ℕ} (C : Core b (n + 1))

theorem cappedPolygon_hinges :
    (C.cappedPolygon.hinges : Set (Sym2 C.CappedVertex)) =
      Set.range C.finalBase.nextSpoke ∪
        (Set.range (fun i => (C.initialBase.nextSpoke i).map Sum.inl) ∪
          (fun j => (C.activeEdge j).map C.oldVertex) '' Set.Ioo 0 (Fin.last (n + 1))) := by
  rw [cappedPolygon, FanCap.Base.coe_fanPolygon_hinges, FanCap.Base.coe_fanPolygon_hinges,
    C.polygon_hinges, Set.image_union, ← Set.range_comp', Set.image_image, Set.image_image]
  simp only [Sym2.map_map]
  rfl

private theorem simplex_pair_eq_range (x y : C.CappedVertex) :
    C.cappedPolygon.simplex s(x, y).toFinset = Set.range fun z : unitInterval =>
      lineMap (C.cappedPolygon.vertex (C.cappedPolygonVertex x))
        (C.cappedPolygon.vertex (C.cappedPolygonVertex y)) z.val := by
  rw [Sym2.toFinset_mk_eq, ← Set.image_eq_range, ← segment_eq_image_lineMap]
  exact simplex_pair (C.cappedPolygonVertex x) (C.cappedPolygonVertex y)

theorem cappedPolygon_simplex_activeEdge (j : Fin (n + 2)) :
    C.cappedPolygon.simplex ((C.activeEdge j).map C.oldVertex).toFinset =
      Set.range fun z => C.cappedPolygonMark (.inl (.inl (C.mark j z))) := by
  rw [activeEdge, Sym2.map_mk, C.simplex_pair_eq_range]
  simp only [C.cappedPolygonMark_mark]

theorem cappedPolygon_simplex_initialNextSpoke (i : Fin (C.initialCap.J - 1)) :
    C.cappedPolygon.simplex ((C.initialBase.nextSpoke i).map Sum.inl).toFinset =
      Set.range fun z =>
        C.cappedPolygonMark (.inl (C.initialCap.spokeMark (C.mark 0) (i.val + 1) z)) := by
  have hi : i.val + 1 + 1 ≤ C.initialCap.J := by omega
  rw [FanCap.Base.nextSpoke, Sym2.map_mk, C.simplex_pair_eq_range]
  simp only [C.cappedPolygonMark_initialSpoke hi,
    C.initialBase.fanSpokeEnd_next C.initialBase_mem_polygon_boundary i,
    FanCap.Base.fanNext_val]
  rfl

theorem cappedPolygon_simplex_finalNextSpoke (i : Fin (C.finalCap.J - 1)) :
    C.cappedPolygon.simplex (C.finalBase.nextSpoke i).toFinset =
      Set.range fun z => C.cappedPolygonMark (C.finalCap.spokeMark C.finalMark (i.val + 1) z) := by
  have hi : i.val + 1 + 1 ≤ C.finalCap.J := by omega
  rw [FanCap.Base.nextSpoke, C.simplex_pair_eq_range]
  simp only [C.cappedPolygonMark_finalSpoke hi,
    C.finalBase.fanSpokeEnd_next C.finalBase_mem_fanPolygon_boundary i]
  rfl

theorem simplex_subset_range_cappedPolygonMark {e : Sym2 C.CappedVertex}
    (he : e ∈ C.cappedPolygon.hinges) :
    C.cappedPolygon.simplex e.toFinset ⊆ Set.range C.cappedPolygonMark := by
  rw [← Finset.mem_coe, C.cappedPolygon_hinges] at he
  rcases he with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, _, rfl⟩ <;>
    simp only [C.cappedPolygon_simplex_finalNextSpoke, C.cappedPolygon_simplex_initialNextSpoke,
      C.cappedPolygon_simplex_activeEdge, Set.range_subset_iff, Set.mem_range_self, implies_true]

theorem closedHinge_subset_range_cappedPolygonMark (d : C.cappedPolygon.dual.Dart) :
    closedHinge d ⊆ Set.range C.cappedPolygonMark :=
  C.simplex_subset_range_cappedPolygonMark
    (C.cappedPolygon.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).property

variable {u v : C.cappedPolygon.faces} {w : C.cappedPolygon.dual.Walk u v}

theorem exists_cappedMarks_of_hingeChoices
    {z : Fin w.darts.length → C.cappedPolygon.vertices → ℝ} (hz : z ∈ hingeChoices w) :
    ∃ m : Fin w.darts.length → C.CappedMark, C.cappedPolygonMark ∘ m = z := by
  have h : Set.range z ⊆ Set.range C.cappedPolygonMark :=
    Set.range_subset_iff.mpr fun i =>
      C.closedHinge_subset_range_cappedPolygonMark _ (mem_hingeChoices.mp hz i)
  obtain ⟨m, hm⟩ := Set.range_subset_range_iff_exists_comp.mp h
  exact ⟨m, hm.symm⟩

theorem exists_cappedMarks_of_facewise
    {a : Fin (w.darts.length + 2) → C.cappedPolygon.vertices → ℝ} {p q : C.CappedMark}
    (ha : Facewise w a) (hp : a 0 = C.cappedPolygonMark p)
    (hq : a (Fin.last (w.darts.length + 1)) = C.cappedPolygonMark q) :
    ∃ m : Fin (w.darts.length + 2) → C.CappedMark,
      m 0 = p ∧ m (Fin.last (w.darts.length + 1)) = q ∧ C.cappedPolygonMark ∘ m = a := by
  obtain ⟨z, hz⟩ := C.exists_cappedMarks_of_hingeChoices (facewise_iff.mp ha).2.1
  refine ⟨withEndpoints p z q, withEndpoints_zero .., withEndpoints_last .., ?_⟩
  rw [comp_withEndpoints, hz, ← hp, ← hq, withEndpoints_self]

theorem exists_minimizing_cappedMarks (p q : C.CappedMark) :
    ∃ (u v : C.cappedPolygon.faces) (w : C.cappedPolygon.dual.Walk u v)
      (m : Fin (w.darts.length + 2) → C.CappedMark),
      w.IsPath ∧ m 0 = p ∧ m (Fin.last (w.darts.length + 1)) = q ∧
      Facewise w (C.cappedPolygonMark ∘ m) ∧
      developedLength C.cappedPlacement (C.cappedPolygonMark ∘ m) =
        intrinsicDist C.cappedPlacement (C.cappedPolygonMark p) (C.cappedPolygonMark q) := by
  obtain ⟨u, v, w, a, hw, ha, hp, hq, hd⟩ := exists_minimizing_facewise C.cappedPlacement
    (C.cappedPolygonMark_mem_realization p) (C.cappedPolygonMark_mem_realization q)
  obtain ⟨m, hm, hn, he⟩ := C.exists_cappedMarks_of_facewise ha hp hq
  refine ⟨u, v, w, m, hw, hm, hn, ?_⟩
  rw [he]
  exact ⟨ha, hd⟩

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
