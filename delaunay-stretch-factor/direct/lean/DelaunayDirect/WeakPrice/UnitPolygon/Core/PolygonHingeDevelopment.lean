module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonPlacement

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open EdgeReading

section Plane

variable {A B C D Z : Point}

theorem side_mul_pos_iff_notMem_base (hC : side A B C ≠ 0)
    (hZ : Z ∈ convexHull ℝ ({A, B, C} : Set Point)) :
    0 < side A B Z * side A B C ↔ Z ∉ segment ℝ A B := by
  rw [Set.pair_comm B C, Set.insert_comm A C] at hZ
  rw [← triangleHeight_lt_one_iff, lt_iff_le_and_ne,
    and_iff_right (triangleHeight_mem_Icc hC hZ).2, ne_eq, triangleHeight_eq_one_iff hC hZ]

theorem triangle_inter_eq_segment_of_opposite (ho : side A B C * side A B D < 0) :
    convexHull ℝ ({A, B, C} : Set Point) ∩ convexHull ℝ ({A, B, D} : Set Point) =
      segment ℝ A B := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (segment_subset_convexHull (by simp) (by simp))
    (segment_subset_convexHull (by simp) (by simp)))
  rintro Z ⟨hC, hD⟩
  by_contra hz
  have hp := mul_pos ((side_mul_pos_iff_notMem_base (left_ne_zero_of_mul ho.ne) hC).mpr hz)
    ((side_mul_pos_iff_notMem_base (right_ne_zero_of_mul ho.ne) hD).mpr hz)
  rw [mul_mul_mul_comm] at hp
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) ho.le).not_gt hp

end Plane

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {d : P.dual.Dart} {u v : P.vertices} {x y : P.vertices → ℝ}

theorem closedHinge_eq_segment (d : P.dual.Dart)
    (he : (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val = s(u.val, v.val)) :
    closedHinge d = segment ℝ (P.vertex u) (P.vertex v) := by
  rw [closedHinge, he, Sym2.toFinset_mk_eq, simplex_pair]

theorem develop_image_closedHinge (X : P.vertices → Point) (d : P.dual.Dart)
    (he : (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val = s(u.val, v.val)) :
    P.develop X '' closedHinge d = segment ℝ (X u) (X v) := by
  rw [closedHinge_eq_segment d he, develop_image_segment, develop_vertex, develop_vertex]

theorem OppositeTips.develop_image_inter_eq_hinge (ho : P.OppositeTips X) (d : P.dual.Dart) :
    P.develop X '' P.simplex d.fst.val ∩ P.develop X '' P.simplex d.snd.val =
      P.develop X '' closedHinge d := by
  obtain ⟨i, j, k, l, he, hf, hg, hne⟩ := exists_adjacent_triples d.adj
  have hk : {i.val, j.val, k.val} ∈ P.faces := hf ▸ d.fst.property
  have hl : {i.val, j.val, l.val} ∈ P.faces := hg ▸ d.snd.property
  rw [hf, hg, develop_image_triple, develop_image_triple, develop_image_closedHinge X d he]
  exact triangle_inter_eq_segment_of_opposite (ho i j k l hk hl hne)

def hingePair (d : P.dual.Dart) : Set (P.vertices → ℝ) :=
  P.simplex d.fst.val ∪ P.simplex d.snd.val

theorem closedHinge_subset_hingePair (d : P.dual.Dart) : closedHinge d ⊆ hingePair d := by
  rw [closedHinge_eq_inter]
  exact Set.inter_subset_left.trans Set.subset_union_left

theorem hingePair_subset_realization (d : P.dual.Dart) : hingePair d ⊆ P.realization :=
  Set.union_subset (face_subset_realization d.fst) (face_subset_realization d.snd)

theorem isCompact_hingePair (d : P.dual.Dart) : IsCompact (hingePair d) :=
  (P.isCompact_simplex d.fst.val).union (P.isCompact_simplex d.snd.val)

theorem develop_image_hingePair (X : P.vertices → Point) (d : P.dual.Dart) :
    P.develop X '' hingePair d =
      P.develop X '' P.simplex d.fst.val ∪ P.develop X '' P.simplex d.snd.val :=
  Set.image_union _ _ _

theorem Nondegenerate.eq_of_develop_eq_across_hinge (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (hx : x ∈ P.simplex d.fst.val) (hy : y ∈ P.simplex d.snd.val)
    (hxy : P.develop X x = P.develop X y) : x = y := by
  apply hX.eq_of_develop_eq_on_hinge (d := d) hx hy hxy
  rw [← ho.develop_image_inter_eq_hinge d]
  exact ⟨Set.mem_image_of_mem _ hx, y, hy, hxy.symm⟩

theorem Nondegenerate.injOn_develop_hingePair (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (d : P.dual.Dart) : Set.InjOn (P.develop X) (hingePair d) := by
  rintro x (hx | hx) y (hy | hy) hxy
  · exact injOn_develop_simplex (hX d.fst) hx hy hxy
  · exact hX.eq_of_develop_eq_across_hinge ho (d := d) hx hy hxy
  · exact (hX.eq_of_develop_eq_across_hinge ho (d := d) hy hx hxy.symm).symm
  · exact injOn_develop_simplex (hX d.snd) hx hy hxy

theorem Nondegenerate.develop_mem_closedHinge_iff (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (hx : x ∈ hingePair d) :
    P.develop X x ∈ P.develop X '' closedHinge d ↔ x ∈ closedHinge d :=
  (hX.injOn_develop_hingePair ho d).mem_image_iff (closedHinge_subset_hingePair d) hx

theorem isClosedEmbedding_develop_hingePair (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (d : P.dual.Dart) :
    Topology.IsClosedEmbedding ((hingePair d).domRestrict (P.develop X)) := by
  let _ := isCompact_iff_compactSpace.mp (isCompact_hingePair d)
  exact (P.develop X).continuous.continuousOn.domRestrict.isClosedEmbedding
    (hX.injOn_develop_hingePair ho d).injective

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
