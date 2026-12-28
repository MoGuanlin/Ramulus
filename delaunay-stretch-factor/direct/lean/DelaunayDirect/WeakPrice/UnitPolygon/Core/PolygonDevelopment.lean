module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonFacewiseSegments

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {s : Finset ι}
  {x y z : P.vertices → ℝ} {X Y : P.vertices → Point}

def develop (P : Polygon ι) (X : P.vertices → Point) : (P.vertices → ℝ) →L[ℝ] Point :=
  LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ X)

theorem develop_apply (X : P.vertices → Point) (x : P.vertices → ℝ) :
    P.develop X x = ∑ v, x v • X v := rfl

@[simp] theorem develop_vertex (X : P.vertices → Point) (v : P.vertices) :
    P.develop X (P.vertex v) = X v := by
  simp [develop, vertex]

section Images

variable (X : P.vertices → Point)

@[simp] theorem develop_lineMap (x y : P.vertices → ℝ) (r : ℝ) :
    P.develop X (AffineMap.lineMap x y r) =
      AffineMap.lineMap (P.develop X x) (P.develop X y) r :=
  (P.develop X).toLinearMap.toAffineMap.apply_lineMap x y r

@[simp] theorem develop_image_segment (x y : P.vertices → ℝ) :
    P.develop X '' segment ℝ x y = segment ℝ (P.develop X x) (P.develop X y) :=
  image_segment ℝ (P.develop X).toLinearMap.toAffineMap x y

@[simp] theorem develop_image_openSegment (x y : P.vertices → ℝ) :
    P.develop X '' openSegment ℝ x y = openSegment ℝ (P.develop X x) (P.develop X y) :=
  image_openSegment ℝ (P.develop X).toLinearMap.toAffineMap x y

theorem develop_image_simplex (s : Finset ι) :
    P.develop X '' P.simplex s = convexHull ℝ (X '' {v : P.vertices | v.val ∈ s}) := by
  rw [simplex_eq_convexHull]
  refine ((P.develop X).toLinearMap.image_convexHull _).trans ?_
  simp only [ContinuousLinearMap.coe_coe, Set.image_image, develop_vertex]

theorem develop_image_pair (u v : P.vertices) :
    P.develop X '' P.simplex {u.val, v.val} = segment ℝ (X u) (X v) := by
  rw [simplex_pair, develop_image_segment, develop_vertex, develop_vertex]

private theorem labels_triple (u v w : P.vertices) :
    {a : P.vertices | a.val ∈ ({u.val, v.val, w.val} : Finset ι)} = {u, v, w} := by
  ext; simp

theorem develop_image_triple (u v w : P.vertices) :
    P.develop X '' P.simplex {u.val, v.val, w.val} = convexHull ℝ {X u, X v, X w} := by
  rw [develop_image_simplex, labels_triple, Set.image_insert_eq, Set.image_pair]

end Images

private theorem sum_over_labels {E : Type*} [AddCommMonoid E] (g : P.vertices → E)
    (hg : ∀ v : P.vertices, v.val ∉ s → g v = 0) :
    ∑ v : {v : P.vertices // v.val ∈ s}, g v.val = ∑ v, g v :=
  Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun v hv => hg v fun h => hv ⟨⟨v, h⟩, rfl⟩) (fun _ => rfl)

theorem sum_simplex_coords (hx : x ∈ P.simplex s) :
    ∑ v : {v : P.vertices // v.val ∈ s}, x v.val = 1 :=
  (sum_over_labels x hx.2.2).trans hx.2.1

theorem develop_eq_sum_simplex (X : P.vertices → Point) (hx : x ∈ P.simplex s) :
    P.develop X x = ∑ v : {v : P.vertices // v.val ∈ s}, x v.val • X v.val :=
  (sum_over_labels (fun v => x v • X v) (s := s) fun v hv => by simp [hx.2.2 v hv]).symm

theorem injOn_develop_simplex (hX : AffineIndepOn ℝ X {v : P.vertices | v.val ∈ s}) :
    Set.InjOn (P.develop X) (P.simplex s) := by
  intro x hx y hy h
  rw [develop_eq_sum_simplex X hx, develop_eq_sum_simplex X hy] at h
  have hsum := (sum_simplex_coords hx).trans (sum_simplex_coords hy).symm
  funext v
  by_cases hv : v.val ∈ s
  · exact hX.affineIndependent.eq_of_sum_eq_sum hsum h ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [hx.2.2 v hv, hy.2.2 v hv]

theorem isClosedEmbedding_develop_simplex
    (hX : AffineIndepOn ℝ X {v : P.vertices | v.val ∈ s}) :
    Topology.IsClosedEmbedding ((P.simplex s).domRestrict (P.develop X)) := by
  let _ := isCompact_iff_compactSpace.mp (P.isCompact_simplex s)
  exact (P.develop X).continuous.continuousOn.domRestrict.isClosedEmbedding
    (injOn_develop_simplex hX).injective

theorem develop_mem_openSegment_iff (hX : AffineIndepOn ℝ X {v : P.vertices | v.val ∈ s})
    (hx : x ∈ P.simplex s) (hy : y ∈ P.simplex s) (hz : z ∈ P.simplex s) :
    P.develop X z ∈ openSegment ℝ (P.develop X x) (P.develop X y) ↔ z ∈ openSegment ℝ x y := by
  rw [← develop_image_openSegment]
  exact (injOn_develop_simplex hX).mem_image_iff
    ((openSegment_subset_segment ℝ x y).trans ((P.convex_simplex s).segment_subset hx hy)) hz

def Nondegenerate (P : Polygon ι) (X : P.vertices → Point) : Prop :=
  ∀ f : P.faces, AffineIndepOn ℝ X {v : P.vertices | v.val ∈ f.val}

theorem exists_face_triple (f : P.faces) :
    ∃ u v w : P.vertices, f.val = {u.val, v.val, w.val} := by
  obtain ⟨a, b, c, _, _, _, h⟩ := Finset.card_eq_three.mp (card_face f.property)
  have hs : f.val ⊆ P.vertices := fun _ hv => mem_vertices.mpr ⟨_, f.property, hv⟩
  rw [h] at hs
  exact ⟨⟨a, hs (by simp)⟩, ⟨b, hs (by simp)⟩, ⟨c, hs (by simp)⟩, h⟩

theorem affineIndepOn_face_iff (u v w : P.vertices) (hf : {u.val, v.val, w.val} ∈ P.faces) :
    AffineIndepOn ℝ X {a : P.vertices | a.val ∈ ({u.val, v.val, w.val} : Finset ι)} ↔
      ¬ Collinear ℝ ({X u, X v, X w} : Set Point) := by
  obtain ⟨huv, huw, hvw⟩ := Finset.card_triple_eq_three_iff.mp (card_face hf)
  have hu : u ∉ ({v, w} : Set P.vertices) := by
    simp [Subtype.coe_ne_coe.mp huv, Subtype.coe_ne_coe.mp huw]
  rw [labels_triple, affineIndepOn_insert ℝ hu,
    affineIndepOn_pair_iff ℝ (Subtype.coe_ne_coe.mp hvw), Set.image_pair]
  refine ⟨fun ⟨hne, hn⟩ hc => hn ?_, fun h => ⟨ne₂₃_of_not_collinear h,
    fun hm => h (collinear_insert_of_mem_affineSpan_pair hm)⟩⟩
  exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne

theorem nondegenerate_iff :
    P.Nondegenerate X ↔ ∀ u v w : P.vertices, {u.val, v.val, w.val} ∈ P.faces →
      ¬ Collinear ℝ ({X u, X v, X w} : Set Point) := by
  refine ⟨fun h u v w hf => (affineIndepOn_face_iff u v w hf).mp (h ⟨_, hf⟩), fun h f => ?_⟩
  obtain ⟨u, v, w, he⟩ := exists_face_triple f
  have hf : {u.val, v.val, w.val} ∈ P.faces := he ▸ f.property
  rw [he, affineIndepOn_face_iff u v w hf]
  exact h u v w hf

theorem Nondegenerate.injOn_edge (hX : P.Nondegenerate X) {e : Sym2 ι} (he : e ∈ P.edges) :
    Set.InjOn (P.develop X) (P.simplex e.toFinset) := by
  obtain ⟨s, hs, he⟩ := Finset.mem_biUnion.mp he
  exact (injOn_develop_simplex (hX ⟨s, hs⟩)).mono (edge_subset_face (f := ⟨s, hs⟩) he)

theorem Nondegenerate.edge_pos (hX : P.Nondegenerate X) {u v : P.vertices}
    (he : s(u.val, v.val) ∈ P.edges) : 0 < dist (X u) (X v) := by
  obtain ⟨s, hs, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨hne, hu, hv⟩ := Geometry.mk_mem_faceSides.mp he
  exact dist_pos.mpr ((hX ⟨s, hs⟩).injOn.ne hu hv fun h => hne (congrArg Subtype.val h))

theorem Nondegenerate.eq_of_develop_eq_on_hinge (hX : P.Nondegenerate X) {d : P.dual.Dart}
    (hx : x ∈ P.simplex d.fst.val) (hy : y ∈ P.simplex d.snd.val)
    (hxy : P.develop X x = P.develop X y) (hh : P.develop X x ∈ P.develop X '' closedHinge d) :
    x = y := by
  rw [closedHinge_eq_inter] at hh
  obtain ⟨z, ⟨hz, hz'⟩, h⟩ := hh
  exact (injOn_develop_simplex (hX d.fst) hx hz h.symm).trans
    (injOn_develop_simplex (hX d.snd) hz' hy (h.trans hxy))

variable {u v : P.faces} {p : P.dual.Walk u v} {q : Fin (p.darts.length + 2) → P.vertices → ℝ}

theorem Facewise.develop_dist_eq_zero_iff (hq : Facewise p q) (hX : P.Nondegenerate X)
    (i : Fin (p.darts.length + 1)) :
    dist (P.develop X (q i.castSucc)) (P.develop X (q i.succ)) = 0 ↔ q i.castSucc = q i.succ :=
  dist_eq_zero.trans ((injOn_develop_simplex (hX _)).eq_iff (hq i).1 (hq i).2)

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
