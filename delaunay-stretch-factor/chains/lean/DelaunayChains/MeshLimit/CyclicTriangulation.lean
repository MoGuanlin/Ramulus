module

public import DelaunayChains.MeshLimit.CyclicSubpolygons
public import DelaunayChains.MeshLimit.PrescribedEdges

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set

structure CyclicTriangulation (O : Disk) (V : Set Pt) where
  on_circle : V ⊆ O.circle
  triangles : Finset Triangle
  nonempty : triangles.Nonempty
  vertices_subset : ∀ T ∈ triangles, (T.vertices : Set Pt) ⊆ V
  cover : ∀ p ∈ convexHull ℝ V, ∃ T ∈ triangles, p ∈ T.region
  common_face : ∀ T ∈ triangles, ∀ U ∈ triangles,
    T.region ∩ U.region = convexHull ℝ ((T.vertices : Set Pt) ∩ (U.vertices : Set Pt))

variable {O : Disk} {V : Set Pt} {E : Set (Sym2 Pt)} {a b : Pt}

namespace CyclicTriangulation

variable (P : CyclicTriangulation O V)

def Preserves (E : Set (Sym2 Pt)) : Prop :=
  ∀ ⦃u v : Pt⦄, CyclicChord O V u v → s(u, v) ∈ E →
    ∃ T ∈ P.triangles, u ∈ T.vertices ∧ v ∈ T.vertices

theorem circumdisk_eq {T : Triangle} (hT : T ∈ P.triangles) : T.circumdisk = O :=
  T.circumdisk_eq_of_vertices_subset_circle ((P.vertices_subset T hT).trans P.on_circle)

theorem uses_vertex {p : Pt} (hp : p ∈ V) : ∃ T ∈ P.triangles, p ∈ T.vertices := by
  obtain ⟨T, hT, ht⟩ := P.cover p (subset_convexHull ℝ _ hp)
  exact ⟨T, hT, mem_of_mem_circle_hull ((P.vertices_subset T hT).trans P.on_circle)
    (P.on_circle hp) ht⟩

theorem edge_of_exposed (hf : V.Finite) (h : CyclicChord O V a b)
    (he : IsExposed ℝ (convexHull ℝ V) (segment ℝ a b)) :
    ∃ T ∈ P.triangles, a ∈ T.vertices ∧ b ∈ T.vertices := by
  have hm := midpoint_mem_openSegment (𝕜 := ℝ) a b
  obtain ⟨T, hT, ht⟩ := P.cover _ (h.segment_subset (openSegment_subset_segment _ _ _ hm))
  exact ⟨T, hT, h.endpoints_of_exposed hf he (P.vertices_subset T hT) ht hm⟩

def single (T : Triangle) : CyclicTriangulation T.circumdisk (T.vertices : Set Pt) where
  on_circle := T.on_circle
  triangles := {T}
  nonempty := Finset.singleton_nonempty _
  vertices_subset := by simp
  cover := by simp [Triangle.region]
  common_face := by simp [Triangle.region]

theorem single_preserves (T : Triangle) (E : Set (Sym2 Pt)) : (single T).Preserves E :=
  fun _ _ h _ => ⟨T, Finset.mem_singleton_self _, h.left, h.right⟩

section Glue

open scoped Classical

variable (h : CyclicChord O V a b) (hf : V.Finite)
  (L : CyclicTriangulation O (cutVertices V a b))
  (R : CyclicTriangulation O (cutVertices V b a))

def glue : CyclicTriangulation O V where
  on_circle := h.on_circle
  triangles := L.triangles ∪ R.triangles
  nonempty := L.nonempty.mono Finset.subset_union_left
  vertices_subset := by
    intro T hT
    rcases Finset.mem_union.mp hT with ht | ht
    · exact (L.vertices_subset T ht).trans (cutVertices_subset ..)
    · exact (R.vertices_subset T ht).trans (cutVertices_subset ..)
  cover := by
    intro p hp
    rcases h.hull_union.symm.subset hp with hl | hr
    · obtain ⟨T, hT, ht⟩ := L.cover p hl
      exact ⟨T, Finset.mem_union_left _ hT, ht⟩
    · obtain ⟨T, hT, ht⟩ := R.cover p hr
      exact ⟨T, Finset.mem_union_right _ hT, ht⟩
  common_face := by
    intro T hT U hU
    rcases Finset.mem_union.mp hT with ht | ht <;> rcases Finset.mem_union.mp hU with hu | hu
    · exact L.common_face T ht U hu
    · exact h.hull_inter_hull_of_cut hf (L.vertices_subset T ht) (R.vertices_subset U hu)
    · exact h.symm.hull_inter_hull_of_cut hf (R.vertices_subset T ht) (L.vertices_subset U hu)
    · exact R.common_face T ht U hu

theorem glue_preserves (hE : E.PairwiseDisjoint edgeInterior) (he : s(a, b) ∈ E)
    (hl : L.Preserves E) (hr : R.Preserves E) : (glue h hf L R).Preserves E := by
  intro u v c huv
  have hs : {u, v} ⊆ cutVertices V a b ∨ {u, v} ⊆ cutVertices V b a := by
    rcases eq_or_ne s(a, b) s(u, v) with e | ne
    · left
      rw [← pair_eq_pair_iff.mpr (Sym2.eq_iff.mp e)]
      exact pair_subset h.cut.left h.cut.right
    · exact h.same_cut_of_disjoint c.left c.right (hE he huv ne)
  rcases hs with hs | hs
  · obtain ⟨hu, hv⟩ := pair_subset_iff.mp hs
    obtain ⟨T, ht, hT⟩ := hl ⟨L.on_circle, hu, hv, c.ne⟩ huv
    exact ⟨T, Finset.mem_union_left _ ht, hT⟩
  · obtain ⟨hu, hv⟩ := pair_subset_iff.mp hs
    obtain ⟨T, ht, hT⟩ := hr ⟨R.on_circle, hu, hv, c.ne⟩ huv
    exact ⟨T, Finset.mem_union_right _ ht, hT⟩

end Glue

end CyclicTriangulation

theorem three_le_ncard_of_not_collinear (hf : V.Finite) (hn : ¬Collinear ℝ V) :
    3 ≤ V.ncard := by
  by_contra! h
  rcases (Nat.le_of_lt_succ h).eq_or_lt with he | hl
  · obtain ⟨a, b, _, rfl⟩ := ncard_eq_two.mp he
    exact hn (collinear_pair ℝ a b)
  obtain ⟨a, ha⟩ := (ncard_le_one_iff_subset_singleton hf).mp (Nat.le_of_lt_succ hl)
  exact hn ((collinear_singleton ℝ a).subset ha)

private theorem exists_cut_for_prescriptions (hV : V ⊆ O.circle) (hf : V.Finite)
    (hgt : 3 < V.ncard) (E : Set (Sym2 Pt)) :
    ∃ a b, CyclicDiagonal O V a b ∧ (s(a, b) ∈ E ∨
      ∀ ⦃u v⦄, CyclicChord O V u v → s(u, v) ∈ E →
        IsExposed ℝ (convexHull ℝ V) (segment ℝ u v)) := by
  by_cases hex : ∃ a b, CyclicDiagonal O V a b ∧ s(a, b) ∈ E
  · obtain ⟨a, b, d, he⟩ := hex
    exact ⟨a, b, d, .inl he⟩
  obtain ⟨a, b, d⟩ := exists_cyclicDiagonal hV hf hgt
  exact ⟨a, b, d, .inr fun u v c he =>
    c.exposed_or_diagonal.resolve_right fun hd => hex ⟨u, v, hd, he⟩⟩

theorem exists_cyclicTriangulation (hV : V ⊆ O.circle) (hf : V.Finite)
    (hn : ¬Collinear ℝ V) (hE : E.PairwiseDisjoint edgeInterior) :
    ∃ P : CyclicTriangulation O V, P.Preserves E := by
  induction V using (measure (fun W : Set Pt => W.ncard)).wf.induction with | _ V ih =>
  rcases (three_le_ncard_of_not_collinear hf hn).eq_or_lt with he | hgt
  · rw [ncard_eq_toFinset_card _ hf] at he
    let T : Triangle := ⟨hf.toFinset, he.symm, O, by rwa [hf.coe_toFinset]⟩
    rw [← hf.coe_toFinset]
    exact ⟨CyclicTriangulation.single T, CyclicTriangulation.single_preserves T E⟩
  obtain ⟨a, b, d, hchoice⟩ := exists_cut_for_prescriptions hV hf hgt E
  obtain ⟨L, hl⟩ := ih _ (d.cut_ncard_lt hf) d.cut.on_circle
    (hf.subset (cutVertices_subset ..)) d.cut_noncollinear
  obtain ⟨R, hr⟩ := ih _ (d.symm.cut_ncard_lt hf) d.symm.cut.on_circle
    (hf.subset (cutVertices_subset ..)) d.symm.cut_noncollinear
  let P := CyclicTriangulation.glue d.toCyclicChord hf L R
  refine ⟨P, ?_⟩
  rcases hchoice with he | exposed
  · exact CyclicTriangulation.glue_preserves d.toCyclicChord hf L R hE he hl hr
  · exact fun _ _ c e => P.edge_of_exposed hf c (exposed c e)

def triangulateCell {S : Finset Pt} (hO : O ∈ retainedDisks S)
    (hE : E.PairwiseDisjoint edgeInterior) : CyclicTriangulation O (O.boundarySites S) :=
  (exists_cyclicTriangulation inter_subset_right (O.boundarySites_finite S)
    (retained_noncollinear hO) hE).choose

theorem triangulateCell_preserves {S : Finset Pt} (hO : O ∈ retainedDisks S)
    (hE : E.PairwiseDisjoint edgeInterior) : (triangulateCell hO hE).Preserves E :=
  (exists_cyclicTriangulation inter_subset_right (O.boundarySites_finite S)
    (retained_noncollinear hO) hE).choose_spec

end DelaunayChains.MeshLimit
