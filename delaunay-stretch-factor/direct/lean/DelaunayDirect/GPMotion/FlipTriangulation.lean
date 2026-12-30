module

public import DelaunayDirect.GPMotion.FlipQuadrilateral

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

theorem affineIndependent_triangle_vertices (V : Triangle) :
    AffineIndependent ℝ (Subtype.val : V.vertices → Pt) := by
  classical
  obtain ⟨a, b, c, _, _, _, he⟩ := Finset.card_eq_three.mp V.card_vertices
  have hn := V.noncollinear
  change AffineIndependent ℝ (Subtype.val : ↥(V.vertices : Set Pt) → Pt)
  rw [he, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hn ⊢
  have hr : Set.range ![a, b, c] = ({a, b, c} : Set Pt) := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
  rw [← hr]
  exact (affineIndependent_iff_not_collinear_set.mpr hn).range

theorem triangle_common_face_of_inter_subset {W V X : Triangle}
    (hsub : W.region ∩ V.region ⊆ convexHull ℝ ((W.vertices : Set Pt) ∩ X.vertices))
    (hface : X.region ∩ V.region = convexHull ℝ ((X.vertices : Set Pt) ∩ V.vertices)) :
    W.region ∩ V.region = convexHull ℝ ((W.vertices : Set Pt) ∩ V.vertices) := by
  classical
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  intro z hz
  have hw := hsub hz
  have hx : z ∈ X.region := convexHull_mono Set.inter_subset_right hw
  have hv := hface.subset ⟨hx, hz.2⟩
  have he := (affineIndependent_triangle_vertices X).convexHull_inter
    (t₁ := W.vertices ∩ X.vertices) (t₂ := X.vertices ∩ V.vertices)
    Finset.inter_subset_right Finset.inter_subset_left
  rw [Finset.coe_inter, Finset.coe_inter] at he
  refine convexHull_mono ?_ (he.symm.subset ⟨hw, hv⟩)
  exact fun _ hp => ⟨hp.1.1, hp.2.2⟩

namespace FlipQuadrilateral

variable {S : Finset Pt} {D : DelaunayTriangulation S} {a b c d : S}
    {T U V W : Triangle} (q : FlipQuadrilateral D a b c d T U)
include q

theorem inter_hull (hw : W ∈ D.triangles) :
    W.region ∩ convexHull ℝ {a.val, b.val, c.val, d.val} =
      convexHull ℝ ((W.vertices : Set Pt) ∩ {a.val, b.val, c.val, d.val}) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rw [← q.old_union, Set.inter_union_distrib_left, D.common_face W hw T q.first.mem,
    D.common_face W hw U q.second.mem, ← q.old_vertices_union]
  exact Set.union_subset (convexHull_mono (Set.inter_subset_inter_right _ Set.subset_union_left))
    (convexHull_mono (Set.inter_subset_inter_right _ Set.subset_union_right))

theorem exists_replacement_of_subset {P : Set Pt} (hp : P ⊆ {a.val, b.val, c.val, d.val})
    (hn : ¬(a.val ∈ P ∧ c.val ∈ P)) :
    ∃ X ∈ q.replacement.triangles, P ⊆ (X.vertices : Set Pt) := by
  by_cases ha : a.val ∈ P
  · have hc : c.val ∉ P := fun hc => hn ⟨ha, hc⟩
    refine ⟨q.triangleA, q.mem_replacement.mpr (Or.inl rfl), ?_⟩
    rw [Set.insert_comm b.val c.val, Set.insert_comm a.val c.val,
      Set.subset_insert_iff_of_notMem hc] at hp
    rwa [q.vertices_triangleA]
  · refine ⟨q.triangleC, q.mem_replacement.mpr (Or.inr rfl), ?_⟩
    rw [Set.subset_insert_iff_of_notMem ha, Set.insert_comm b.val c.val] at hp
    rwa [q.vertices_triangleC]

theorem misses_endpoint (hw : W ∈ D.triangles) (ht : W ≠ T) (hu : W ≠ U) :
    ¬(a.val ∈ W.vertices ∧ c.val ∈ W.vertices) := by
  intro hac
  have h := (q.first.incidentTriangles_eq_pair q.second q.ne).subset
    (mem_incidentTriangles.mpr ⟨hw, hac⟩)
  exact h.elim ht hu

theorem common_face_replacement (hw : W ∈ D.triangles) (ht : W ≠ T) (hu : W ≠ U)
    (hv : V ∈ q.replacement.triangles) :
    W.region ∩ V.region = convexHull ℝ ((W.vertices : Set Pt) ∩ V.vertices) := by
  obtain ⟨X, hx, hs⟩ := q.exists_replacement_of_subset
    (Set.inter_subset_right (s := (W.vertices : Set Pt)))
    (fun h => q.misses_endpoint hw ht hu ⟨h.1.1, h.2.1⟩)
  refine triangle_common_face_of_inter_subset ?_ (q.replacement.common_face X hx V hv)
  have hV := convexHull_mono (𝕜 := ℝ) (q.replacement.vertices_subset V hv)
  exact (Set.inter_subset_inter_right W.region hV).trans
    ((q.inter_hull hw).subset.trans (convexHull_mono (Set.subset_inter Set.inter_subset_left hs)))

def flippedTriangles : Finset Triangle := by
  classical
  exact (D.triangles \ {T, U}) ∪ q.replacement.triangles

theorem mem_flippedTriangles :
    W ∈ q.flippedTriangles ↔
      (W ∈ D.triangles ∧ W ≠ T ∧ W ≠ U) ∨ W ∈ q.replacement.triangles := by
  classical
  simp only [flippedTriangles, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, not_or]

theorem exists_flipped_triangle {P : Triangle → Prop} (hold : ∃ W ∈ D.triangles, P W)
    (hnew : P T ∨ P U → ∃ V ∈ q.replacement.triangles, P V) :
    ∃ W ∈ q.flippedTriangles, P W := by
  obtain ⟨W, hw, hp⟩ := hold
  by_cases he : W = T ∨ W = U
  · have h : P T ∨ P U := by
      rcases he with rfl | rfl
      · exact Or.inl hp
      · exact Or.inr hp
    obtain ⟨V, hv, hp'⟩ := hnew h
    exact ⟨V, q.mem_flippedTriangles.mpr (Or.inr hv), hp'⟩
  exact ⟨W, q.mem_flippedTriangles.mpr (Or.inl ⟨hw, not_or.mp he⟩), hp⟩

theorem flipped_common_face (hw : W ∈ q.flippedTriangles) (hv : V ∈ q.flippedTriangles) :
    W.region ∩ V.region = convexHull ℝ ((W.vertices : Set Pt) ∩ V.vertices) := by
  rcases q.mem_flippedTriangles.mp hw with ⟨hw, ht, hu⟩ | hw <;>
    rcases q.mem_flippedTriangles.mp hv with ⟨hv, ht', hu'⟩ | hv
  · exact D.common_face W hw V hv
  · exact q.common_face_replacement hw ht hu hv
  · rw [Set.inter_comm, q.common_face_replacement hv ht' hu' hw, Set.inter_comm]
  · exact q.replacement.common_face W hw V hv

def flip : DelaunayTriangulation S where
  triangles := q.flippedTriangles
  nonempty := ⟨q.triangleA, q.mem_flippedTriangles.mpr
    (Or.inr (q.mem_replacement.mpr (Or.inl rfl)))⟩
  vertices_subset := by
    intro W hw
    rcases q.mem_flippedTriangles.mp hw with h | h
    · exact D.vertices_subset W h.1
    · exact q.replacement_vertices_subset h
  uses_sites := by
    intro p hp
    refine q.exists_flipped_triangle (D.uses_sites p hp) fun h => ?_
    rcases q.new_vertices_union.symm.subset (q.old_vertices_union.subset h) with ha | hc
    · exact ⟨_, q.mem_replacement.mpr (Or.inl rfl), ha⟩
    · exact ⟨_, q.mem_replacement.mpr (Or.inr rfl), hc⟩
  cover := fun p hp => q.exists_flipped_triangle (D.cover p hp) fun h =>
    q.replacement.cover p (q.old_union.subset h)
  common_face := fun _ hw _ hv => q.flipped_common_face hw hv
  empty_disk := by
    intro W hw
    rcases q.mem_flippedTriangles.mp hw with h | h
    · exact D.empty_disk W h.1
    · exact q.replacement_empty_disk h

theorem mem_flip_iff :
    W ∈ q.flip.triangles ↔
      (W ∈ D.triangles ∧ W ≠ T ∧ W ≠ U) ∨ W = q.triangleA ∨ W = q.triangleC := by
  rw [← q.mem_replacement]
  exact q.mem_flippedTriangles

theorem mem_flip_of_mem (hw : W ∈ D.triangles) :
    W ∈ q.flip.triangles ↔ W ≠ T ∧ W ≠ U := by
  have hn : W ∉ q.replacement.triangles :=
    fun h => Finset.disjoint_left.mp q.replacement_disjoint h hw
  rw [q.mem_flip_iff, ← q.mem_replacement, or_iff_left hn, and_iff_right hw]

theorem flipped : FlipQuadrilateral q.flip b a d c q.triangleA q.triangleC :=
  ⟨⟨q.mem_flip_iff.mpr (Or.inr (Or.inl rfl)), q.vertices_triangleA⟩,
   ⟨q.mem_flip_iff.mpr (Or.inr (Or.inr rfl)), q.vertices_triangleC⟩, q.new_ne, rfl,
   by rw [Set.inter_comm]; exact q.crossing⟩

end FlipQuadrilateral

end DelaunayDirect.GPMotion
