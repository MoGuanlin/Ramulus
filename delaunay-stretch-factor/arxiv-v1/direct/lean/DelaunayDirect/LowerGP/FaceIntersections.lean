module

public import DelaunayDirect.LowerGP.SideIntersections

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.RhombusSort

open Set

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S}
    {i j : Fin D.faces.length} {u v : D.Vertex} {G : Face D.Vertex} {J : Hinge D.Vertex}
    {x : Point}

def faceVertices (D : RhombusSort S) (i : Fin D.faces.length) : Set D.Vertex :=
  {u | i ∈ D.incidentFaces u}

theorem mem_faceVertices_iff : u ∈ D.faceVertices i ↔ i ∈ D.incidentFaces u := Iff.rfl

theorem faceVertices_eq (D : RhombusSort S) (i : Fin D.faces.length) :
    D.faceVertices i = {(D.faces.get i).src, (D.faces.get i).dst, (D.faces.get i).apex} := by
  ext u
  rw [mem_faceVertices_iff, mem_incidentFaces_iff, mem_insert_iff, mem_insert_iff,
    mem_singleton_iff]

theorem face_hull_eq_convexHull_faceVertices (D : RhombusSort S) (i : Fin D.faces.length) :
    ((D.faces.get i).map D.site).hull =
      convexHull ℝ ((fun u => (D.site u).point) '' D.faceVertices i) := by
  rw [D.faceVertices_eq, image_insert_eq, image_insert_eq, image_singleton]
  rfl

theorem exists_side_of_mem_faceVertices (hu : u ∈ D.faceVertices i) (hv : v ∈ D.faceVertices i)
    (hne : u ≠ v) : ∃ G ∈ (D.faces.get i).sides, s(u, v) = s(G.src, G.dst) := by
  obtain ⟨A, ha, rfl⟩ := hu
  rcases (mem_incidentFaces_iff_of_mem_sides ha).mp hv with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨A, ha, rfl⟩
  · refine ⟨A.rot.rot, ?_, Sym2.eq_swap⟩
    rw [← Face.sides_eq_of_mem_sides ha]
    simp [Face.sides]

def HingeBetween (D : RhombusSort S) (i j : Fin D.faces.length) (J : Hinge D.Vertex) : Prop :=
  (J.before ∈ (D.faces.get i).sides ∧ J.after ∈ (D.faces.get j).sides) ∨
  (J.before ∈ (D.faces.get j).sides ∧ J.after ∈ (D.faces.get i).sides)

theorem HingeBetween.symm (hij : D.HingeBetween i j J) : D.HingeBetween j i J := Or.symm hij

theorem Built.face_hull_inter_of_hinge (B : Built h k D) (hJ : J ∈ D.hinges)
    (hij : D.HingeBetween i j J) :
    ((D.faces.get i).map D.site).hull ∩ ((D.faces.get j).map D.site).hull =
      segment ℝ (D.site J.before.src).point (D.site J.before.dst).point := by
  rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · rw [← Face.hull_map_eq_of_mem_sides hi D.site, ← Face.hull_map_eq_of_mem_sides hj D.site]
    exact (B.hinge_hulls hJ).1
  · rw [inter_comm, ← Face.hull_map_eq_of_mem_sides hj D.site,
      ← Face.hull_map_eq_of_mem_sides hi D.site]
    exact (B.hinge_hulls hJ).1

namespace Sorted

variable {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem site_mem_face_hull_inter_iff (u : D.Vertex) (i j : Fin D.faces.length) :
    (D.site u).point ∈ ((D.faces.get i).map D.site).hull ∩ ((D.faces.get j).map D.site).hull ↔
      u ∈ D.faceVertices i ∩ D.faceVertices j := by
  rw [mem_inter_iff, H.site_mem_face_hull_iff, H.site_mem_face_hull_iff]
  rfl

theorem faceVertices_inter_of_hinge (hJ : J ∈ D.hinges) (hij : D.HingeBetween i j J) :
    D.faceVertices i ∩ D.faceVertices j = {J.before.src, J.before.dst} := by
  ext u
  rw [← H.site_mem_face_hull_inter_iff, H.built.face_hull_inter_of_hinge hJ hij,
    H.site_mem_segment_iff (H.built.hinge_mem_faceSides hJ).1, mem_insert_iff, mem_singleton_iff]

theorem exists_hinge_of_shared_open_side (hij : i ≠ j) (hg : G ∈ (D.faces.get i).sides)
    (hx : x ∈ openSegment ℝ (D.site G.src).point (D.site G.dst).point)
    (hy : x ∈ ((D.faces.get j).map D.site).hull) :
    ∃ J ∈ D.hinges, D.HingeBetween i j J ∧
      x ∈ openSegment ℝ (D.site J.before.src).point (D.site J.before.dst).point := by
  have hs := mem_faceSides_of_mem_sides (D.faces.get_mem i) hg
  have hi : x ∈ ((D.faces.get i).map D.site).hull := by
    rw [← Face.hull_map_eq_of_mem_sides hg D.site]
    exact (G.map D.site).segment_subset_hull (openSegment_subset_segment ℝ _ _ hx)
  rcases H.built.mem_faceSides_iff.mp hs with hb | ⟨J, hJ, hside⟩
  · exact (hij ((H.existsUnique_face_of_mem_boundary hb hx).unique hi hy)).elim
  rw [openSegment_eq_of_sym2_eq (H.built.sym2_eq_of_mem_hinge hJ hside)] at hx
  obtain ⟨a, b, _, ha, hb, hu⟩ := H.hinge_incident_faces hJ
  refine ⟨J, hJ, ?_, hx⟩
  have hi' := (hu x hx i).mp hi
  have hj' := (hu x hx j).mp hy
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact (hij rfl).elim
  · exact .inl ⟨ha, hb⟩
  · exact .inr ⟨ha, hb⟩
  · exact (hij rfl).elim

theorem mem_face_hull_inter_iff (hij : i ≠ j) :
    x ∈ ((D.faces.get i).map D.site).hull ∩ ((D.faces.get j).map D.site).hull ↔
      x ∈ (fun u => (D.site u).point) '' (D.faceVertices i ∩ D.faceVertices j) ∨
      ∃ J ∈ D.hinges, D.HingeBetween i j J ∧
        x ∈ openSegment ℝ (D.site J.before.src).point (D.site J.before.dst).point := by
  constructor
  · intro hx
    have hf := (mem_frontier_iff_notMem_interior hx.1).mpr fun hi =>
      Set.disjoint_left.mp (H.disjoint_face_interior_hull hij) hi hx.2
    obtain ⟨G, hg, hs⟩ := (H.built.mem_frontier_face_hull_iff i).mp hf
    rw [← insert_endpoints_openSegment, mem_insert_iff, mem_insert_iff] at hs
    rcases hs with rfl | rfl | ho
    · exact .inl ⟨_, (H.site_mem_face_hull_inter_iff _ i j).mp hx, rfl⟩
    · exact .inl ⟨_, (H.site_mem_face_hull_inter_iff _ i j).mp hx, rfl⟩
    · exact .inr (H.exists_hinge_of_shared_open_side hij hg ho hx.2)
  · rintro (⟨u, hu, rfl⟩ | ⟨J, hJ, hpair, ho⟩)
    · exact (H.site_mem_face_hull_inter_iff u i j).mpr hu
    · rw [H.built.face_hull_inter_of_hinge hJ hpair]
      exact openSegment_subset_segment ℝ _ _ ho

theorem face_hull_inter (i j : Fin D.faces.length) :
    ((D.faces.get i).map D.site).hull ∩ ((D.faces.get j).map D.site).hull =
      convexHull ℝ ((fun u => (D.site u).point) '' (D.faceVertices i ∩ D.faceVertices j)) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [inter_self, inter_self, D.face_hull_eq_convexHull_faceVertices]
  refine Subset.antisymm ?_ (convexHull_min ?_ ((convex_convexHull ℝ _).inter
    (convex_convexHull ℝ _)))
  · intro x hx
    rcases (H.mem_face_hull_inter_iff hij).mp hx with hu | ⟨J, hJ, hpair, ho⟩
    · exact subset_convexHull ℝ _ hu
    · rw [H.faceVertices_inter_of_hinge hJ hpair, image_pair, convexHull_pair]
      exact openSegment_subset_segment ℝ _ _ ho
  · rintro _ ⟨u, hu, rfl⟩
    exact (H.site_mem_face_hull_inter_iff u i j).mpr hu

theorem nontrivial_faceVertices_inter_iff (hij : i ≠ j) :
    (D.faceVertices i ∩ D.faceVertices j).Nontrivial ↔
      ∃ J ∈ D.hinges, D.HingeBetween i j J := by
  constructor
  · rintro ⟨u, hu, v, hv, hne⟩
    obtain ⟨G, hg, heq⟩ := exists_side_of_mem_faceVertices hu.1 hv.1 hne
    have hm := midpoint_mem_openSegment (𝕜 := ℝ) (D.site u).point (D.site v).point
    have hj := (convex_convexHull ℝ _).openSegment_subset
      (site_mem_face_hull_of_incident hu.2) (site_mem_face_hull_of_incident hv.2) hm
    rw [openSegment_eq_of_sym2_eq heq] at hm
    obtain ⟨J, hJ, hpair, _⟩ := H.exists_hinge_of_shared_open_side hij hg hm hj
    exact ⟨J, hJ, hpair⟩
  · rintro ⟨J, hJ, hpair⟩
    rw [H.faceVertices_inter_of_hinge hJ hpair]
    have hc := H.built.clockwise_of_mem_faceSides (H.built.hinge_mem_faceSides hJ).1
    exact nontrivial_pair fun e =>
      hc.src_point_ne_dst_point (congrArg (fun u => (D.site u).point) e)

end Sorted

end DelaunayDirect.LowerGP.RhombusSort
