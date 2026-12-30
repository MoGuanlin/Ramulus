module

public import DelaunayStretch.LowerBound.PolygonTriangulation
import Mathlib.Data.Finset.Union

@[expose] public noncomputable section

namespace DelaunayStretch.ParabolicLift
open scoped Classical

variable {S : Finset Pt} {O : Disk} {T : Triangle}
  (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤) (u : S)

def facetTriangles : Finset Triangle :=
  (facetDisks S).attach.biUnion fun A => (facetTriangulation hspan u A.property).triangles

theorem mem_facetTriangles :
    T ∈ facetTriangles hspan u ↔
      ∃ (A : Disk) (hA : A ∈ facetDisks S), T ∈ (facetTriangulation hspan u hA).triangles := by
  simp only [facetTriangles, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]

theorem facetTriangulation_triangles_subset (hO : O ∈ facetDisks S) :
    (facetTriangulation hspan u hO).triangles ⊆ facetTriangles hspan u :=
  fun _ hT => (mem_facetTriangles hspan u).mpr ⟨O, hO, hT⟩

theorem vertices_subset_facetTriangles (hT : T ∈ facetTriangles hspan u) : T.vertices ⊆ S := by
  obtain ⟨A, hA, ht⟩ := (mem_facetTriangles hspan u).mp hT
  refine ((facetTriangulation hspan u hA).vertices_subset T ht).trans ?_
  rw [← Finset.coe_subset, Disk.coe_boundaryFinset]
  exact Set.inter_subset_left

def triangulation : DelaunayTriangulation S where
  triangles := facetTriangles hspan u
  nonempty := by
    obtain ⟨A, hA⟩ := facetDisks_nonempty hspan
    exact (facetTriangulation hspan u hA).nonempty.mono
      (facetTriangulation_triangles_subset hspan u hA)
  vertices_subset := fun _ hT => vertices_subset_facetTriangles hspan u hT
  uses_sites := by
    intro p hp
    obtain ⟨A, hA, ha⟩ := exists_facetDisk_of_mem_site hspan hp
    rw [← Disk.coe_boundaryFinset] at ha
    obtain ⟨T, hT, ht⟩ := (facetTriangulation hspan u hA).uses_sites p ha
    exact ⟨T, facetTriangulation_triangles_subset hspan u hA hT, ht⟩
  cover := by
    intro p hp
    obtain ⟨A, hA, ha⟩ := face_cover hspan hp
    rw [Disk.face, ← Disk.coe_boundaryFinset] at ha
    obtain ⟨T, hT, ht⟩ := (facetTriangulation hspan u hA).cover p ha
    exact ⟨T, facetTriangulation_triangles_subset hspan u hA hT, ht⟩
  common_face := by
    intro T hT U hU
    obtain ⟨A, hA, ht⟩ := (mem_facetTriangles hspan u).mp hT
    obtain ⟨B, hB, hu⟩ := (mem_facetTriangles hspan u).mp hU
    by_cases he : A = B
    · subst B
      exact (facetTriangulation hspan u hA).common_face T ht U hu
    have hTA := (earFamily_facetTriangulation hspan u hA).circumdisk_eq ht
    have hUB := (earFamily_facetTriangulation hspan u hB).circumdisk_eq hu
    subst A B
    exact region_inter_region_of_ne hA hB he (vertices_subset_facetTriangles hspan u hT)
      (vertices_subset_facetTriangles hspan u hU)
  empty_disk := by
    intro T hT p hp
    obtain ⟨A, hA, ht⟩ := (mem_facetTriangles hspan u).mp hT
    exact fun h => Set.disjoint_left.mp (empty_disk_facetTriangulation hspan u hA ht) h hp

theorem sideGraph_le_triangulation : sideGraph S ≤ (triangulation hspan u).graph := by
  intro a b hab
  obtain ⟨A, hA, he⟩ := sideGraph_adj.mp hab
  obtain ⟨T, hT, ha, hb⟩ := (earFamily_facetTriangulation hspan u hA).side_mem
    (Disk.isFaceEdge_boundaryFinset_iff.mpr he)
  exact ⟨hab.ne, T, facetTriangulation_triangles_subset hspan u hA hT, ha, hb⟩

theorem abs_sideDist_sub_le_of_triangulation_adj {a b : S}
    (hab : (triangulation hspan u).graph.Adj a b) :
    |sideDist u a - sideDist u b| ≤ dist a b := by
  obtain ⟨_, T, hT, ha, hb⟩ := hab
  obtain ⟨A, hA, ht⟩ := (mem_facetTriangles hspan u).mp hT
  exact abs_sideDist_sub_le_of_facetTriangle hspan u hA ht ha hb

theorem d_D_triangulation (v : S) : d_D (triangulation hspan u) u v = sideDist u v :=
  d_D_eq_sideDist_of_preserves hspan _ u (sideGraph_le_triangulation hspan u)
    (fun _ _ => abs_sideDist_sub_le_of_triangulation_adj hspan u) v

end DelaunayStretch.ParabolicLift

namespace DelaunayStretch.LowerBound.TwoWingChain
open ParabolicLift
open scoped Classical

variable {R : ODERootData} (C : LowerNumericCertificate R) {n m : ℕ}

def hexTriangulation (hn : 0 < n) (hm : 2 ≤ m) : DelaunayTriangulation (hexSites C n m) :=
  triangulation (affineSpan_lift_hexSites C hn hm) (tagSite C n (by omega) .source)

theorem d_D_hexTriangulation (hn : 0 < n) (hm : 2 ≤ m) (v : hexSites C n m) :
    d_D (hexTriangulation C hn hm) (tagSite C n (by omega) .source) v =
      sideLabel C n (by omega) v :=
  d_D_triangulation (affineSpan_lift_hexSites C hn hm) _ v

theorem d_D_eq_d_m (hn : 0 < n) (hm : 2 ≤ m) :
    d_D (hexTriangulation C hn hm) (tagSite C n (by omega) .source)
      (tagSite C n (by omega) .sink) = d_m C n m :=
  (d_D_hexTriangulation C hn hm _).trans (sideLabel_sink C n _)

end DelaunayStretch.LowerBound.TwoWingChain
