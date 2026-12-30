module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonNestedCuts
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonRealization

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {f g a b u v : P.faces}
  {x : P.vertices → ℝ} {w : P.vertices} {p : P.dual.Walk u v} {d : P.dual.Dart}

def cutRegion (f g : P.faces) : Set (P.vertices → ℝ) :=
  ⋃ u ∈ cutFaces f g, P.simplex u.val

theorem mem_cutRegion : x ∈ cutRegion f g ↔ ∃ u ∈ cutFaces f g, x ∈ P.simplex u.val := by
  simp only [cutRegion, Set.mem_iUnion₂, exists_prop]

theorem face_subset_cutRegion_of_mem (hu : u ∈ cutFaces f g) :
    P.simplex u.val ⊆ cutRegion f g :=
  fun _ hx => mem_cutRegion.mpr ⟨u, hu, hx⟩

theorem face_subset_cutRegion (f g : P.faces) : P.simplex f.val ⊆ cutRegion f g :=
  face_subset_cutRegion_of_mem (self_mem_cutFaces f g)

theorem isCompact_cutRegion (f g : P.faces) : IsCompact (cutRegion f g) :=
  (cutFaces f g).isCompact_biUnion fun u _ => P.isCompact_simplex u.val

theorem isClosed_cutRegion (f g : P.faces) : IsClosed (cutRegion f g) :=
  (isCompact_cutRegion f g).isClosed

theorem cutRegion_subset_simplex (f g : P.faces) :
    cutRegion f g ⊆ P.simplex (cutVertices f g) :=
  Set.iUnion₂_subset fun _ hu => P.simplex_mono (subset_cutVertices_of_mem_cutFaces hu)

theorem mem_cutRegion_or (h : P.dual.Adj f g) (hx : x ∈ P.realization) :
    x ∈ cutRegion f g ∨ x ∈ cutRegion g f := by
  obtain ⟨u, hu⟩ := mem_realization.mp hx
  exact (mem_cutFaces_or h u).imp (fun hf => face_subset_cutRegion_of_mem hf hu)
    (fun hg => face_subset_cutRegion_of_mem hg hu)

theorem cutRegion_inter (h : P.dual.Adj f g) :
    cutRegion f g ∩ cutRegion g f =
      P.simplex (P.dualEdgeEquiv ⟨s(f, g), h⟩).val.toFinset := by
  apply Set.Subset.antisymm
  · rw [← cutVertices_inter h, ← simplex_inter]
    exact Set.inter_subset_inter (cutRegion_subset_simplex f g) (cutRegion_subset_simplex g f)
  · rw [← simplex_inter_of_dual_adj h]
    exact Set.inter_subset_inter (face_subset_cutRegion f g) (face_subset_cutRegion g f)

theorem mem_cutFaces_iff_face_subset_cutRegion (h : P.dual.Adj f g) :
    u ∈ cutFaces f g ↔ P.simplex u.val ⊆ cutRegion f g := by
  refine ⟨face_subset_cutRegion_of_mem, fun hs => (mem_cutFaces_iff_subset_cutVertices h).mpr ?_⟩
  have hu : u.val ⊆ P.vertices := fun _ hw => mem_vertices.mpr ⟨_, u.property, hw⟩
  exact (simplex_subset_iff hu).mp (hs.trans (cutRegion_subset_simplex f g))

theorem cutRegion_subset_iff_cutFaces_subset (h : P.dual.Adj f g) :
    cutRegion a b ⊆ cutRegion f g ↔ cutFaces a b ⊆ cutFaces f g := by
  refine ⟨fun hs _ hu => (mem_cutFaces_iff_face_subset_cutRegion h).mpr
    ((face_subset_cutRegion_of_mem hu).trans hs), fun hs => ?_⟩
  exact Set.iUnion₂_subset fun _ hu => face_subset_cutRegion_of_mem (hs hu)

theorem cutRegion_ssubset_iff_cutFaces_ssubset (h : P.dual.Adj f g) (h' : P.dual.Adj a b) :
    cutRegion a b ⊂ cutRegion f g ↔ cutFaces a b ⊂ cutFaces f g := by
  rw [Set.ssubset_def, Finset.ssubset_def, cutRegion_subset_iff_cutFaces_subset h,
    cutRegion_subset_iff_cutFaces_subset h']

def closedHinge (d : P.dual.Dart) : Set (P.vertices → ℝ) :=
  P.simplex (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val.toFinset

theorem closedHinge_eq_inter (d : P.dual.Dart) :
    closedHinge d = P.simplex d.fst.val ∩ P.simplex d.snd.val :=
  (simplex_inter_of_dual_adj d.adj).symm

theorem closedHinge_eq_cutRegion_inter (d : P.dual.Dart) :
    closedHinge d = cutRegion d.fst d.snd ∩ cutRegion d.snd d.fst :=
  (cutRegion_inter d.adj).symm

@[simp] theorem closedHinge_symm (d : P.dual.Dart) : closedHinge d.symm = closedHinge d := by
  rw [closedHinge_eq_inter, closedHinge_eq_inter, Set.inter_comm]
  rfl

theorem closedHinge_nonempty (d : P.dual.Dart) : (closedHinge d).Nonempty :=
  hinge_nonempty (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩)

theorem isCompact_closedHinge (d : P.dual.Dart) : IsCompact (closedHinge d) :=
  P.isCompact_simplex _

theorem endpoints_subset_cutRegion (hp : p.IsPath) (hd : d ∈ p.darts) :
    P.simplex u.val ⊆ cutRegion d.fst d.snd ∧ P.simplex v.val ⊆ cutRegion d.snd d.fst := by
  obtain ⟨hu, hv⟩ := endpoints_mem_cutFaces hp hd
  exact ⟨face_subset_cutRegion_of_mem hu, face_subset_cutRegion_of_mem hv⟩

theorem pairwise_cutRegion_ssubset (hp : p.IsPath) :
    p.darts.Pairwise fun d e => cutRegion e.snd e.fst ⊂ cutRegion d.snd d.fst :=
  (pairwise_cutFaces_ssubset hp).imp fun {d e} h =>
    (cutRegion_ssubset_iff_cutFaces_ssubset d.adj.symm e.adj.symm).mpr h

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
