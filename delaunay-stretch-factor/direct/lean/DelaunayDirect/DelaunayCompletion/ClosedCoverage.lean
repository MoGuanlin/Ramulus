module

public import DelaunayDirect.DelaunayCompletion.FacePreimage
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.GDelta.Basic

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open Set

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {P : ι → Pt}
  {f : ι × ι × ι}

private theorem closed_segment (A B : Pt) : IsClosed (segment ℝ A B) := by
  rw [← convexHull_pair]
  exact ((finite_singleton B).insert A).isClosed_convexHull ℝ

private theorem nowhereDense_segment (A B : Pt) : IsNowhereDense (segment ℝ A B) := by
  rw [(closed_segment A B).isNowhereDense_iff, ← convexHull_pair,
    ← not_nonempty_iff_eq_empty, interior_convexHull_nonempty_iff_affineSpan_eq_top]
  intro full
  have le := (collinear_pair ℝ A B).finrank_le_one
  rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Pt Pt full, finrank_top,
    finrank_euclideanSpace_fin] at le
  exact Nat.not_succ_le_self 1 le

theorem offEdges_eq_compl (F : Finset (ι × ι × ι)) (P : ι → Pt) :
    {p | OffEdges F P p} = (⋃ e ∈ directedSides F, segment ℝ (P e.1) (P e.2))ᶜ := by
  ext p
  simp only [mem_ofPred_eq, OffEdges, mem_compl_iff, mem_iUnion₂, not_exists]

theorem isOpen_offEdges (F : Finset (ι × ι × ι)) (P : ι → Pt) :
    IsOpen {p | OffEdges F P p} := by
  rw [offEdges_eq_compl, isOpen_compl_iff]
  exact isClosed_biUnion_finset fun _ _ => closed_segment _ _

theorem dense_offEdges (F : Finset (ι × ι × ι)) (P : ι → Pt) :
    Dense {p | OffEdges F P p} := by
  rw [offEdges_eq_compl, ← interior_eq_empty_iff_dense_compl]
  apply (isClosed_biUnion_finset fun _ _ => closed_segment _ _).isNowhereDense_iff.mp
  exact IsNowhereDense.biUnion fun _ _ => nowhereDense_segment _ _

theorem closure_interior_offEdges (F : Finset (ι × ι × ι)) (P : ι → Pt)
    {K : Set Pt} (cv : Convex ℝ K) (cl : IsClosed K) (inside : (interior K).Nonempty) :
    closure (interior K ∩ {p | OffEdges F P p}) = K := by
  refine Subset.antisymm (closure_minimal (inter_subset_left.trans interior_subset) cl) ?_
  have sub := (dense_offEdges F P).open_subset_closure_inter (t := interior K) isOpen_interior
  have incl := closure_minimal sub isClosed_closure
  rwa [cv.closure_interior_eq_closure_of_nonempty_interior inside, cl.closure_eq] at incl

theorem isClosed_positionMap_image (F : Finset (ι × ι × ι)) (P : ι → Pt) :
    IsClosed (positionMap F P '' realization F) := by
  rw [positionMap_image_realization]
  exact isClosed_biUnion_finset fun f _ =>
    (PositiveTriangle.compact (P f.1) (P f.2.1) (P f.2.2)).isClosed

theorem faceRegion_subset_image (P : ι → Pt) (hf : f ∈ F) :
    faceRegion P f ⊆ positionMap F P '' realization F := by
  rw [positionMap_image_realization]
  exact fun _ hp => mem_iUnion₂.mpr ⟨f, hf, hp⟩

theorem FaceSigns.closure_face_offEdges (signs : FaceSigns F P) (hf : f ∈ F) :
    closure (interior (faceRegion P f) ∩ {p | OffEdges F P p}) = faceRegion P f :=
  closure_interior_offEdges F P (convex_convexHull ℝ _) (PositiveTriangle.compact _ _ _).isClosed
    (PositiveTriangle.interior_nonempty (signs.positive f hf))

namespace SortedDisk

variable {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι} {rs : List ℤ} {ws : List ι}
  (disk : SortedDisk F P b M h β s rs ws)
include disk

theorem closure_hull_offEdges :
    let t := s.run M rs ws
    let H := convexHull ℝ (range (t.P ∘ t.V))
    closure (interior H ∩ {p | OffEdges t.faces t.P p}) = H := by
  obtain ⟨compact, inside, _⟩ := disk.boundary_homeomorph
  exact closure_interior_offEdges _ _ (convex_convexHull ℝ _) compact.isClosed inside

theorem hull_subset_image :
    let t := s.run M rs ws
    convexHull ℝ (range (t.P ∘ t.V)) ⊆ positionMap t.faces t.P '' realization t.faces := by
  intro t
  rw [← disk.closure_hull_offEdges]
  exact closure_minimal (fun _ hp => (disk.mem_image_iff hp.2).mpr hp.1)
    (isClosed_positionMap_image _ _)

theorem faceRegion_subset_hull (hf : f ∈ (s.run M rs ws).faces) :
    let t := s.run M rs ws
    faceRegion t.P f ⊆ convexHull ℝ (range (t.P ∘ t.V)) := by
  intro t
  rw [← disk.signs.closure_face_offEdges hf]
  refine closure_minimal ?_ disk.boundary_homeomorph.1.isClosed
  rintro p ⟨hp, off⟩
  exact interior_subset ((disk.mem_image_iff off).mp
    (faceRegion_subset_image t.P hf (interior_subset hp)))

theorem positionMap_image_eq_hull :
    let t := s.run M rs ws
    positionMap t.faces t.P '' realization t.faces = convexHull ℝ (range (t.P ∘ t.V)) := by
  refine Subset.antisymm ?_ disk.hull_subset_image
  rw [positionMap_image_realization]
  exact iUnion₂_subset fun _ hf => disk.faceRegion_subset_hull hf

theorem iUnion_faceRegion_eq_hull :
    let t := s.run M rs ws
    (⋃ f ∈ t.faces, faceRegion t.P f) = convexHull ℝ (range (t.P ∘ t.V)) :=
  (positionMap_image_realization _ _).symm.trans disk.positionMap_image_eq_hull

theorem pairwiseDisjoint_faceInteriors :
    let t := s.run M rs ws
    (t.faces : Set _).PairwiseDisjoint fun f => interior (faceRegion t.P f) := by
  intro t f hf g hg ne
  dsimp only [Function.onFun]
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro hit
  obtain ⟨p, off, hp, hq⟩ := (dense_offEdges t.faces t.P).exists_mem_open
    (isOpen_interior.inter isOpen_interior) hit
  have inside := interior_mono (disk.faceRegion_subset_hull hf) hp
  exact ne (((disk.face_count off).1 inside).unique
    ⟨hf, interior_subset hp⟩ ⟨hg, interior_subset hq⟩)

end SortedDisk
end DelaunayDirect.DelaunayCompletion.IndexedFaces
