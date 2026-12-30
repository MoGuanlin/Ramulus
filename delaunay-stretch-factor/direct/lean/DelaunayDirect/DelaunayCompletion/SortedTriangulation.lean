module

public import DelaunayDirect.DelaunayCompletion.EmptyCircumdisk

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open Set
open scoped Classical

variable {ι : Type*} [DecidableEq ι] {F G : Finset (ι × ι × ι)} {P R : ι → Pt}

def faceGraph (F : Finset (ι × ι × ι)) : SimpleGraph (vertices F) where
  Adj i j := i ≠ j ∧ ∃ f ∈ F, i.val ∈ corners f ∧ j.val ∈ corners f
  symm := ⟨by
    rintro i j ⟨ne, f, hf, hi, hj⟩
    exact ⟨ne.symm, f, hf, hj, hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem faceGraph_adj_iff_pair (i j : vertices F) :
    (faceGraph F).Adj i j ↔ i.val ≠ j.val ∧ {i.val, j.val} ∈ simplices F := by
  simp only [faceGraph, ne_eq, Subtype.ext_iff, mem_simplices, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]

def Retains.graphEmbedding (keep : Retains G R F P) : faceGraph F ↪g faceGraph G where
  toEmbedding := Set.embeddingOfSubset _ _ (Finset.coe_subset.mpr keep.vertices_subset)
  map_rel_iff' := by
    intro i j
    rw [faceGraph_adj_iff_pair, faceGraph_adj_iff_pair]
    exact and_congr_right' (keep.old_simplex_iff {i.val, j.val}
      (Finset.insert_subset i.property (Finset.singleton_subset_iff.mpr j.property)))

namespace SortedDisk

variable {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι} {rs : List ℤ} {ws : List ι}
  (disk : SortedDisk F P b M h β s rs ws)
include disk

local notation "K" => ExchangeState.faces (ExchangeState.run s M rs ws)
local notation "Q" => ExchangeState.P (ExchangeState.run s M rs ws)
local notation "S" => Finset.image Q (vertices K)

def triangulation : DelaunayTriangulation S where
  triangles := (K).attach.image disk.signs.faceTriangle
  nonempty := by
    obtain ⟨f, hf, _⟩ := (disk.lifted.boundary.exposed 0).unique.exists
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach K ⟨f, hf⟩)⟩
  vertices_subset := by
    intro T hT
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.image_subset_image (corners_subset_vertices f.property)
  uses_sites := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨f, hf, hif⟩ := Finset.mem_biUnion.mp hi
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach K ⟨f, hf⟩),
      Finset.mem_image_of_mem Q hif⟩
  cover := by
    intro p hp
    rw [Finset.coe_image, ← disk.iUnion_faceRegion_eq_convexHull_sites] at hp
    obtain ⟨f, hf, hpf⟩ := mem_iUnion₂.mp hp
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach K ⟨f, hf⟩), ?_⟩
    rw [disk.signs.faceTriangle_region]
    exact hpf
  common_face := by
    intro T hT U hU
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hU
    rw [disk.signs.faceTriangle_region, disk.signs.faceTriangle_region,
      disk.signs.faceTriangle_vertices, disk.signs.faceTriangle_vertices]
    exact disk.common_face f.property g.property
  empty_disk := by
    intro T hT p hp
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hT
    apply disk.faceTriangle_empty_disk f
    rwa [← Finset.coe_image]

theorem mem_triangles_iff {T : Triangle} :
    T ∈ disk.triangulation.triangles ↔ ∃ f : K, disk.signs.faceTriangle f = T := by
  change T ∈ (K).attach.image disk.signs.faceTriangle ↔ _
  simp only [Finset.mem_image, Finset.mem_attach, true_and]

theorem faceTriangle_mem (f : K) : disk.signs.faceTriangle f ∈ disk.triangulation.triangles :=
  disk.mem_triangles_iff.mpr ⟨f, rfl⟩

theorem faceRegion_injective : Function.Injective (fun f : K => faceRegion Q f.val) := by
  intro f g eq
  apply Subtype.ext
  by_contra ne
  have sep := disk.pairwiseDisjoint_faceInteriors f.property g.property ne
  dsimp only [Function.onFun] at sep eq
  rw [← eq, disjoint_self] at sep
  exact (PositiveTriangle.interior_nonempty (disk.signs.positive f.val f.property)).ne_empty sep

theorem faceTriangle_injective : Function.Injective disk.signs.faceTriangle := by
  intro f g eq
  apply disk.faceRegion_injective
  exact (disk.signs.faceTriangle_region f).symm.trans
    ((congrArg Triangle.region eq).trans (disk.signs.faceTriangle_region g))

theorem card_triangles : disk.triangulation.triangles.card = (K).card := by
  change ((K).attach.image disk.signs.faceTriangle).card = _
  rw [Finset.card_image_of_injective _ disk.faceTriangle_injective, Finset.card_attach]

theorem card_sites :
    (S).card = (vertices F).card + M - b + (Inversion.classes M β).ncard ∧
      (S).card ≤ (vertices F).card + M + M ^ 2 := by
  simpa only [← Finset.coe_image, ncard_coe_finset] using disk.site_count

def siteEquiv : vertices K ≃ S :=
  Equiv.ofBijective _ (show BijOn Q (vertices K) S by
    rw [Finset.coe_image]
    exact disk.vertices_injOn.bijOn_image).bijective

@[simp] theorem siteEquiv_apply (i : vertices K) : (disk.siteEquiv i).val = Q i.val := rfl

theorem siteEquiv_dist (i j : vertices K) :
    dist (disk.siteEquiv i) (disk.siteEquiv j) = dist (Q i.val) (Q j.val) := rfl

theorem siteEquiv_mem_vertices_iff (i : vertices K) (f : K) :
    (disk.siteEquiv i).val ∈ (disk.signs.faceTriangle f).vertices ↔ i.val ∈ corners f.val := by
  rw [← Finset.mem_coe, disk.signs.faceTriangle_vertices, disk.siteEquiv_apply]
  exact disk.vertices_injOn.mem_image_iff
    (Finset.coe_subset.mpr (corners_subset_vertices f.property)) i.property

theorem graph_adj_iff (i j : vertices K) :
    disk.triangulation.graph.Adj (disk.siteEquiv i) (disk.siteEquiv j) ↔
      i ≠ j ∧ ∃ f ∈ K, i.val ∈ corners f ∧ j.val ∈ corners f := by
  simp only [DelaunayTriangulation.graph, disk.siteEquiv.injective.ne_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨T, hT, hi, hj⟩
    obtain ⟨f, rfl⟩ := disk.mem_triangles_iff.mp hT
    exact ⟨f.val, f.property, (disk.siteEquiv_mem_vertices_iff i f).mp hi,
      (disk.siteEquiv_mem_vertices_iff j f).mp hj⟩
  · rintro ⟨f, hf, hi, hj⟩
    exact ⟨_, disk.faceTriangle_mem ⟨f, hf⟩, (disk.siteEquiv_mem_vertices_iff i ⟨f, hf⟩).mpr hi,
      (disk.siteEquiv_mem_vertices_iff j ⟨f, hf⟩).mpr hj⟩

def graphIso : faceGraph K ≃g disk.triangulation.graph where
  toEquiv := disk.siteEquiv
  map_rel_iff' := disk.graph_adj_iff _ _

theorem old_face {f : ι × ι × ι} (hf : f ∈ F) :
    ∃! T : Triangle, T ∈ disk.triangulation.triangles ∧
      (T.vertices : Set Pt) = P '' (corners f : Set ι) ∧ T.region = faceRegion P f := by
  let k : K := ⟨f, disk.retains.subset hf⟩
  have same := (disk.retains.positions.mono (Finset.coe_subset.mpr
    (corners_subset_vertices hf))).image_eq
  have verts := (disk.signs.faceTriangle_vertices k).trans same
  have region : (disk.signs.faceTriangle k).region = faceRegion P f := by
    rw [Triangle.region, verts, faceRegion_eq_convexHull]
  refine ⟨_, ⟨disk.faceTriangle_mem k, verts, region⟩, ?_⟩
  rintro T ⟨hT, _, eq⟩
  obtain ⟨g, rfl⟩ := disk.mem_triangles_iff.mp hT
  apply congrArg disk.signs.faceTriangle
  apply disk.faceRegion_injective
  change faceRegion Q g.val = faceRegion Q k.val
  rw [← disk.signs.faceTriangle_region g, ← disk.signs.faceTriangle_region k, eq, region]

def oldEmbedding : faceGraph F ↪g disk.triangulation.graph :=
  SimpleGraph.Embedding.comp (SimpleGraph.Iso.toEmbedding disk.graphIso) disk.retains.graphEmbedding

@[simp] theorem oldEmbedding_apply (i : vertices F) : (disk.oldEmbedding i).val = P i.val :=
  disk.retains.positions i.property

theorem oldEmbedding_dist (i j : vertices F) :
    dist (disk.oldEmbedding i) (disk.oldEmbedding j) = dist (P i.val) (P j.val) := by
  change dist (disk.oldEmbedding i).val (disk.oldEmbedding j).val = _
  rw [disk.oldEmbedding_apply, disk.oldEmbedding_apply]

end SortedDisk
end DelaunayDirect.DelaunayCompletion.IndexedFaces
