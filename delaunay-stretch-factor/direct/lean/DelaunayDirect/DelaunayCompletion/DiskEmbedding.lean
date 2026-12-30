module

public import DelaunayDirect.DelaunayCompletion.VertexNeighborhood

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open Set

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {P : ι → Pt}
  {w : ι → ℝ} {i : ι} {u v : Finset ι} {f g : ι × ι × ι}

theorem corners_mem_simplices (hf : f ∈ F) : corners f ∈ simplices F :=
  mem_simplices.mpr ⟨f, hf, Finset.Subset.refl _⟩

theorem faceRegion_eq_convexHull (P : ι → Pt) (f : ι × ι × ι) :
    faceRegion P f = convexHull ℝ (P '' (corners f : Set ι)) := by
  simp only [faceRegion, corners, Finset.coe_insert, Finset.coe_singleton,
    image_insert_eq, image_singleton]

theorem Retains.positionMap_eqOn {G : Finset (ι × ι × ι)} {R : ι → Pt} (keep : Retains G R F P) :
    EqOn (positionMap G R) (positionMap F P) (realization F) := by
  intro w hw
  rw [positionMap_apply_simplex R keep.vertices_subset (realization_subset_simplex_vertices F hw),
    positionMap_apply]
  exact Finset.sum_congr rfl fun i hi => by rw [keep.positions hi]

namespace SortedDisk

variable {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι} {rs : List ℤ} {ws : List ι}
  (disk : SortedDisk F P b M h β s rs ws)
include disk

local notation "K" => ExchangeState.faces (ExchangeState.run s M rs ws)
local notation "Q" => ExchangeState.P (ExchangeState.run s M rs ws)
local notation "H" => convexHull ℝ (range (Q ∘ ExchangeState.V (ExchangeState.run s M rs ws)))

theorem positionMap_mem_interior_iff (hw : w ∈ realization K) :
    positionMap K Q w ∈ interior H ↔ w ∉ sideRealization (Exposed K) := by
  constructor
  · intro inside hb
    exact (disk.boundary_homeomorph.2.2.1.mapsTo hb).2 inside
  · intro inside
    rw [mem_interior_iff_mem_nhds, ← disk.positionMap_image_eq_hull]
    exact disk.signs.image_mem_nhds_of_interior hw inside self_mem_nhdsWithin

theorem positionMap_mem_frontier_iff (hw : w ∈ realization K) :
    positionMap K Q w ∈ frontier H ↔ w ∈ sideRealization (Exposed K) := by
  refine ⟨fun hp => ?_, fun hb => disk.boundary_homeomorph.2.2.1.mapsTo hb⟩
  exact by_contra fun inside => hp.2 ((disk.positionMap_mem_interior_iff hw).mpr inside)

theorem positionMap_injOn_interior :
    InjOn (positionMap K Q) (realization K \ sideRealization (Exposed K)) := by
  rintro x ⟨hx, ix⟩ y ⟨hy, iy⟩ eq
  by_contra ne
  obtain ⟨U, V, hU, hV, sep⟩ := t2_separation_nhds ne
  have nearX := disk.signs.image_mem_nhds_of_interior hx ix (inter_mem_nhdsWithin _ hU)
  have nearY := disk.signs.image_mem_nhds_of_interior hy iy (inter_mem_nhdsWithin _ hV)
  rw [eq] at nearX
  obtain ⟨p, off, ⟨a, ⟨ha, au⟩, ea⟩, c, ⟨hc, cv⟩, ec⟩ :=
    (dense_offEdges K Q).inter_nhds_nonempty (Filter.inter_mem nearX nearY)
  have inside := (disk.mem_image_iff off).mp ⟨a, ha, ea⟩
  obtain rfl := ((disk.preimage_count off).1 inside).unique ⟨ha, ea⟩ ⟨hc, ec⟩
  exact Set.disjoint_left.mp sep au cv

theorem positionMap_injOn : InjOn (positionMap K Q) (realization K) := by
  intro x hx y hy eq
  have same : x ∈ sideRealization (Exposed K) ↔ y ∈ sideRealization (Exposed K) := by
    rw [← disk.positionMap_mem_frontier_iff hx, eq, disk.positionMap_mem_frontier_iff hy]
  by_cases hb : x ∈ sideRealization (Exposed K)
  · exact disk.boundary_homeomorph.2.2.1.injOn hb (same.mp hb) eq
  · exact disk.positionMap_injOn_interior ⟨hx, hb⟩ ⟨hy, mt same.mpr hb⟩ eq

theorem positionMap_bijOn : BijOn (positionMap K Q) (realization K) H := by
  rw [← disk.positionMap_image_eq_hull]
  exact disk.positionMap_injOn.bijOn_image

def diskHomeomorph : realization K ≃ₜ H := by
  letI := isCompact_iff_compactSpace.mp (isCompact_realization K)
  let e := Equiv.ofBijective _ disk.positionMap_bijOn.bijective
  have cont : Continuous e :=
    ((positionMap K Q).continuous.comp continuous_subtypeVal).subtype_mk _
  exact cont.homeoOfEquivCompactToT2

theorem diskHomeomorph_apply (x : realization K) :
    (disk.diskHomeomorph x).val = positionMap K Q x.val := rfl

theorem positionMap_diskHomeomorph_symm (p : H) :
    positionMap K Q (disk.diskHomeomorph.symm p).val = p.val :=
  congrArg Subtype.val (disk.diskHomeomorph.apply_symm_apply p)

theorem old_positionMap_injOn : InjOn (positionMap F P) (realization F) :=
  (disk.positionMap_injOn.mono (realization_mono disk.retains.subset)).congr
    disk.retains.positionMap_eqOn

theorem vertices_injOn : InjOn Q (vertices K) := by
  intro i hi j hj eq
  apply basisVertex_affineIndependent.injective
  apply disk.positionMap_injOn (basisVertex_mem_realization.mpr hi)
    (basisVertex_mem_realization.mpr hj)
  rwa [positionMap_basisVertex Q hi, positionMap_basisVertex Q hj]

theorem old_vertices_injOn : InjOn P (vertices F) :=
  (disk.vertices_injOn.mono (Finset.coe_subset.mpr disk.retains.vertices_subset)).congr
    disk.retains.positions

theorem site_count :
    (Q '' (vertices K : Set ι)).ncard =
        (vertices F).card + M - b + (Inversion.classes M β).ncard ∧
      (Q '' (vertices K : Set ι)).ncard ≤ (vertices F).card + M + M ^ 2 := by
  rw [disk.vertices_injOn.ncard_image, ncard_coe_finset]
  exact ⟨disk.vertex_count, disk.vertex_bound⟩

theorem diskHomeomorph_symm_mem_face_iff (p : H) (hf : f ∈ K) :
    (disk.diskHomeomorph.symm p).val ∈ simplex (corners f) ↔ p.val ∈ faceRegion Q f := by
  rw [← positionMap_image_face Q hf, ← disk.positionMap_diskHomeomorph_symm p]
  exact (disk.positionMap_injOn.mem_image_iff
    (simplex_subset_realization (corners_mem_simplices hf))
    (disk.diskHomeomorph.symm p).property).symm

theorem site_mem_simplex_iff (hi : i ∈ vertices K) (hu : u ∈ simplices K) :
    Q i ∈ convexHull ℝ (Q '' (u : Set ι)) ↔ i ∈ u := by
  rw [← positionMap_image_simplex Q (subset_vertices_of_mem_simplices hu),
    ← positionMap_basisVertex Q hi, disk.positionMap_injOn.mem_image_iff
      (simplex_subset_realization hu) (basisVertex_mem_realization.mpr hi),
    basisVertex_mem_simplex]

theorem site_mem_face_iff (hi : i ∈ vertices K) (hf : f ∈ K) :
    Q i ∈ faceRegion Q f ↔ i ∈ corners f := by
  rw [faceRegion_eq_convexHull]
  exact disk.site_mem_simplex_iff hi (corners_mem_simplices hf)

theorem site_mem_segment_iff (hi : i ∈ vertices K) {e : ι × ι} (he : e ∈ directedSides K) :
    Q i ∈ segment ℝ (Q e.1) (Q e.2) ↔ i = e.1 ∨ i = e.2 := by
  obtain ⟨f, hf, tr⟩ := mem_directedSides.mp he
  simpa only [Finset.coe_insert, Finset.coe_singleton, image_pair, convexHull_pair,
    Finset.mem_insert, Finset.mem_singleton] using disk.site_mem_simplex_iff hi (tr.pair_mem hf)

theorem common_simplex (hu : u ∈ simplices K) (hv : v ∈ simplices K) :
    convexHull ℝ (Q '' (u : Set ι)) ∩ convexHull ℝ (Q '' (v : Set ι)) =
      convexHull ℝ (Q '' ((u ∩ v : Finset ι) : Set ι)) := by
  have su := subset_vertices_of_mem_simplices hu
  have sv := subset_vertices_of_mem_simplices hv
  rw [← positionMap_image_simplex Q su, ← positionMap_image_simplex Q sv,
    ← disk.positionMap_injOn.image_inter (simplex_subset_realization hu)
      (simplex_subset_realization hv), simplex_inter,
    positionMap_image_simplex Q (Finset.inter_subset_left.trans su)]

theorem common_face (hf : f ∈ K) (hg : g ∈ K) :
    faceRegion Q f ∩ faceRegion Q g =
      convexHull ℝ ((Q '' (corners f : Set ι)) ∩ (Q '' (corners g : Set ι))) := by
  rw [faceRegion_eq_convexHull, faceRegion_eq_convexHull,
    disk.common_simplex (corners_mem_simplices hf) (corners_mem_simplices hg),
    Finset.coe_inter, disk.vertices_injOn.image_inter
      (Finset.coe_subset.mpr (corners_subset_vertices hf))
      (Finset.coe_subset.mpr (corners_subset_vertices hg))]

theorem site_mem_hull (hi : i ∈ vertices K) : Q i ∈ H := by
  rw [← disk.positionMap_image_eq_hull]
  exact ⟨_, basisVertex_mem_realization.mpr hi, positionMap_basisVertex Q hi⟩

theorem hull_eq_convexHull_sites : H = convexHull ℝ (Q '' (vertices K : Set ι)) := by
  refine Subset.antisymm (convexHull_mono ?_) (convexHull_min ?_ (convex_convexHull ℝ _))
  · rintro _ ⟨k, rfl⟩
    exact ⟨_, (disk.lifted.boundary.exposed k).ends.1, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact disk.site_mem_hull hi

theorem iUnion_faceRegion_eq_convexHull_sites :
    (⋃ f ∈ K, faceRegion Q f) = convexHull ℝ (Q '' (vertices K : Set ι)) :=
  disk.iUnion_faceRegion_eq_hull.trans disk.hull_eq_convexHull_sites

end SortedDisk
end DelaunayDirect.DelaunayCompletion.IndexedFaces
