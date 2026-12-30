module

public import DelaunayStretch.LowerBound.LowerEnvelope
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Topology.GDelta.Basic

@[expose] public noncomputable section

namespace DelaunayStretch
open Set

namespace ParabolicLift

variable {S : Finset Pt} {p : Pt} {f g : Pt →ᵃ[ℝ] ℝ}

theorem IsLowerFacet.affineSpan_contacts (h : IsLowerFacet S f) :
    affineSpan ℝ (contacts S f) = ⊤ := by
  have hs := h.2
  rwa [h.1.project_cut, affineSpan_convexHull] at hs

theorem IsLowerFacet.eq_of_contacts_subset (h : IsLowerFacet S f)
    (hsub : contacts S f ⊆ contacts S g) : f = g :=
  AffineMap.ext_on h.affineSpan_contacts fun _ hp => hp.2.symm.trans (hsub hp).2

theorem finite_lowerFacets (S : Finset Pt) : {f | IsLowerFacet S f}.Finite := by
  refine Set.Finite.of_injOn (f := contacts S) ?_ ?_ S.finite_toSet.powerset
  · exact fun _ _ _ hp => hp.1
  · exact fun _ hf _ _ he => IsLowerFacet.eq_of_contacts_subset hf he.subset

theorem IsBelow.mem_project_cut_iff (h : IsBelow S f) :
    p ∈ Prod.fst '' cut S f ↔ p ∈ convexHull ℝ (S : Set Pt) ∧ minHeight S p = f p := by
  rw [h.project_cut, h.mem_convexHull_contacts_iff]

theorem IsBelow.sites_inter_project_cut (h : IsBelow S f) :
    (S : Set Pt) ∩ Prod.fst '' cut S f = contacts S f := by
  rw [h.project_cut]
  exact Subset.antisymm (fun _ hp => h.mem_contacts_of_mem_site hp.1 hp.2)
    (fun _ hp => ⟨hp.1, subset_convexHull ℝ _ hp⟩)

private theorem dense_spanning_subsets (S : Finset Pt) :
    Dense {p : Pt | ∀ X ⊆ (S : Set Pt), p ∈ convexHull ℝ X → affineSpan ℝ X = ⊤} := by
  let B := {X ∈ 𝒫 (S : Set Pt) | affineSpan ℝ X ≠ ⊤}
  have hB : B.Finite := S.finite_toSet.powerset.sep _
  let _ := hB.to_subtype
  have hn : IsNowhereDense (⋃ X : B, convexHull ℝ X.val) := by
    apply IsNowhereDense.iUnion
    intro X
    have hc := (S.finite_toSet.subset X.property.1).isClosed_convexHull ℝ
    rw [hc.isNowhereDense_iff, ← not_nonempty_iff_eq_empty,
      interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact X.property.2
  refine (interior_eq_empty_iff_dense_compl.mp hn).mono ?_
  intro p hp X hX hmem
  by_contra h
  exact hp (subset_closure (mem_iUnion.mpr ⟨⟨X, hX, h⟩, hmem⟩))

theorem affineSpan_eq_top_of_lift (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤) :
    affineSpan ℝ (S : Set Pt) = ⊤ := by
  have h := (AffineMap.fst : Pt × ℝ →ᵃ[ℝ] Pt).span_eq_top_of_surjective
    Prod.fst_surjective hspan
  rwa [AffineMap.coe_fst, fst_image_lift] at h

theorem iUnion_project_cut (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤) :
    (⋃ f, ⋃ (_ : IsLowerFacet S f), Prod.fst '' cut S f) = convexHull ℝ (S : Set Pt) := by
  refine Subset.antisymm (iUnion₂_subset_iff.mpr fun f hf p hp =>
    (hf.1.mem_project_cut_iff.mp hp).1) ?_
  have hc : IsClosed (⋃ f, ⋃ (_ : IsLowerFacet S f), Prod.fst '' cut S f) := by
    refine (finite_lowerFacets S).isClosed_biUnion ?_
    intro f hf
    rw [hf.1.project_cut]
    exact (contacts_finite S f).isClosed_convexHull ℝ
  have hi := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    (affineSpan_eq_top_of_lift hspan)
  have hcl := ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    hi).trans (S.finite_toSet.isClosed_convexHull ℝ).closure_eq
  refine hcl.symm.subset.trans (closure_minimal ?_ hc)
  refine ((dense_spanning_subsets S).open_subset_closure_inter isOpen_interior).trans
    (closure_minimal ?_ hc)
  rintro p ⟨hp, hfull⟩
  obtain ⟨f, hf, hp'⟩ := exists_isBelow_mem_convexHull_contacts hspan hp
  refine mem_iUnion₂.mpr ⟨f, ⟨hf, ?_⟩, hf.project_cut.symm ▸ hp'⟩
  rw [hf.project_cut, affineSpan_convexHull]
  exact hfull _ (fun _ h => h.1) hp'

theorem exists_isLowerFacet_mem_project_cut (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤)
    (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    ∃ f, IsLowerFacet S f ∧ p ∈ Prod.fst '' cut S f := by
  rw [← iUnion_project_cut hspan] at hp
  simpa only [mem_iUnion, exists_prop] using hp

theorem IsLowerFacet.exists_unique_diskPlane (h : IsLowerFacet S f) :
    ∃! O, f = diskPlane O := by
  obtain ⟨O, hO, hu⟩ := h.exists_unique_disk
  refine ⟨O, hO.1, ?_⟩
  rintro O' rfl
  have hd := isBelow_diskPlane_iff.mp h.1
  exact hu O' ⟨rfl, hd, contacts_diskPlane S O', project_cut_diskPlane hd⟩

theorem finite_facetDisks (S : Finset Pt) :
    {O | IsLowerFacet S (diskPlane O)}.Finite := by
  refine Set.Finite.of_injOn (f := diskPlane) (fun _ h => h) ?_ (finite_lowerFacets S)
  exact fun _ hO _ _ he => (IsLowerFacet.exists_unique_diskPlane hO).unique rfl he

def facetDisks (S : Finset Pt) : Finset Disk := (finite_facetDisks S).toFinset

variable {O : Disk}

theorem mem_facetDisks_iff_isLowerFacet :
    O ∈ facetDisks S ↔ IsLowerFacet S (diskPlane O) :=
  (finite_facetDisks S).mem_toFinset

theorem mem_facetDisks :
    O ∈ facetDisks S ↔ Disjoint O.openDisk (S : Set Pt) ∧ 3 ≤ (O.boundarySites S).ncard :=
  mem_facetDisks_iff_isLowerFacet.trans isLowerFacet_diskPlane_iff

theorem mem_face_iff_minHeight (hO : O ∈ facetDisks S) :
    p ∈ O.face S ↔ p ∈ convexHull ℝ (S : Set Pt) ∧ minHeight S p = diskPlane O p := by
  rw [← project_cut_diskPlane (mem_facetDisks.mp hO).1]
  exact (mem_facetDisks_iff_isLowerFacet.mp hO).1.mem_project_cut_iff

theorem sites_inter_face (hO : O ∈ facetDisks S) :
    (S : Set Pt) ∩ O.face S = O.boundarySites S := by
  rw [← project_cut_diskPlane (mem_facetDisks.mp hO).1,
    (mem_facetDisks_iff_isLowerFacet.mp hO).1.sites_inter_project_cut, contacts_diskPlane]

theorem face_cover (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤)
    (hp : p ∈ convexHull ℝ (S : Set Pt)) : ∃ O ∈ facetDisks S, p ∈ O.face S := by
  obtain ⟨f, hf, hmem⟩ := exists_isLowerFacet_mem_project_cut hspan hp
  obtain ⟨O, ⟨rfl, _, _, hproj⟩, _⟩ := hf.exists_unique_disk
  exact ⟨O, mem_facetDisks_iff_isLowerFacet.mpr hf, hproj ▸ hmem⟩

theorem exists_facetDisk_of_mem_site (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤)
    (hp : p ∈ S) : ∃ O ∈ facetDisks S, p ∈ O.boundarySites S := by
  obtain ⟨O, hO, hmem⟩ := face_cover hspan (subset_convexHull ℝ _ hp)
  refine ⟨O, hO, ?_⟩
  rw [← sites_inter_face hO]
  exact ⟨hp, hmem⟩

theorem facetDisks_nonempty (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤) :
    (facetDisks S).Nonempty := by
  obtain ⟨p, hp⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ Pt Pt
    (affineSpan_eq_top_of_lift hspan)
  obtain ⟨O, hO, _⟩ := exists_facetDisk_of_mem_site hspan hp
  exact ⟨O, hO⟩

end ParabolicLift

namespace LowerBound.TwoWingChain
open ParabolicLift

variable {R : ODERootData} (C : LowerNumericCertificate R) {n m : ℕ}

theorem occurrence_mem_facetDisks (hn : 0 < n) (hm : 2 ≤ m)
    (a : Fin (wingCount R n + wingCount R n + 1)) :
    (twoWingChain C n).disk a ∈ facetDisks (hexSites C n m) :=
  mem_facetDisks_iff_isLowerFacet.mpr (isLowerFacet_occurrence C hn hm a)

end LowerBound.TwoWingChain

end DelaunayStretch
