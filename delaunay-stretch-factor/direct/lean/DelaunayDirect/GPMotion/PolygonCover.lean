module

public import DelaunayDirect.GPMotion.SupportingTriple
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.Lemmas

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

variable {S : Set Pt}

theorem polygonPlanes_finite (hS : S.Finite) : (polygonPlanes S).Finite := by
  refine hS.powerset.of_injOn (f := fun L : LiftPlane => L.contacts S)
    (fun L _ => L.contacts_subset S) ?_
  intro L hL M hM he
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hL.2
  have hsub : L.contacts S ⊆ M.contacts S := he.subset
  exact LiftPlane.eq_of_three_contacts hL.1 hM.1 ⟨ha, hsub ha⟩ ⟨hb, hsub hb⟩
    ⟨hc, hsub hc⟩ hab hac hbc

theorem isClosed_polygon_union (hS : S.Finite) :
    IsClosed (⋃ L ∈ polygonPlanes S, convexHull ℝ (L.contacts S)) :=
  (polygonPlanes_finite hS).isClosed_biUnion fun L _ =>
    (hS.subset (L.contacts_subset S)).isClosed_convexHull ℝ

theorem affineSpan_eq_top_iff_not_collinear :
    affineSpan ℝ S = ⊤ ↔ ¬Collinear ℝ S := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Pt Pt,
    collinear_iff_finrank_le_one]
  constructor
  · intro he
    rw [he, finrank_top, finrank_euclideanSpace_fin]
    decide
  · intro h
    by_contra hn
    have hlt := Submodule.finrank_lt hn
    rw [finrank_euclideanSpace_fin] at hlt
    exact h (Nat.le_of_lt_succ hlt)

theorem dense_compl_affineSpan_of_collinear (hc : Collinear ℝ S) :
    Dense (affineSpan ℝ S : Set Pt)ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
  intro hi
  have htop := isOpen_interior.affineSpan_eq_top hi
  exact affineSpan_eq_top_iff_not_collinear.mp
    (top_unique (htop.ge.trans (affineSpan_le.mpr interior_subset))) hc

theorem dense_off_pair_lines {ι : Type*} [Finite ι] (p : ι → Pt) :
    Dense {x : Pt | ∀ i j, i ≠ j → x ∉ affineSpan ℝ ({p i, p j} : Set Pt)} := by
  let U (ij : ι × ι) := (affineSpan ℝ ({p ij.1, p ij.2} : Set Pt) : Set Pt)ᶜ
  have hd : Dense (⋂₀ Set.range U) := by
    refine (Set.finite_range U).dense_sInter (Set.forall_mem_range.mpr fun ij => ?_)
      (Set.forall_mem_range.mpr fun ij => ?_)
    · exact (AffineSubspace.isClosed_of_finiteDimensional _).isOpen_compl
    · exact dense_compl_affineSpan_of_collinear (collinear_pair ℝ _ _)
  refine Dense.mono ?_ hd
  intro x hx i j _
  exact Set.mem_sInter.mp hx (U (i, j)) (Set.mem_range_self _)

theorem closure_interior_off_pair_lines {ι : Type*} [Finite ι] {p : ι → Pt}
    (hnc : ¬Collinear ℝ (Set.range p)) :
    closure (interior (convexHull ℝ (Set.range p)) ∩
      {x : Pt | ∀ i j, i ≠ j → x ∉ affineSpan ℝ ({p i, p j} : Set Pt)}) =
      convexHull ℝ (Set.range p) := by
  have hi := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    (affineSpan_eq_top_iff_not_collinear.mpr hnc)
  have he := (convex_convexHull ℝ (Set.range p)).closure_interior_eq_closure_of_nonempty_interior hi
  refine Set.Subset.antisymm (closure_minimal (Set.inter_subset_left.trans interior_subset)
    ((Set.finite_range p).isClosed_convexHull ℝ)) (subset_closure.trans ?_)
  rw [← he]
  exact closure_minimal ((dense_off_pair_lines p).open_subset_closure_inter isOpen_interior)
    isClosed_closure

theorem polygon_union_eq_convexHull (hS : S.Finite) (hnc : ¬Collinear ℝ S) :
    (⋃ L ∈ polygonPlanes S, convexHull ℝ (L.contacts S)) = convexHull ℝ S := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun L _ => convexHull_mono
    (L.contacts_subset S)) ?_
  let _ := hS.fintype
  have : Nontrivial S := by
    rw [Set.nontrivial_coe_sort]
    by_contra h
    rcases (Set.not_nontrivial_iff.mp h).eq_empty_or_singleton with he | ⟨a, he⟩
    · exact hnc (he ▸ collinear_empty ℝ Pt)
    · exact hnc (he ▸ collinear_singleton ℝ a)
  let p : S → Pt := Subtype.val
  have hp : Set.range p = S := Subtype.range_val
  have hd := closure_interior_off_pair_lines (p := p) (by rwa [hp])
  rw [hp] at hd
  rw [← hd]
  refine closure_minimal ?_ (isClosed_polygon_union hS)
  rintro x ⟨hi, hoff⟩
  have hx : x ∈ convexHull ℝ (Set.range p) := by rw [hp]; exact interior_subset hi
  have h := exists_polygonPlane_off_pair_lines hx hoff
  simpa only [hp, Set.mem_iUnion, exists_prop] using h

theorem exists_polygonPlane (hS : S.Finite) (hnc : ¬Collinear ℝ S) {x : Pt}
    (hx : x ∈ convexHull ℝ S) :
    ∃ L ∈ polygonPlanes S, x ∈ convexHull ℝ (L.contacts S) := by
  rw [← polygon_union_eq_convexHull hS hnc] at hx
  simpa only [Set.mem_iUnion, exists_prop] using hx

end DelaunayDirect.GPMotion
