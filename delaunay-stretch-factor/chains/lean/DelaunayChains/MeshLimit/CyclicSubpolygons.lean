module

public import DelaunayChains.MeshLimit.CyclicCut
import Mathlib.Analysis.Convex.Radon

@[expose] public section

namespace DelaunayChains.MeshLimit

open Set

variable {O : Disk} {V X Y : Set Pt} {a b p u v : Pt}

namespace CyclicChord

variable (h : CyclicChord O V a b)

include h

theorem same_cut_of_disjoint (hu : u ∈ V) (hv : v ∈ V)
    (hd : Disjoint (openSegment ℝ a b) (openSegment ℝ u v)) :
    {u, v} ⊆ cutVertices V a b ∨ {u, v} ⊆ cutVertices V b a := by
  have same {s t : Pt} (hs : s ∈ V) (ht : t ∈ V) (hneg : chordSide a b s < 0)
      (hd' : Disjoint (openSegment ℝ a b) (openSegment ℝ s t)) : t ∈ cutVertices V a b := by
    refine ⟨ht, le_of_not_gt fun hpos => ?_⟩
    obtain ⟨_, hx, hy⟩ := h.crossing hs ht hneg hpos
    exact Set.disjoint_left.mp hd' hx hy
  rcases lt_or_ge (chordSide a b u) 0 with hu' | hu'
  · exact .inl (pair_subset ⟨hu, hu'.le⟩ (same hu hv hu' hd))
  rcases lt_or_ge (chordSide a b v) 0 with hv' | hv'
  · exact .inl (pair_subset (same hv hu hv' (by rwa [openSegment_symm ℝ v u])) ⟨hv, hv'.le⟩)
  exact .inr (pair_subset (mem_cutVertices_swap.mpr ⟨hu, hu'⟩)
    (mem_cutVertices_swap.mpr ⟨hv, hv'⟩))

theorem endpoints_of_exposed (hf : V.Finite)
    (he : IsExposed ℝ (convexHull ℝ V) (segment ℝ a b)) (hX : X ⊆ V)
    (hp : p ∈ convexHull ℝ X) (hz : p ∈ openSegment ℝ a b) : a ∈ X ∧ b ∈ X := by
  have hb : O.boundarySites hf.toFinset = V := by
    rw [Disk.boundarySites, hf.coe_toFinset, inter_eq_self_of_subset_left h.on_circle]
  have hedge : O.IsFaceEdge hf.toFinset a b := ⟨h.ne, by rwa [Disk.face, hb]⟩
  exact hedge.endpoints_mem_of_mem_openSegment (by rwa [hb]) hp hz

theorem hull_inter_hull_of_cut (hf : V.Finite)
    (hX : X ⊆ cutVertices V a b) (hY : Y ⊆ cutVertices V b a) :
    convexHull ℝ X ∩ convexHull ℝ Y = convexHull ℝ (X ∩ Y) := by
  refine Set.Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro p ⟨hx, hy⟩
  by_cases hc : p ∈ O.circle
  · exact subset_convexHull ℝ _ ⟨mem_of_mem_circle_hull (hX.trans h.cut.on_circle) hc hx,
      mem_of_mem_circle_hull (hY.trans h.symm.cut.on_circle) hc hy⟩
  have hz := h.hull_inter.subset ⟨convexHull_mono hX hx, convexHull_mono hY hy⟩
  have ho := mem_openSegment_of_ne_left_right (ne_of_mem_of_not_mem (h.on_circle h.left) hc)
    (ne_of_mem_of_not_mem (h.on_circle h.right) hc) hz
  obtain ⟨ha, hb⟩ := h.cut.endpoints_of_exposed (hf.subset (cutVertices_subset ..))
    h.exposed_cut hX hx ho
  obtain ⟨hb', ha'⟩ := h.symm.cut.endpoints_of_exposed (hf.subset (cutVertices_subset ..))
    h.symm.exposed_cut hY hy (by rwa [openSegment_symm])
  exact segment_subset_convexHull (s := X ∩ Y) ⟨ha, ha'⟩ ⟨hb, hb'⟩ hz

end CyclicChord

theorem exists_cyclicDiagonal (hV : V ⊆ O.circle) (hf : V.Finite) (hn : 3 < V.ncard) :
    ∃ a b, CyclicDiagonal O V a b := by
  obtain ⟨U, hu, hfin, hcard⟩ := exists_subset_ncard_eq (show 4 ≤ V.ncard from hn)
  let _ := hfin.fintype
  have hdep : ¬AffineIndependent ℝ ((↑) : U → Pt) := by
    intro hind
    have hle := hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    rw [fintypeCard_eq_ncard, hcard, finrank_euclideanSpace_fin] at hle
    exact (by decide : ¬4 ≤ 2 + 1) hle
  obtain ⟨I, p, hx, hy⟩ := Convex.radon_partition hdep
  let X := ((↑) : U → Pt) '' I
  let Y := ((↑) : U → Pt) '' Iᶜ
  have hX : X ⊆ U := by
    rintro _ ⟨q, _, rfl⟩
    exact q.property
  have hY : Y ⊆ U := by
    rintro _ ⟨q, _, rfl⟩
    exact q.property
  have hd : Disjoint X Y := disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  have hc : p ∉ O.circle := fun hp => Set.disjoint_left.mp hd
    (mem_of_mem_circle_hull (hX.trans (hu.trans hV)) hp hx)
    (mem_of_mem_circle_hull (hY.trans (hu.trans hV)) hp hy)
  have two {Z : Set Pt} (hs : Z ⊆ U) (hz : p ∈ convexHull ℝ Z) : 1 < Z.ncard := by
    refine one_lt_ncard_iff_nontrivial_and_finite.mpr
      ⟨not_subsingleton_iff.mp ?_, hfin.subset hs⟩
    intro ht
    exact hc (hV (hu (hs (convexHull_min (Set.Subset.refl _) ht.convex hz))))
  have hsum := ncard_le_ncard (union_subset hX hY) hfin
  rw [ncard_union_eq hd (hfin.subset hX) (hfin.subset hY), hcard] at hsum
  have hx₂ := two hX hx
  have hy₂ := two hY hy
  obtain ⟨a, b, hab, hpair⟩ := ncard_eq_two.mp (show X.ncard = 2 by omega)
  have ha : a ∈ X := hpair.symm ▸ mem_insert a {b}
  have hb : b ∈ X := hpair.symm ▸ mem_insert_of_mem a (mem_singleton b)
  have h : CyclicChord O V a b := ⟨hV, hu (hX ha), hu (hX hb), hab⟩
  refine ⟨a, b, h.exposed_or_diagonal.resolve_left fun he => ?_⟩
  change p ∈ convexHull ℝ X at hx
  rw [hpair, convexHull_pair] at hx
  have hz := mem_openSegment_of_ne_left_right (ne_of_mem_of_not_mem (hV h.left) hc)
    (ne_of_mem_of_not_mem (hV h.right) hc) hx
  exact Set.disjoint_left.mp hd ha (h.endpoints_of_exposed hf he (hY.trans hu) hy hz).1

end DelaunayChains.MeshLimit
