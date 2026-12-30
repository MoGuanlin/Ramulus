module

public import DelaunayDirect.GPMotion.FlipTriangulation
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open scoped Classical

variable {S : Finset Pt} {D : DelaunayTriangulation S}

namespace FlipQuadrilateral

variable {a b c d : S} {T U : Triangle} (q : FlipQuadrilateral D a b c d T U)
include q

theorem flipped_triangleA : q.flipped.triangleA = T :=
  triangle_eq_of_vertices_eq (Finset.coe_injective
    (q.flipped.vertices_triangleA.trans q.first.vertices.symm))

theorem flipped_triangleC : q.flipped.triangleC = U :=
  triangle_eq_of_vertices_eq (Finset.coe_injective
    (q.flipped.vertices_triangleC.trans q.second.vertices.symm))

theorem flip_flip : q.flipped.flip = D := by
  apply triangulation_eq_of_triangles_eq
  ext W
  rw [q.flipped.mem_flip_iff, q.flipped_triangleA, q.flipped_triangleC]
  constructor
  · rintro (⟨hw, ha, hc⟩ | rfl | rfl)
    · exact ((q.mem_flip_iff.mp hw).resolve_right (not_or.mpr ⟨ha, hc⟩)).1
    · exact q.first.mem
    · exact q.second.mem
  · intro hw
    by_cases he : W = T ∨ W = U
    · exact Or.inr he
    have hn : W ∉ q.replacement.triangles :=
      fun h => Finset.disjoint_left.mp q.replacement_disjoint h hw
    exact Or.inl ⟨(q.mem_flip_of_mem hw).mpr (not_or.mp he),
      not_or.mp (mt q.mem_replacement.mpr hn)⟩

theorem edges_retained : D.graph.edgeSet \ {s(a, c)} ⊆ q.flip.graph.edgeSet := by
  intro e he
  induction e using Sym2.inductionOn with
  | mk i j =>
    obtain ⟨⟨hne, hw⟩, hne'⟩ := he
    refine ⟨hne, q.exists_flipped_triangle hw fun h => ?_⟩
    have hsub : ({i.val, j.val} : Set Pt) ⊆ {a.val, b.val, c.val, d.val} := by
      rw [← q.old_vertices_union]
      rcases h with ht | hu
      · exact (Set.pair_subset ht.1 ht.2).trans Set.subset_union_left
      · exact (Set.pair_subset hu.1 hu.2).trans Set.subset_union_right
    have mem {p : S} (hp : p.val ∈ ({i.val, j.val} : Set Pt)) : p ∈ s(i, j) :=
      Sym2.mem_iff.mpr (Or.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h) hp)
    obtain ⟨V, hv, hp⟩ := q.exists_replacement_of_subset hsub (fun hac =>
      hne' ((Sym2.mem_and_mem_iff q.first.ne).mp ⟨mem hac.1, mem hac.2⟩))
    exact ⟨V, hv, Set.pair_subset_iff.mp hp⟩

theorem edgeSet_flip :
    q.flip.graph.edgeSet = insert s(b, d) (D.graph.edgeSet \ {s(a, c)}) := by
  have hback := q.flipped.edges_retained
  rw [q.flip_flip] at hback
  refine Set.Subset.antisymm ?_ (Set.insert_subset q.flipped.first.adj q.edges_retained)
  intro e he
  by_cases hb : e = s(b, d)
  · exact Or.inl hb
  refine Or.inr ⟨hback ⟨he, hb⟩, ?_⟩
  rintro (rfl : e = s(a, c))
  exact q.flipped.not_adj he

theorem optional_edgeSet_flip :
    (optionalGraph q.flip).edgeSet = insert s(b, d) ((optionalGraph D).edgeSet \ {s(a, c)}) := by
  rw [optionalGraph, optionalGraph, SimpleGraph.edgeSet_sdiff, SimpleGraph.edgeSet_sdiff,
    q.edgeSet_flip, Set.insert_sdiff_of_notMem _ q.not_forced, sdiff_right_comm]

theorem optional_edgeFinset_flip :
    (optionalGraph q.flip).edgeFinset =
      insert s(b, d) ((optionalGraph D).edgeFinset.erase s(a, c)) := by
  apply Finset.coe_injective
  rw [SimpleGraph.coe_edgeFinset, Finset.coe_insert, Finset.coe_erase,
    SimpleGraph.coe_edgeFinset, q.optional_edgeSet_flip]

theorem notMem_optional_edgeFinset : s(b, d) ∉ (optionalGraph D).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, optionalGraph_adj_iff]
  exact fun h => q.not_adj h.1

theorem card_optional_edgeFinset_flip :
    (optionalGraph q.flip).edgeFinset.card = (optionalGraph D).edgeFinset.card := by
  rw [q.optional_edgeFinset_flip, Finset.card_insert_of_notMem]
  · exact Finset.card_erase_add_one (SimpleGraph.mem_edgeFinset.mpr q.optional)
  · exact fun h => q.notMem_optional_edgeFinset (Finset.mem_of_mem_erase h)

end FlipQuadrilateral

def RatingExchange (f : S → ℝ) (D E : DelaunayTriangulation S) : Prop :=
    ∃ e e' : Sym2 S,
      e ∈ (optionalGraph D).edgeFinset ∧ e' ∉ (optionalGraph D).edgeFinset ∧
      (optionalGraph E).edgeFinset = insert e' ((optionalGraph D).edgeFinset.erase e) ∧
      1 ≤ edgeRating f e ∧
      (∀ i ∈ (optionalGraph D).edgeFinset, edgeRating f i ≤ edgeRating f e) ∧
      edgeRating f e' < edgeRating f e

theorem FlipQuadrilateral.ratingExchange {f : S → ℝ} {a b c d : S} {T U : Triangle}
    (q : FlipQuadrilateral D a b c d T U) (hm : MaxRatedDiagonal D f a c)
    (hlt : pairRating f b d < pairRating f a c) : RatingExchange f D q.flip := by
  refine ⟨s(a, c), s(b, d), SimpleGraph.mem_edgeFinset.mpr hm.adj,
    q.notMem_optional_edgeFinset, q.optional_edgeFinset_flip, hm.one_le, ?_, hlt⟩
  intro i hi
  induction i using Sym2.inductionOn with
  | mk u v => exact hm.maximal u v (SimpleGraph.mem_edgeFinset.mp hi)

theorem exists_lower_rated_flip {f : S → ℝ} (hf : ForcedFeasible Subtype.val f)
    (h : ¬StrictOptional D f) :
    ∃ E, RatingExchange f D E := by
  obtain ⟨a, b, c, d, T, U, hm, q, hlt⟩ := exists_lower_rated_flipQuadrilateral hf h
  exact ⟨q.flip, q.ratingExchange hm hlt⟩

end DelaunayDirect.GPMotion
