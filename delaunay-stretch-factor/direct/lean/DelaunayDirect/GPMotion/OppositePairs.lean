module

public import DelaunayDirect.GPMotion.SourceDistances
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Geometry.Euclidean.Triangle

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

variable {S : Finset Pt} {a b c d : S}

theorem d_D_lt_forcedDist_of_optionalGraph_adj (D : DelaunayTriangulation S)
    (h : (optionalGraph D).Adj a c) : d_D D a c < forcedDist Subtype.val a c := by
  obtain ⟨hac, hn⟩ := optionalGraph_adj_iff.mp h
  obtain ⟨p, hp⟩ := exists_shortest_forced_path Subtype.val_injective a c
  obtain ⟨i, hai, q, he⟩ := p.val.exists_eq_cons_of_ne hac.ne
  have hci : c ≠ i := fun e => hn (e.symm ▸ hai)
  have hlt : dist a.val c.val < dist a.val i.val + dist i.val c.val := by
    apply dist_lt_dist_add_dist_iff.mpr
    intro hb
    exact site_notMem_openSegment_of_adj D hac i.property
      (mem_openSegment_of_ne_left_right (Subtype.val_injective.ne hai.ne)
        (Subtype.val_injective.ne hci) hb.mem_segment)
  rw [d_D_of_adj D a c hac, ← hp, he, walkCost_cons]
  exact hlt.trans_le (add_le_add le_rfl
    ((dist_le_forcedDist Subtype.val_injective i c).trans (forcedDist_le_walkCost q)))

theorem not_forced_of_equal_diagonals (hd : Disjoint ({a, c} : Set S) {b, d})
    (hm : midpoint ℝ a.val c.val = midpoint ℝ b.val d.val)
    (hl : dist a.val c.val = dist b.val d.val) :
    ¬(forcedGraph (Subtype.val : S → Pt)).Adj a c := by
  intro hac
  obtain ⟨z, hz⟩ := exactTie_of_adj Subtype.val_injective hac
  have gap (i : S) (hi : i ∈ ({b, d} : Set S)) : dist a.val z ^ 2 < dist i.val z ^ 2 := by
    have hn := hd.notMem_of_mem_right hi
    exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr
      (hz.gap i (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e)))
  have he : dist z a.val ^ 2 + dist z c.val ^ 2 = dist z b.val ^ 2 + dist z d.val ^ 2 := by
    rw [EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq,
      EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq, hm, hl]
  rw [dist_comm z a.val, dist_comm z c.val, dist_comm z b.val, dist_comm z d.val, ← hz.eq] at he
  exact (add_lt_add (gap b (Or.inl rfl)) (gap d (Or.inr rfl))).ne he

theorem adj_or_adj_of_four_sites (D : DelaunayTriangulation S)
    (hS : (S : Set Pt) ⊆ {a.val, c.val, b.val, d.val}) (hac : a ≠ c) (hbd : b ≠ d) :
    D.graph.Adj a c ∨ D.graph.Adj b d := by
  classical
  obtain ⟨T, hT, ha⟩ := D.uses_sites a a.property
  by_cases hc : c.val ∈ T.vertices
  · exact Or.inl ⟨hac, T, hT, ha, hc⟩
  have hsub : T.vertices ⊆ {a.val, b.val, d.val} := by
    intro z hz
    have hn : z ≠ c.val := fun e => hc (e ▸ hz)
    have h := hS (D.vertices_subset T hT hz)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h.imp_right fun h' => h'.resolve_left hn
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [T.card_vertices]; exact Finset.card_le_three)
  exact Or.inr ⟨hbd, T, hT, by simp [he], by simp [he]⟩

theorem one_opposite_distance_lt (D : DelaunayTriangulation S)
    (hS : (S : Set Pt) ⊆ {a.val, c.val, b.val, d.val}) (hac : a ≠ c) (hbd : b ≠ d)
    (hd : Disjoint ({a, c} : Set S) {b, d})
    (hm : midpoint ℝ a.val c.val = midpoint ℝ b.val d.val)
    (hl : dist a.val c.val = dist b.val d.val) :
    d_D D a c < forcedDist Subtype.val a c ∨ d_D D b d < forcedDist Subtype.val b d := by
  rcases adj_or_adj_of_four_sites D hS hac hbd with h | h
  · exact Or.inl (d_D_lt_forcedDist_of_optionalGraph_adj D
      (optionalGraph_adj_iff.mpr ⟨h, not_forced_of_equal_diagonals hd hm hl⟩))
  · exact Or.inr (d_D_lt_forcedDist_of_optionalGraph_adj D
      (optionalGraph_adj_iff.mpr ⟨h, not_forced_of_equal_diagonals hd.symm hm.symm hl.symm⟩))

end DelaunayDirect.GPMotion
