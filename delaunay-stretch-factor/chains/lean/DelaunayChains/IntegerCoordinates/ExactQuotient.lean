import DelaunayChains.IntegerCoordinates.RotationBound
import DelaunayChains.IntegerCoordinates.FiberConnectivity

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open scoped Classical

variable {S X : Finset Pt} (DX : DelaunayTriangulation X) {π : X → S}

theorem exterior_fiber_connected (hf : ∀ p, (DX.graph.induce {x | π x = p}).Connected) :
    ∀ p, ((exteriorGraph DX).induce {x | Option.map π x = p}).Connected := by
  rintro (_ | p)
  · refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨none, rfl⟩, ?_⟩
    rintro ⟨_ | x, hx⟩
    · exact .rfl
    cases hx
  let f : DX.graph.induce {x | π x = p} →g
      (exteriorGraph DX).induce {x | Option.map π x = some p} :=
    ⟨fun x => ⟨some x.val, congrArg some x.property⟩, fun {_ _} h => h⟩
  apply (hf p).map f
  rintro ⟨_ | x, hx⟩
  · cases hx
  exact ⟨⟨x, Option.some.inj hx⟩, rfl⟩

theorem card_exterior_map_edges_le (D : DelaunayTriangulation S) (hπ : Function.Surjective π)
    (hf : ∀ p, (DX.graph.induce {x | π x = p}).Connected) :
    ((exteriorGraph DX).map (Option.map π)).edgeFinset.card ≤ 3 * S.card - 3 := by
  have hq : Function.Surjective (Option.map π) := by
    rintro (_ | p)
    · exact ⟨none, rfl⟩
    obtain ⟨x, rfl⟩ := hπ p
    exact ⟨some x, rfl⟩
  have hp : 3 ≤ Nat.card (Option S) := by
    rw [Nat.card_eq_fintype_card, card_exteriorVertices]
    exact (three_le_card_sites D).trans (Nat.le_succ _)
  have hc : ∀ p, ((exteriorSystem DX).graph.induce {x | Option.map π x = p}).Connected := by
    rw [graph_exteriorSystem]
    exact exterior_fiber_connected DX hf
  have hb := (exteriorSystem DX).card_map_edges_add_six_le hq hc
    (connected_exteriorSystem DX) (euler_exteriorSystem DX) hp
  rw [graph_exteriorSystem, Nat.card_eq_fintype_card (α := Option S), card_exteriorVertices] at hb
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  omega

theorem map_exteriorGraph_adj_some_some (π : X → S) (p q : S) :
    ((exteriorGraph DX).map (Option.map π)).Adj (some p) (some q) ↔
      (DX.graph.map π).Adj p q := by
  simp only [SimpleGraph.map_adj', ne_eq, Option.some.injEq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨hne, _, _, h, ⟨x, rfl, hx⟩, ⟨y, rfl, hy⟩⟩
    exact ⟨hne, x, y, h, hx, hy⟩
  rintro ⟨hne, x, y, h, hx, hy⟩
  exact ⟨hne, some x, some y, h, ⟨x, rfl, hx⟩, ⟨y, rfl, hy⟩⟩

namespace ScaleTests
variable {D : DelaunayTriangulation S} {α ρ : ℝ} {k : ℕ} (h : ScaleTests D α ρ k)
include h

theorem exterior_le_map :
    exteriorGraph D ≤ (exteriorGraph (roundedDelaunay D α k)).map
      (Option.map (copyProjection D α k)) := by
  have apex (p : S) (hp : p.val ∈ hullSites S) :
      ((exteriorGraph (roundedDelaunay D α k)).map
        (Option.map (copyProjection D α k))).Adj none (some p) := by
    obtain ⟨x, hx, hb⟩ := h.exposure.boundary_representative p hp
    exact ⟨nofun, none, some x, hb, rfl, congrArg some hx⟩
  rintro (_ | p) (_ | q) ha
  · exact (ha.ne rfl).elim
  · exact apex q ha
  · exact (apex p ha).symm
  rw [map_exteriorGraph_adj_some_some]
  have hpq : D.graph.Adj p q := ha
  obtain ⟨x, y, hx, hy, hxy⟩ := h.faces.representative_edge hpq
  exact ⟨hpq.ne, x, y, hxy, hx, hy⟩

theorem exterior_quotient :
    (exteriorGraph (roundedDelaunay D α k)).map (Option.map (copyProjection D α k)) =
      exteriorGraph D := by
  have hb := card_exterior_map_edges_le (roundedDelaunay D α k) D
    (copyProjection_surjective D α k) h.fiber_connected
  symm
  apply SimpleGraph.edgeFinset_inj.mp
  exact Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono h.exterior_le_map)
    (hb.trans_eq (card_exteriorGraph_edges D).symm)

theorem exact_quotient :
    (roundedDelaunay D α k).graph.map (copyProjection D α k) = D.graph := by
  ext p q
  rw [← map_exteriorGraph_adj_some_some, h.exterior_quotient, exteriorGraph_adj_some_some]

theorem adj_iff_representative_edge {p q : S} (hne : p ≠ q) :
    D.graph.Adj p q ↔ ∃ x y : roundedSites D α k,
      copyProjection D α k x = p ∧ copyProjection D α k y = q ∧
        (roundedDelaunay D α k).graph.Adj x y := by
  refine ⟨h.faces.representative_edge, ?_⟩
  rintro ⟨x, y, hx, hy, hxy⟩
  rw [← h.exact_quotient]
  exact ⟨hne, x, y, hxy, hx, hy⟩

theorem project_adj {x y : roundedSites D α k} (ha : (roundedDelaunay D α k).graph.Adj x y) :
    copyProjection D α k x = copyProjection D α k y ∨
      D.graph.Adj (copyProjection D α k x) (copyProjection D α k y) := by
  by_cases he : copyProjection D α k x = copyProjection D α k y
  · exact .inl he
  right
  rw [← h.exact_quotient]
  exact SimpleGraph.map_adj_apply' ha he

end ScaleTests
end DelaunayChains.IntegerCoordinates
