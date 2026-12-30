import DelaunayChains.IntegerCoordinates.RotationReduction

noncomputable section
namespace DelaunayChains.IntegerCoordinates.RotationSystem
open Function
open scoped Classical

universe u v w
variable {A : Type u} {V : Type v} {P : Type w} [Finite A] (M : RotationSystem A V)
  {π : V → P} {r : P → V}

def relabel (hπ : Bijective π) : RotationSystem A P where
  rev := M.rev
  rev_rev := M.rev_rev
  rev_ne := M.rev_ne
  rot := M.rot
  tail := π ∘ M.tail
  onto := hπ.surjective.comp M.onto
  sameCycle_iff x y := (M.sameCycle_iff x y).trans hπ.injective.eq_iff.symm

theorem graph_relabel (hπ : Bijective π) :
    (M.relabel hπ).graph = M.graph.map π := by
  ext p q
  rw [graph_adj, map_graph_adj]
  rfl

theorem exists_tree_edge (hr : RightInverse r π)
    (hf : ∀ p, (M.graph.induce {x | π x = p}).Connected) (hi : ¬ Injective π) :
    ∃ a, M.tail a = r (π (M.tail (M.rev a))) ∧ M.tail a ≠ M.tail (M.rev a) := by
  have hex : ∃ x, r (π x) ≠ x := by
    by_contra! h
    exact hi (show LeftInverse r π from h).injective
  obtain ⟨x, hx⟩ := hex
  let root : {y : V // π y = π x} := ⟨r (π x), hr _⟩
  have : Nontrivial {y : V // π y = π x} :=
    ⟨⟨root, ⟨x, rfl⟩, mt (congrArg Subtype.val) hx⟩⟩
  obtain ⟨y, hy⟩ := (hf (π x)).preconnected.exists_adj_of_nontrivial root
  obtain ⟨hne, a, ha, hb⟩ := (M.graph_adj _ _).mp (SimpleGraph.induce_adj.mp hy)
  refine ⟨a, ?_, ?_⟩
  · rw [ha, hb, show π y.val = π x from y.property]
  rwa [ha, hb]

theorem contractFibersFrom (hr : RightInverse r π)
    (hf : ∀ p, (M.graph.induce {x | π x = p}).Connected)
    (hc : M.graph.Connected) (he : M.Euler) (hp : 3 ≤ Nat.card P) :
    ∃ (B : Type u) (_ : Finite B) (N : RotationSystem B P),
      N.graph = M.graph.map π ∧ N.graph.Connected ∧ N.Euler ∧
      cycleCount (N.rot * N.rev) = cycleCount (M.rot * M.rev) ∧
      Nat.card B + 2 * Nat.card V = Nat.card A + 2 * Nat.card P := by
  induction hn : Nat.card V using Nat.strongRecOn generalizing A V with | ind n ih =>
  by_cases hi : Injective π
  · have hπ : Bijective π := ⟨hi, hr.surjective⟩
    refine ⟨A, inferInstance, M.relabel hπ, M.graph_relabel hπ, ?_, he, rfl, ?_⟩
    · rw [M.graph_relabel hπ]
      exact connected_map_of_surjective hc hr.surjective
    rw [← hn, Nat.card_eq_of_bijective π hπ]
  have := Finite.of_surjective M.tail M.onto
  have hv := hp.trans (Nat.card_le_card_of_surjective π hr.surjective)
  obtain ⟨a, ha, h⟩ := M.exists_tree_edge hr hf hi
  have hπ : π (M.tail a) = π (M.tail (M.rev a)) := by rw [ha, hr _]
  have hnew (p : P) : r p ≠ M.tail (M.rev a) := by
    intro e
    apply h
    rw [ha, ← e, hr p]
  let r' (p : P) : {z : V // z ≠ M.tail (M.rev a)} := ⟨r p, hnew p⟩
  have hr' : RightInverse r' (π ∘ Subtype.val) := fun p => hr p
  let d := M.contraction a h hv
  have hf' (p : P) := M.connected_fiber_contraction a h hv hc hπ (hf p)
  obtain ⟨hV, hF⟩ := M.contraction_counts a h hv hc
  have hlt : Nat.card {z : V // z ≠ M.tail (M.rev a)} < n := by omega
  obtain ⟨B, hB, N, hG, hC, hE, hFaces, hEnds⟩ :=
    ih _ hlt (d.result hc) hr' hf' (d.connected_result hc) (M.euler_contraction a h hv hc he) rfl
  refine ⟨B, hB, N, hG.trans (M.map_graph_contraction a h hv hc hπ), hC, hE,
    hFaces.trans hF, ?_⟩
  have hA := card_remainingEnds_add (M.rev_ne a).symm
  omega

theorem contractFibers (hπ : Surjective π)
    (hf : ∀ p, (M.graph.induce {x | π x = p}).Connected)
    (hc : M.graph.Connected) (he : M.Euler) (hp : 3 ≤ Nat.card P) :
    ∃ (B : Type u) (_ : Finite B) (N : RotationSystem B P),
      N.graph = M.graph.map π ∧ N.graph.Connected ∧ N.Euler := by
  obtain ⟨B, hB, N, hG, hC, hE, _⟩ :=
    M.contractFibersFrom (rightInverse_surjInv hπ) hf hc he hp
  exact ⟨B, hB, N, hG, hC, hE⟩

end DelaunayChains.IntegerCoordinates.RotationSystem
