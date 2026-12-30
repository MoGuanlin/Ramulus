import DelaunayChains.IntegerCoordinates.FiberContraction

noncomputable section
namespace DelaunayChains.IntegerCoordinates.RotationSystem
open scoped Classical

universe u v w
variable {A : Type u} {V : Type v} {P : Type w} [Finite A] (M : RotationSystem A V)

def IsSimple : Prop := ∀ a, ¬ M.Deletable a

namespace IsSimple
variable {M} (hs : M.IsSimple)
include hs

theorem tail_ne (a : A) : M.tail a ≠ M.tail (M.rev a) :=
  fun h => hs a (.inl h)

theorem eq_of_endpoints {a b : A} (h : M.tail a = M.tail b)
    (h' : M.tail (M.rev a) = M.tail (M.rev b)) : a = b := by
  by_contra hn
  have hrev : a ≠ M.rev b := fun e => hs.tail_ne b (h.symm.trans (congrArg M.tail e))
  exact hs b (.inr ⟨⟨a, hn, hrev⟩, h, h'⟩)

def dart (a : A) : M.graph.Dart :=
  ⟨(M.tail a, M.tail (M.rev a)), hs.tail_ne a, a, rfl, rfl⟩

theorem dart_bijective : Function.Bijective hs.dart := by
  constructor
  · intro a b he
    exact hs.eq_of_endpoints (congrArg (fun d => d.fst) he) (congrArg (fun d => d.snd) he)
  rintro ⟨⟨x, y⟩, h⟩
  obtain ⟨_, a, rfl, rfl⟩ := (M.graph_adj x y).mp h
  exact ⟨a, rfl⟩

theorem card_ends [Fintype V] : Nat.card A = 2 * M.graph.edgeFinset.card := by
  rw [Nat.card_eq_of_bijective hs.dart hs.dart_bijective, Nat.card_eq_fintype_card,
    SimpleGraph.dart_card_eq_twice_card_edges]

end IsSimple

theorem deleteRedundant (hc : M.graph.Connected) (he : M.Euler) (hv : 3 ≤ Nat.card V) :
    ∃ (B : Type u) (_ : Finite B) (N : RotationSystem B V),
      N.graph = M.graph ∧ N.graph.Connected ∧ N.Euler ∧ N.IsSimple ∧
      ∃ k : ℕ, Nat.card B + 2 * k = Nat.card A ∧
        cycleCount (M.rot * M.rev) ≤ cycleCount (N.rot * N.rev) + k := by
  induction hn : Nat.card A using Nat.strongRecOn generalizing A with | ind n ih =>
  by_cases hs : M.IsSimple
  · exact ⟨A, inferInstance, M, rfl, hc, he, hs, 0, hn, le_rfl⟩
  obtain ⟨a, hd⟩ := not_forall_not.mp hs
  let d := M.deletion a hd hv
  have hA := card_remainingEnds_add (M.rev_ne a).symm
  have hlt : Nat.card (RemainingEnds a (M.rev a)) < n := by omega
  obtain ⟨B, hB, N, hG, hC, hE, hS, k, hEnds, hFaces⟩ :=
    ih _ hlt (d.result hc) (d.connected_result hc) (M.euler_deletion a hd hv hc he) rfl
  refine ⟨B, hB, N, hG.trans (M.graph_deletion a hd hv hc), hC, hE, hS, k + 1, by omega, ?_⟩
  rw [← add_assoc]
  exact (M.deletion_face_bound a hd hv hc).trans (Nat.add_le_add_right hFaces 1)

theorem simpleQuotient {π : V → P} (hπ : Function.Surjective π)
    (hf : ∀ p, (M.graph.induce {x | π x = p}).Connected)
    (hc : M.graph.Connected) (he : M.Euler) (hp : 3 ≤ Nat.card P) :
    ∃ (B : Type u) (_ : Finite B) (N : RotationSystem B P),
      N.graph = M.graph.map π ∧ N.graph.Connected ∧ N.Euler ∧ N.IsSimple := by
  obtain ⟨_, _, T, hT, hC, hE⟩ := M.contractFibers hπ hf hc he hp
  obtain ⟨B, hB, N, hN, hC', hE', hS, _⟩ := T.deleteRedundant hC hE hp
  exact ⟨B, hB, N, hN.trans hT, hC', hE', hS⟩

end DelaunayChains.IntegerCoordinates.RotationSystem
