import DelaunayChains.IntegerCoordinates.VertexCycles
import DelaunayChains.IntegerCoordinates.EdgePermutations

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Equiv

variable {A V W : Type*}

theorem reachable_of_adj_reachable {G : SimpleGraph V} {H : SimpleGraph W} (q : V → W)
    (step : ∀ u v, G.Adj u v → H.Reachable (q u) (q v)) {u v : V} (h : G.Reachable u v) :
    H.Reachable (q u) (q v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons ha _ ih => exact (step _ _ ha).trans ih

theorem connected_map_of_surjective {G : SimpleGraph V} (hc : G.Connected)
    {q : V → W} (hq : Function.Surjective q) : (G.map q).Connected := by
  have := hc.nonempty.map q
  refine ⟨hq.forall₂.mpr fun u v => reachable_of_adj_reachable q ?_ (hc u v)⟩
  intro x y hxy
  by_cases he : q x = q y
  · rw [he]
  exact (SimpleGraph.map_adj_apply' hxy he).reachable

theorem connected_induce_map_of_surjective {G : SimpleGraph V} {q : V → W}
    (hq : Function.Surjective q) {s : Set W} (hc : (G.induce (q ⁻¹' s)).Connected) :
    ((G.map q).induce s).Connected := by
  let f : (q ⁻¹' s) → s := fun x => ⟨q x, x.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨⟨x, hy⟩, rfl⟩
  refine (connected_map_of_surjective hc hf).mono ?_
  rintro _ _ ⟨hne, x, y, hxy, rfl, rfl⟩
  exact SimpleGraph.induce_adj.mpr (SimpleGraph.map_adj_apply' (SimpleGraph.induce_adj.mp hxy)
    (fun he => hne (Subtype.ext he)))

structure RotationSystem (A V : Type*) [Finite A] where
  rev : Perm A
  rev_rev : Function.Involutive rev
  rev_ne : ∀ x, rev x ≠ x
  rot : Perm A
  tail : A → V
  onto : Function.Surjective tail
  sameCycle_iff : ∀ x y, rot.SameCycle x y ↔ tail x = tail y

namespace RotationSystem
variable [Finite A] (M : RotationSystem A V)

theorem cycleCount_rot : cycleCount M.rot = Nat.card V :=
  Nat.card_congr (cycleEquivOfSurjective M.rot M.tail M.onto M.sameCycle_iff)

@[simp] theorem tail_rot (x : A) : M.tail (M.rot x) = M.tail x :=
  (M.sameCycle_iff _ _).mp (Perm.SameCycle.refl _ _).apply_left

def Euler : Prop :=
  Nat.card A + 4 ≤ 2 * (cycleCount M.rot + cycleCount (M.rot * M.rev))

def graph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ x, M.tail x = u ∧ M.tail (M.rev x) = v
  symm := ⟨by
    rintro u v ⟨hne, x, rfl, rfl⟩
    exact ⟨hne.symm, M.rev x, rfl, by rw [M.rev_rev]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graph_adj (u v : V) :
    M.graph.Adj u v ↔ u ≠ v ∧ ∃ x, M.tail x = u ∧ M.tail (M.rev x) = v := Iff.rfl

theorem map_graph_adj (q : V → W) (u v : W) :
    (M.graph.map q).Adj u v ↔
      u ≠ v ∧ ∃ x, q (M.tail x) = u ∧ q (M.tail (M.rev x)) = v := by
  rw [SimpleGraph.map_adj']
  constructor
  · rintro ⟨hne, i, j, ⟨_, x, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨hne, x, rfl, rfl⟩
  rintro ⟨hne, x, rfl, rfl⟩
  exact ⟨hne, _, _, ⟨mt (congrArg q) hne, x, rfl, rfl⟩, rfl, rfl⟩

def Redundant (q : V → W) (a : A) : Prop :=
  q (M.tail a) = q (M.tail (M.rev a)) ∨
    ∃ c : RemainingEnds a (M.rev a), q (M.tail c) = q (M.tail a) ∧
      q (M.tail (M.rev c)) = q (M.tail (M.rev a))

abbrev Deletable (a : A) : Prop := M.Redundant id a

variable {M} {a : A} {q : V → W}

theorem Redundant.map_graph_adj (h : M.Redundant q a) (u v : W) :
    (M.graph.map q).Adj u v ↔ u ≠ v ∧ ∃ x : RemainingEnds a (M.rev a),
      q (M.tail x) = u ∧ q (M.tail (M.rev x)) = v := by
  rw [M.map_graph_adj]
  refine ⟨?_, fun ⟨hne, x, hx⟩ => ⟨hne, x, hx⟩⟩
  rintro ⟨hne, x, rfl, rfl⟩
  refine ⟨hne, ?_⟩
  by_cases ha : x = a
  · subst x
    exact h.resolve_left hne
  by_cases hb : x = M.rev a
  · subst x
    rw [M.rev_rev] at hne ⊢
    obtain ⟨c, hc, hc'⟩ := h.resolve_left (Ne.symm hne)
    have hca : M.rev c ≠ a := fun he =>
      c.property.2 (M.rev.injective (he.trans (M.rev_rev a).symm))
    refine ⟨⟨M.rev c, hca, M.rev.injective.ne c.property.1⟩, hc', ?_⟩
    change q (M.tail (M.rev (M.rev c))) = _
    rw [M.rev_rev, hc]
  exact ⟨⟨x, ha, hb⟩, rfl, rfl⟩

theorem Redundant.onto_remaining [Nontrivial W] (h : M.Redundant q a)
    (hc : M.graph.Connected) (hq : Function.Surjective q) :
    Function.Surjective (fun x : RemainingEnds a (M.rev a) => q (M.tail x)) := by
  intro u
  obtain ⟨v, hv⟩ := (connected_map_of_surjective hc hq).preconnected.exists_adj_of_nontrivial u
  obtain ⟨x, hx, _⟩ := ((h.map_graph_adj u v).mp hv).2
  exact ⟨x, hx⟩

end RotationSystem

variable {X : Finset Pt} (DX : DelaunayTriangulation X)

def exteriorSystem : RotationSystem (exteriorGraph DX).Dart (Option X) where
  rev := dartReversal (exteriorGraph DX)
  rev_rev := dartReversal_involutive _
  rev_ne := dartReversal_ne _
  rot := exteriorRotation DX
  tail := fun d => d.fst
  onto := exteriorDart_fst_surjective DX
  sameCycle_iff := sameCycle_rotation_iff DX

@[simp] theorem graph_exteriorSystem : (exteriorSystem DX).graph = exteriorGraph DX := by
  ext u v
  rw [RotationSystem.graph_adj]
  constructor
  · rintro ⟨_, d, rfl, rfl⟩
    exact d.adj
  exact fun h => ⟨h.ne, ⟨(u, v), h⟩, rfl, rfl⟩

theorem connected_exteriorSystem : (exteriorSystem DX).graph.Connected := by
  rw [graph_exteriorSystem]
  exact exteriorGraph_connected DX

theorem euler_exteriorSystem : (exteriorSystem DX).Euler :=
  (exterior_euler_perms DX).ge

end DelaunayChains.IntegerCoordinates
