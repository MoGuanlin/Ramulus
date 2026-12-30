import DelaunayChains.IntegerCoordinates.RotationGraph

noncomputable section
namespace DelaunayChains.IntegerCoordinates.RotationSystem
open Equiv
open scoped Classical

variable {A V W : Type*} {u v : V}

def mergeVertex (h : u ≠ v) (x : V) : {z : V // z ≠ v} :=
  if hx : x = v then ⟨u, h⟩ else ⟨x, hx⟩

theorem mergeVertex_surjective (h : u ≠ v) : Function.Surjective (mergeVertex h) :=
  fun x => ⟨x.val, by simp only [mergeVertex, dite_eq_right x.property]⟩

theorem mergeVertex_eq_iff (h : u ≠ v) (x y : V) :
    mergeVertex h x = mergeVertex h y ↔
      x = y ∨ (x = u ∨ x = v) ∧ (y = u ∨ y = v) := by
  unfold mergeVertex
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind

theorem comp_mergeVertex (h : u ≠ v) {π : V → W} (he : π u = π v) :
    (π ∘ Subtype.val) ∘ mergeVertex h = π := by
  funext x
  by_cases hx : x = v
  · subst x
    simpa [mergeVertex] using he
  simp [mergeVertex, hx]

private theorem exists_third (hv : 3 ≤ Nat.card V) (u v : V) : ∃ w, w ≠ u ∧ w ≠ v := by
  have h : 3 ≤ ENat.card V :=
    le_trans (show 3 ≤ (Nat.card V : ℕ∞) by exact_mod_cast hv)
      (ENat.natCast_toNat_le_self (ENat.card V))
  exact ENat.exists_ne_ne_of_three_le h u v

variable [Finite A] (M : RotationSystem A V) (a : A)

structure Reduction (W : Type*) where
  q : V → W
  onto : Function.Surjective q
  nontrivial : Nontrivial W
  rot : Perm A
  sameCycle_iff : ∀ x y, rot.SameCycle x y ↔ q (M.tail x) = q (M.tail y)
  redundant : M.Redundant q a

namespace Reduction
variable {M a} (d : M.Reduction a W) (hc : M.graph.Connected)

include hc in
theorem survivors : ∀ x, ∃ y : RemainingEnds a (M.rev a), d.rot.SameCycle x y := by
  have := d.nontrivial
  intro x
  obtain ⟨y, hy⟩ := d.redundant.onto_remaining hc d.onto (d.q (M.tail x))
  exact ⟨y, (d.sameCycle_iff _ _).mpr hy.symm⟩

variable [DecidableEq A]

def result : RotationSystem (RemainingEnds a (M.rev a)) W where
  rev := remainingReversal (ι := M.rev) rfl (M.rev_rev a)
  rev_rev := remainingReversal_involutive _ _ M.rev_rev
  rev_ne := remainingReversal_ne _ _ M.rev_ne
  rot := skipEnds d.rot a (M.rev a)
  tail x := d.q (M.tail x)
  onto := by
    have := d.nontrivial
    exact d.redundant.onto_remaining hc d.onto
  sameCycle_iff x y := (sameCycle_skipEnds_iff _ _ _ x y).trans (d.sameCycle_iff _ _)

theorem graph_result : (d.result hc).graph = M.graph.map d.q := by
  ext u v
  rw [graph_adj, d.redundant.map_graph_adj]
  simp only [result, remainingReversal_apply]

theorem connected_result : (d.result hc).graph.Connected := by
  rw [d.graph_result hc]
  exact connected_map_of_surjective hc d.onto

end Reduction

section Contraction
variable [DecidableEq A] (h : M.tail a ≠ M.tail (M.rev a)) (hv : 3 ≤ Nat.card V)
  (hc : M.graph.Connected)

def contraction : M.Reduction a {z : V // z ≠ M.tail (M.rev a)} where
  q := mergeVertex h
  onto := mergeVertex_surjective h
  nontrivial := by
    obtain ⟨w, hw, hw'⟩ := exists_third hv (M.tail a) (M.tail (M.rev a))
    exact ⟨⟨⟨w, hw'⟩, ⟨M.tail a, h⟩, mt (congrArg Subtype.val) hw⟩⟩
  rot := M.rot * swap a (M.rev a)
  sameCycle_iff x y := by
    have hn := mt (M.sameCycle_iff a (M.rev a)).mp h
    simp only [sameCycle_mul_swap_iff hn, M.sameCycle_iff, mergeVertex_eq_iff]
  redundant := Or.inl (by simp [mergeVertex, h])

include h hv hc in
theorem contraction_survivors :
    ∀ x, ∃ y : RemainingEnds a (M.rev a), (M.rot * swap a (M.rev a)).SameCycle x y :=
  (M.contraction a h hv).survivors hc

include h hv hc in
omit [DecidableEq A] in
theorem not_both_fixed (ha : M.rot a = a) : M.rot (M.rev a) ≠ M.rev a := by
  have hs := (exists_remainingEnd_iff.mp (M.contraction_survivors a h hv hc)).2.2
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right] at hs
  exact fun hb => hs hb ha

theorem graph_contraction :
    ((M.contraction a h hv).result hc).graph = M.graph.map (mergeVertex h) :=
  (M.contraction a h hv).graph_result hc

theorem map_graph_contraction {π : V → W} (he : π (M.tail a) = π (M.tail (M.rev a))) :
    ((M.contraction a h hv).result hc).graph.map (π ∘ Subtype.val) = M.graph.map π := by
  rw [M.graph_contraction, SimpleGraph.map_map, comp_mergeVertex h he]

theorem connected_fiber_contraction {π : V → W} (he : π (M.tail a) = π (M.tail (M.rev a)))
    {p : W} (hp : (M.graph.induce {x | π x = p}).Connected) :
    (((M.contraction a h hv).result hc).graph.induce {x | π x.val = p}).Connected := by
  rw [M.graph_contraction]
  apply connected_induce_map_of_surjective (mergeVertex_surjective h)
  change (M.graph.induce {x | ((π ∘ Subtype.val) ∘ mergeVertex h) x = p}).Connected
  rwa [comp_mergeVertex h he]

theorem contraction_counts :
    let N := (M.contraction a h hv).result hc
    Nat.card {z : V // z ≠ M.tail (M.rev a)} + 1 = Nat.card V ∧
      cycleCount (N.rot * N.rev) = cycleCount (M.rot * M.rev) := by
  let N := (M.contraction a h hv).result hc
  rw [← M.cycleCount_rot, ← N.cycleCount_rot]
  exact contraction_cycleCounts (ι := M.rev) rfl (M.rev_rev a)
    (mt (M.sameCycle_iff _ _).mp h) (M.contraction_survivors a h hv hc)

theorem euler_contraction (he : M.Euler) : ((M.contraction a h hv).result hc).Euler := by
  obtain ⟨hV, hF⟩ := M.contraction_counts a h hv hc
  have hA := card_remainingEnds_add (M.rev_ne a).symm
  rw [Euler, M.cycleCount_rot] at he
  rw [Euler, cycleCount_rot, hF]
  omega

end Contraction

section Deletion
variable (hd : M.Deletable a) (hv : 3 ≤ Nat.card V) (hc : M.graph.Connected)

def deletion : M.Reduction a V where
  q := id
  onto := Function.surjective_id
  nontrivial := by
    obtain ⟨w, hw, _⟩ := exists_third hv (M.tail a) (M.tail (M.rev a))
    exact ⟨⟨w, M.tail a, hw⟩⟩
  rot := M.rot
  sameCycle_iff := M.sameCycle_iff
  redundant := hd

include hd hv hc in
theorem deletion_survivors :
    ∀ x, ∃ y : RemainingEnds a (M.rev a), M.rot.SameCycle x y :=
  (M.deletion a hd hv).survivors hc

variable [DecidableEq A]

theorem graph_deletion : ((M.deletion a hd hv).result hc).graph = M.graph :=
  ((M.deletion a hd hv).graph_result hc).trans (SimpleGraph.map_id _)

theorem deletion_face_bound :
    let N := (M.deletion a hd hv).result hc
    cycleCount (M.rot * M.rev) ≤ cycleCount (N.rot * N.rev) + 1 :=
  (deletion_cycleCounts (ι := M.rev) rfl (M.rev_rev a) (M.rev_ne a).symm
    (M.deletion_survivors a hd hv hc)).2

theorem euler_deletion (he : M.Euler) : ((M.deletion a hd hv).result hc).Euler := by
  have hF := M.deletion_face_bound a hd hv hc
  have hA := card_remainingEnds_add (M.rev_ne a).symm
  rw [Euler, M.cycleCount_rot] at he
  rw [Euler, cycleCount_rot]
  omega

end Deletion

end DelaunayChains.IntegerCoordinates.RotationSystem
