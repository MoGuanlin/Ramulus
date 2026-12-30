import DelaunayChains.IntegerCoordinates.RotationSimplification

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Equiv Finset
open scoped Classical

variable {A V P : Type*} [Finite A]

theorem three_mul_cycleCount_le (σ : Perm A)
    (h₁ : ∀ a, σ a ≠ a) (h₂ : ∀ a, σ (σ a) ≠ a) :
    3 * cycleCount σ ≤ Nat.card A := by
  let Q := Quotient (Perm.SameCycle.setoid σ)
  let f : A → Q := Quotient.mk _
  let := Fintype.ofFinite A
  let := Fintype.ofFinite Q
  have step (a : A) : f (σ a) = f a := Quotient.sound (Perm.SameCycle.refl σ a).apply_left
  have h (q : Q) : 3 ≤ #{a | f a = q} := by
    refine Quotient.inductionOn q fun a => ?_
    change 3 ≤ #{b | f b = f a}
    exact two_lt_card_iff.mpr ⟨a, σ a, σ (σ a), by simp, by simp [step], by simp [step],
      (h₁ a).symm, (h₂ a).symm, (h₁ (σ a)).symm⟩
  have ht := sum_le_sum (s := univ) fun q _ => h q
  rw [sum_card_fiberwise_eq_card_filter] at ht
  change 3 * Nat.card Q ≤ Nat.card A
  simpa [Nat.card_eq_fintype_card, mul_comm] using ht

namespace RotationSystem
namespace IsSimple
variable {M : RotationSystem A V} (hs : M.IsSimple)
include hs

theorem face_ne (a : A) : (M.rot * M.rev) a ≠ a := by
  intro h
  exact hs.tail_ne a ((congrArg M.tail h.symm).trans (M.tail_rot _))

theorem face_face_ne (hc : M.graph.Connected) (hv : 3 ≤ Nat.card V) (a : A) :
    (M.rot * M.rev) ((M.rot * M.rev) a) ≠ a := by
  let b := (M.rot * M.rev) a
  intro h
  have hb : b = M.rev a := by
    refine hs.eq_of_endpoints (M.tail_rot _) ?_
    rw [M.rev_rev]
    exact (M.tail_rot (M.rev b)).symm.trans (congrArg M.tail h)
  change M.rot (M.rev b) = a at h
  rw [hb, M.rev_rev] at h
  exact M.not_both_fixed a (hs.tail_ne a) hv hc h hb

theorem three_mul_faces_le [Fintype V] (hc : M.graph.Connected) (hv : 3 ≤ Nat.card V) :
    3 * cycleCount (M.rot * M.rev) ≤ 2 * M.graph.edgeFinset.card :=
  (three_mul_cycleCount_le _ hs.face_ne (hs.face_face_ne hc hv)).trans_eq hs.card_ends

theorem card_edges_add_six_le [Fintype V] (hc : M.graph.Connected) (he : M.Euler)
    (hv : 3 ≤ Nat.card V) : M.graph.edgeFinset.card + 6 ≤ 3 * Nat.card V := by
  have hf := hs.three_mul_faces_le hc hv
  rw [Euler, M.cycleCount_rot, hs.card_ends] at he
  omega

end IsSimple

theorem card_map_edges_add_six_le (M : RotationSystem A V) {π : V → P}
    (hπ : Function.Surjective π) (hf : ∀ p, (M.graph.induce {x | π x = p}).Connected)
    (hc : M.graph.Connected) (he : M.Euler) (hp : 3 ≤ Nat.card P) :
    Nat.card (M.graph.map π).edgeSet + 6 ≤ 3 * Nat.card P := by
  obtain ⟨_, _, N, hG, hC, hE, hS⟩ := M.simpleQuotient hπ hf hc he hp
  have := Finite.of_surjective N.tail N.onto
  let := Fintype.ofFinite P
  simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hG] using
    hS.card_edges_add_six_le hC hE hp

end RotationSystem
end DelaunayChains.IntegerCoordinates
