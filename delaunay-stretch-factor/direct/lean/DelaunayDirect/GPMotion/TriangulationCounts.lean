module

public import DelaunayDirect.GPMotion.BoundaryWinding
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open scoped Classical Real

variable {S : Finset Pt} (D : DelaunayTriangulation S)

theorem card_triangles_add_boundarySites :
    D.triangles.card + (boundarySites S).card + 2 = 2 * S.card := by
  have h := Finset.sum_add_sum_compl (boundarySites S) (fun i => vertexAngleSum D i Subtype.val)
  have hi : ∑ i ∈ (boundarySites S)ᶜ, vertexAngleSum D i Subtype.val =
      (boundarySites S)ᶜ.card * (2 * π) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hi => vertexAngleSum_of_interior D (by simpa using hi)
  rw [sum_boundaryAngles, hi, sum_vertexAngleSum] at h
  have hc : ((boundarySites S).card : ℝ) + (boundarySites S)ᶜ.card = S.card := by
    exact_mod_cast (Finset.card_add_card_compl (boundarySites S)).trans (Fintype.card_coe S)
  have he : (D.triangles.card : ℝ) + (boundarySites S).card + 2 = 2 * S.card := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    rw [← hc]
    linarith
  exact_mod_cast he

theorem card_triangles :
    D.triangles.card = 2 * S.card - 2 - (boundarySites S).card :=
  Nat.eq_sub_of_add_eq (Nat.eq_sub_of_add_eq (card_triangles_add_boundarySites D))

theorem sum_card_edgeOppositeSites :
    ∑ e ∈ D.graph.edgeFinset, (edgeOppositeSites D e).card = 3 * D.triangles.card := by
  have h := sum_edgeOppositeSites D (fun _ _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h, mul_comm]
  refine Finset.sum_const_nat fun T hT => ?_
  obtain ⟨_, _, _, ht⟩ := exists_incidentTriangle_of_mem hT
  simpa using ht.sum_triangleIncidences (fun _ _ => (1 : ℕ))

theorem twice_card_edgeFinset :
    2 * D.graph.edgeFinset.card = 3 * D.triangles.card + (boundarySites S).card := by
  rw [← sum_card_edgeOppositeSites, ← card_boundaryEdges D, boundaryEdges, Finset.card_filter,
    ← Finset.sum_add_distrib, mul_comm]
  refine (Finset.sum_const_nat fun e he => ?_).symm
  induction e using Sym2.inductionOn with
  | mk i j =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rw [card_edgeOppositeSites D he]
    split <;> decide

theorem card_edgeFinset_add_boundarySites :
    D.graph.edgeFinset.card + (boundarySites S).card + 3 = 3 * S.card := by
  have ht := card_triangles_add_boundarySites D
  have he := twice_card_edgeFinset D
  omega

theorem card_edgeFinset :
    D.graph.edgeFinset.card = 3 * S.card - 3 - (boundarySites S).card :=
  Nat.eq_sub_of_add_eq (Nat.eq_sub_of_add_eq (card_edgeFinset_add_boundarySites D))

end DelaunayDirect.GPMotion
