module

public import DelaunayDirect.GPMotion.RowRelations

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open scoped Classical

variable {S : Finset Pt} (D : DelaunayTriangulation S)

theorem optional_edgeFinset :
    (optionalGraph D).edgeFinset =
      D.graph.edgeFinset \ (forcedGraph (Subtype.val : S → Pt)).edgeFinset := by
  apply Finset.coe_injective
  rw [SimpleGraph.coe_edgeFinset, Finset.coe_sdiff, SimpleGraph.coe_edgeFinset,
    SimpleGraph.coe_edgeFinset, optionalGraph, SimpleGraph.edgeSet_sdiff]

theorem linearIndependent_angleRows_optional :
    LinearIndependent ℝ (angleRows D (optionalGraph D).edgeFinset) := by
  change LinearIndepOn ℝ (fun e => (edgeAngleRate D e).toLinearMap)
    (↑(optionalGraph D).edgeFinset : Set (Sym2 S))
  rw [linearIndepOn_finset_iff, optional_edgeFinset, Finset.sdiff_eq_filter]
  intro f hf
  rw [Finset.sum_filter] at hf
  let G := forcedGraph (Subtype.val : S → Pt)
  let c (e : Sym2 S) := if e ∉ G.edgeFinset then f e else 0
  have hrel : (fun e : D.graph.edgeFinset => c e.val) ∈ angleRowRelations D := by
    rw [angleRowRelations, LinearMap.mem_ker, Fintype.linearCombination_apply]
    simp only [angleRows]
    rw [Finset.sum_coe_sort _ (fun e => c e • (edgeAngleRate D e).toLinearMap)]
    simpa only [c, ite_smul, zero_smul] using hf
  have hzero : (fun e : D.graph.edgeFinset => c e.val) = 0 := by
    apply angleRowRelation_eq_zero D hrel
    funext e
    change c e.val = 0
    exact ite_eq_right (not_not.mpr e.property)
  intro e he
  obtain ⟨ht, hg⟩ := Finset.mem_filter.mp he
  exact (ite_eq_left hg : c e = f e).symm.trans (congrFun hzero ⟨e, ht⟩)

theorem finrank_span_angleRows_optional :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (angleRows D (optionalGraph D).edgeFinset))) =
      (optionalGraph D).edgeFinset.card := by
  rw [finrank_span_eq_card (linearIndependent_angleRows_optional D), Fintype.card_coe]

theorem surjective_angleDifferential_optional :
    Function.Surjective (angleDifferential D (optionalGraph D).edgeFinset) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [← finrank_span_angleRows_eq_range, finrank_span_angleRows_optional,
    Module.finrank_pi, Fintype.card_coe]

theorem exists_edgeAngleRate_eq_neg_one :
    ∃ w : S → Pt, ∀ e ∈ (optionalGraph D).edgeFinset, edgeAngleRate D e w = -1 := by
  obtain ⟨w, hw⟩ := surjective_angleDifferential_optional D (fun _ => -1)
  exact ⟨w, fun e he => congrFun hw ⟨e, he⟩⟩

def StrictAngleDirection (w : S → Pt) : Prop :=
  ∀ ⦃i j : S⦄, (optionalGraph D).Adj i j → edgeAngleRate D s(i, j) w < 0

theorem exists_strictAngleDirection : ∃ w, StrictAngleDirection D w := by
  obtain ⟨w, hw⟩ := exists_edgeAngleRate_eq_neg_one D
  refine ⟨w, fun i j hij => ?_⟩
  rw [hw s(i, j) (SimpleGraph.mem_edgeFinset.mpr hij)]
  exact neg_one_lt_zero

end DelaunayDirect.GPMotion
