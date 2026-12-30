module

public import DelaunayDirect.GPMotion.AngleRank
public import DelaunayDirect.GPMotion.TriangulationCounts
public import DelaunayDirect.GPMotion.CutBound

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open scoped Classical

variable {S : Finset Pt} (D : DelaunayTriangulation S)

def angleRowRelations : Submodule ℝ (D.graph.edgeFinset → ℝ) :=
  (Fintype.linearCombination ℝ (angleRows D D.graph.edgeFinset)).ker

theorem finrank_angleRowRelations :
    Module.finrank ℝ (angleRowRelations D) = (boundarySites S)ᶜ.card + 1 := by
  have h := (Fintype.linearCombination ℝ
    (angleRows D D.graph.edgeFinset)).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, finrank_span_angleRows, Module.finrank_pi,
    Fintype.card_coe] at h
  have hv := (angleDifferential D D.graph.edgeFinset).ker.finrank_le
  rw [finrank_ker_angleDifferential, finrank_siteVelocities] at hv
  have he := card_edgeFinset_add_boundarySites D
  have hb := (Finset.card_add_card_compl (boundarySites S)).trans (Fintype.card_coe S)
  unfold angleRowRelations
  omega

abbrev AngleRelationIndex (S : Finset Pt) := Option ↥((boundarySites S)ᶜ)

def angleRelationVector (E : Finset (Sym2 S)) (k : AngleRelationIndex S) (e : E) : ℝ :=
  match k with
  | none => 1
  | some i => if i.val ∈ e.val then 1 else 0

theorem angleRelationVector_mem (k : AngleRelationIndex S) :
    angleRelationVector D.graph.edgeFinset k ∈ angleRowRelations D := by
  rw [angleRowRelations, LinearMap.mem_ker, Fintype.linearCombination_apply]
  cases k with
  | none =>
    simp only [angleRelationVector, one_smul, angleRows]
    rw [Finset.sum_coe_sort _ (fun e => (edgeAngleRate D e).toLinearMap),
      ← ContinuousLinearMap.toLinearMap_sum, sum_edgeAngleRate_eq_zero]
    rfl
  | some i =>
    have hi : i.val.val ∈ interior (convexHull ℝ (S : Set Pt)) := by
      simpa only [Finset.mem_compl, mem_boundarySites, not_not] using i.property
    simp only [angleRelationVector, ite_smul, one_smul, zero_smul, angleRows]
    rw [Finset.sum_coe_sort _ (fun e => if i.val ∈ e then (edgeAngleRate D e).toLinearMap else 0),
      ← Finset.sum_filter, ← SimpleGraph.incidenceFinset_eq_filter,
      ← ContinuousLinearMap.toLinearMap_sum, sum_incidenceFinset_edgeAngleRate_eq_zero D hi]
    rfl

variable {i j : S} (a : AngleRelationIndex S → ℝ)

def angleSiteCoeff (i : S) : ℝ :=
  ∑ k : ↥((boundarySites S)ᶜ), if k.val = i then a (some k) else 0

theorem angleSiteCoeff_of_boundary (hi : i ∈ boundarySites S) : angleSiteCoeff a i = 0 := by
  refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
  exact fun h => Finset.mem_compl.mp k.property (h.symm ▸ hi)

theorem angleSiteCoeff_of_interior (i : ↥((boundarySites S)ᶜ)) :
    angleSiteCoeff a i.val = a (some i) := by
  simp [angleSiteCoeff]

theorem sum_smul_angleRelationVector {E : Finset (Sym2 S)}
    (hij : i ≠ j) (he : s(i, j) ∈ E) :
    (∑ k, a k • angleRelationVector E k) ⟨s(i, j), he⟩ =
      a none + (angleSiteCoeff a i + angleSiteCoeff a j) := by
  rw [Finset.sum_apply, Fintype.sum_option]
  simp only [Pi.smul_apply, smul_eq_mul, angleRelationVector, mul_one, angleSiteCoeff]
  rw [← Finset.sum_add_distrib]
  refine congrArg (a none + ·) (Finset.sum_congr rfl fun k _ => ?_)
  by_cases h : k.val = i
  · simp [h, hij]
  · simp [h]

theorem linearIndependent_angleRelationVector_forced (D : DelaunayTriangulation S) :
    LinearIndependent ℝ (angleRelationVector (forcedGraph (Subtype.val : S → Pt)).edgeFinset) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eqn {u v : S} (h : (forcedGraph (Subtype.val : S → Pt)).Adj u v) :
      c none + (angleSiteCoeff c u + angleSiteCoeff c v) = 0 := by
    have he : s(u, v) ∈ (forcedGraph (Subtype.val : S → Pt)).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr h
    rw [← sum_smul_angleRelationVector c h.ne he, hc]
    rfl
  obtain ⟨p, hp⟩ := orientedBoundaryEdges_nonempty D
  have h₁ := angleSiteCoeff_of_boundary c ((bijOn_fst_orientedBoundaryEdges D).mapsTo hp)
  have h₂ := angleSiteCoeff_of_boundary c ((bijOn_snd_orientedBoundaryEdges D).mapsTo hp)
  have htotal := eqn (forcedGraph_adj_of_mem_boundaryRays (mem_orientedBoundaryEdges.mp hp))
  rw [h₁, h₂, add_zero, add_zero] at htotal
  have hzero (u : S) : angleSiteCoeff c u = 0 := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (forcedGraph_preconnected Subtype.val_injective p.1 u)
    induction path with
    | refl => exact h₁
    | tail _ h ih =>
      have ht := eqn h
      rwa [htotal, ih, zero_add, zero_add] at ht
  rintro (_ | i)
  · exact htotal
  · rw [← angleSiteCoeff_of_interior c i, hzero]

def restrictForcedCoeffs : (D.graph.edgeFinset → ℝ) →ₗ[ℝ]
    ((forcedGraph (Subtype.val : S → Pt)).edgeFinset → ℝ) :=
  LinearMap.funLeft ℝ ℝ fun e =>
    ⟨e.val, SimpleGraph.edgeFinset_mono (forcedGraph_le D) e.property⟩

theorem linearIndependent_angleRelationVector :
    LinearIndependent ℝ (angleRelationVector D.graph.edgeFinset) :=
  LinearIndependent.of_comp (restrictForcedCoeffs D) (linearIndependent_angleRelationVector_forced D)

theorem span_angleRelationVector :
    Submodule.span ℝ (Set.range (angleRelationVector D.graph.edgeFinset)) =
      angleRowRelations D := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩
    exact angleRelationVector_mem D k
  · rw [finrank_span_eq_card (linearIndependent_angleRelationVector D),
      finrank_angleRowRelations, Fintype.card_option, Fintype.card_coe]

theorem angleRowRelation_eq_zero {c : D.graph.edgeFinset → ℝ} (hc : c ∈ angleRowRelations D)
    (hz : restrictForcedCoeffs D c = 0) : c = 0 := by
  rw [← span_angleRelationVector, Submodule.mem_span_range_iff_exists_fun] at hc
  obtain ⟨b, rfl⟩ := hc
  rw [map_sum] at hz
  simp only [map_smul] at hz
  have hb := Fintype.linearIndependent_iff.mp (linearIndependent_angleRelationVector_forced D) b hz
  simp [hb]

end DelaunayDirect.GPMotion
