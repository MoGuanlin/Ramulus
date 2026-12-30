module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPenaltyVariation
import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueConstancy
import Mathlib.Order.Filter.Finite

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Filter Topology

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (δ : ℝ)

theorem continuous_pathObjective {x y : B.Vertex} (P : B.H.Path x y) :
    Continuous (fun p => B.pathObjective δ p P) := by
  unfold pathObjective
  refine ((B.continuous_walkLength P.val).add (Continuous.const_mul ?_ δ)).add
    (Continuous.const_mul ?_ (δ ^ 2))
  · simp only [boundarySide, edgeLength_mk]
    exact continuous_finsetSum _ fun v _ =>
      (continuous_apply v).dist (continuous_apply (v + 1))
  · exact continuous_finsetSum _ fun r _ =>
      ((continuous_apply (B.joinUpper r)).norm.pow 2).add
        ((continuous_apply (B.joinLower r)).norm.pow 2)

variable (p : B.Vertex → ℂ)

theorem objective_le_pathObjective (P : B.H.Path B.source B.target) :
    B.objective δ p ≤ B.pathObjective δ p P :=
  add_le_add (add_le_add (B.d_H_le_walkLength p P.val) le_rfl) le_rfl

theorem lt_objective_iff {a : ℝ} :
    a < B.objective δ p ↔
      ∀ P : B.H.Path B.source B.target, a < B.pathObjective δ p P := by
  refine ⟨fun h P => h.trans_le (B.objective_le_pathObjective δ p P), fun h => ?_⟩
  obtain ⟨P, hP⟩ := B.exists_shortest_path p B.source B.target
  exact (h P).trans_eq ((B.pathObjective_eq_objective_iff δ p P).mpr hP)

theorem eventually_objective_lt_pathObjective_of_not_shortest :
    ∀ᶠ q in 𝓝 p, ∀ P : B.H.Path B.source B.target,
      B.walkLength p P.val ≠ B.terminalDistance p →
        B.objective δ p < B.pathObjective δ q P := by
  refine eventually_all.mpr fun P => eventually_all.mpr fun hP => ?_
  have hne := (B.pathObjective_eq_objective_iff δ p P).not.mpr hP
  exact ((B.continuous_pathObjective δ P).tendsto p).eventually_const_lt
    ((B.objective_le_pathObjective δ p P).lt_of_ne (Ne.symm hne))

theorem eventually_objective_lt_iff :
    ∀ᶠ q in 𝓝 p, B.objective δ p < B.objective δ q ↔
      ∀ P : B.H.Path B.source B.target, B.walkLength p P.val = B.terminalDistance p →
        B.objective δ p < B.pathObjective δ q P := by
  filter_upwards [B.eventually_objective_lt_pathObjective_of_not_shortest δ p] with q hq
  rw [B.lt_objective_iff]
  refine ⟨fun h P _ => h P, fun h P => ?_⟩
  by_cases hP : B.walkLength p P.val = B.terminalDistance p
  · exact h P hP
  · exact hq P hP

end BoundaryLists

namespace AuxiliaryDevelopment

variable [NeZero n] (D : AuxiliaryDevelopment n)

theorem frequently_pathVariation_eq_of_proper_span (δ : ℝ)
    (hlt : affineSpan ℝ (D.boundary.shortestPathVectors D.develop) <
      D.boundary.unitFlows D.develop) :
    ∃ᶠ u in 𝓝[≠] (0 : Fin (n + 1) → ℂ), ∃ t : ℝ, 0 ≤ t ∧
      ∀ f ∈ D.boundary.shortestPathVectors D.develop, D.pathVariation δ u f = (t : ℂ) := by
  obtain ⟨m, hm, hk, P, hP⟩ := D.exists_shortestPathBasis_of_lt hlt
  let g (i : Fin m) (u : Fin (n + 1) → ℂ) := D.pathVariation δ u (D.boundary.pathVector (P i))
  have ha : ∀ i, AnalyticAt ℂ (g i) 0 := fun i => D.analyticAt_pathVariation δ _
  have h0 : ∀ i, g i 0 = 0 := fun i => D.pathVariation_zero δ _
  refine (SimultaneousValue.frequently_nonneg hm hk ha h0).mono ?_
  rintro u ⟨t, ht, he⟩
  exact ⟨t, ht, fun _ hf => hP.eq_of_mem (D.pathVariation δ u) he hf⟩

variable {δ : ℝ}

theorem frequently_objective_lt_of_proper_span (hδ : 0 < δ)
    (hlt : affineSpan ℝ (D.boundary.shortestPathVectors D.develop) <
      D.boundary.unitFlows D.develop) :
    ∃ᶠ u in 𝓝[≠] (0 : Fin (n + 1) → ℂ),
      D.boundary.objective δ D.develop < D.boundary.objective δ (D.normalizedVertex u) := by
  have hnear := D.tendsto_normalizedVertex.eventually
    (D.boundary.eventually_objective_lt_iff δ D.develop)
  refine ((D.frequently_pathVariation_eq_of_proper_span δ hlt).and_eventually
    (D.eventually_separatorDisplacementSq_pos.and (hnear.filter_mono nhdsWithin_le_nhds))).mono ?_
  rintro u ⟨⟨t, ht, he⟩, hu, h⟩
  refine h.mpr fun P hP => D.objective_lt_pathObjective_of_shortest hδ hu hP ?_
  rwa [he _ ⟨P, hP, rfl⟩, Complex.ofReal_re]

theorem affineSpan_shortestPathVectors_eq_unitFlows_of_isLocalMax (hδ : 0 < δ)
    (hmax : IsLocalMax (D.boundary.objective δ ∘ D.normalizedVertex) 0) :
    affineSpan ℝ (D.boundary.shortestPathVectors D.develop) =
      D.boundary.unitFlows D.develop := by
  by_contra hne
  have hlt := lt_of_le_of_ne D.affineSpan_shortestPathVectors_le_unitFlows hne
  change ∀ᶠ u in 𝓝 0, D.boundary.objective δ (D.normalizedVertex u) ≤
    D.boundary.objective δ (D.normalizedVertex 0) at hmax
  rw [D.normalizedVertex_zero] at hmax
  exact (D.frequently_objective_lt_of_proper_span hδ hlt).filter_mono nhdsWithin_le_nhds
    (hmax.mono fun _ h => h.not_gt)

end AuxiliaryDevelopment

theorem AuxiliaryTest.Maximizes.affineSpan_shortestPathVectors_eq_unitFlows
    [NeZero n] {M B : ℕ} {r₀ δ : ℝ} {T : AuxiliaryTest n}
    (hT : T.Maximizes M B r₀ δ) (hδ : 0 < δ) (hd : r₀ < T.distance) :
    affineSpan ℝ (T.boundary.shortestPathVectors T.develop) = T.boundary.unitFlows T.develop :=
  T.affineSpan_shortestPathVectors_eq_unitFlows_of_isLocalMax hδ
    (hT.isLocalMax_normalizedObjective hd)

end DelaunayDirect.SaturatedPrice
