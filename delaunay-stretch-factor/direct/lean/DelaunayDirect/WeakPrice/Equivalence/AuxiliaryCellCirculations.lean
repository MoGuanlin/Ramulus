module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPathSpan

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (p : B.Vertex → ℂ)

theorem netOutflow_signed_single (e : B.H.edgeSet) {x y : B.Vertex}
    (he : e.val = s(x, y)) :
    B.netOutflow p (B.flowIncidence p x e • Pi.single e 1) =
      Pi.single x 1 - Pi.single y 1 := by
  rw [map_smul, netOutflow_single]
  rcases Sym2.eq_iff.mp ((B.edge_orient p e).trans he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [flowIncidence_fst, one_smul]
  · rw [flowIncidence_snd, neg_one_smul, neg_sub]

theorem exists_shortest_path_mem_edges_of_mem_affineSpan
    {f : B.H.edgeSet → ℝ} (hf : f ∈ affineSpan ℝ (B.shortestPathVectors p))
    {e : B.H.edgeSet} (he : f e ≠ 0) :
    ∃ P : B.H.Path B.source B.target,
      B.walkLength p P.val = B.terminalDistance p ∧ e.val ∈ P.val.edges := by
  by_contra h
  have hz : Set.EqOn (AffineMap.proj e : (B.H.edgeSet → ℝ) →ᵃ[ℝ] ℝ)
      (AffineMap.const ℝ _ 0) (B.shortestPathVectors p) := by
    rintro _ ⟨P, hP, rfl⟩
    exact (B.pathVector_eq_zero_iff P e).mpr fun hmem => h ⟨P, hP, hmem⟩
  exact he (AffineMap.eqOn_affineSpan hz hf)

end BoundaryLists

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

def cellEdge (i : Fin (n + 1)) : (D.cell i).Vertex ↪ D.boundary.H.edgeSet where
  toFun k := ⟨D.sideMap i k, D.sideMap_mem_edgeSet i k⟩
  inj' := fun _ _ h => D.sideMap_injective i (congrArg Subtype.val h)

@[simp] theorem cellEdge_val (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    (D.cellEdge i k).val = D.sideMap i k := rfl

def cellCirculation (i : Fin (n + 1)) : D.boundary.H.edgeSet → ℝ :=
  ∑ k, D.boundary.flowIncidence D.develop (D.vertexMap i k) (D.cellEdge i k) •
    Pi.single (D.cellEdge i k) 1

theorem netOutflow_cellCirculation (i : Fin (n + 1)) :
    D.boundary.netOutflow D.develop (D.cellCirculation i) = 0 := by
  let v (k : (D.cell i).Vertex) : D.boundary.Vertex → ℝ := Pi.single (D.vertexMap i k) 1
  calc
    _ = ∑ k, (v k - v (k + 1)) := by
      rw [cellCirculation, map_sum]
      exact Finset.sum_congr rfl fun k _ =>
        D.boundary.netOutflow_signed_single D.develop (D.cellEdge i k) rfl
    _ = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact (Equiv.sum_comp (Equiv.addRight 1) v).symm

theorem cellCirculation_mem (i : Fin (n + 1)) :
    D.cellCirculation i ∈ D.boundary.circulations D.develop :=
  LinearMap.mem_ker.mpr (D.netOutflow_cellCirculation i)

theorem cellCirculation_cellEdge (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    D.cellCirculation i (D.cellEdge i k) =
      D.boundary.flowIncidence D.develop (D.vertexMap i k) (D.cellEdge i k) := by
  simp [cellCirculation, Finset.sum_apply, Pi.single_apply]

theorem abs_cellCirculation_cellEdge (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    |D.cellCirculation i (D.cellEdge i k)| = 1 := by
  rw [D.cellCirculation_cellEdge]
  rcases Sym2.eq_iff.mp (D.boundary.edge_orient D.develop (D.cellEdge i k)) with
    ⟨hx, _⟩ | ⟨_, hx⟩
  · rw [← hx, BoundaryLists.flowIncidence_fst, abs_one]
  · rw [← hx, BoundaryLists.flowIncidence_snd, abs_neg, abs_one]

theorem support_cellCirculation (i : Fin (n + 1)) :
    Function.support (D.cellCirculation i) = Set.range (D.cellEdge i) := by
  ext e
  rw [Function.mem_support]
  constructor
  · intro he
    by_contra h
    apply he
    rw [cellCirculation, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : e ≠ D.cellEdge i k := fun heq => h ⟨k, heq.symm⟩
    simp [hne]
  · rintro ⟨k, rfl⟩ h
    have ha := D.abs_cellCirculation_cellEdge i k
    simp [h] at ha

theorem unitFlows_apply_surjective (e : D.boundary.H.edgeSet) :
    ∀ a : ℝ, ∃ f ∈ D.boundary.unitFlows D.develop, f e = a := by
  obtain ⟨i, k, he⟩ := (D.mem_edgeSet_iff e.val).mp e.property
  apply (D.boundary.unitFlows_apply_surjective_iff D.develop e).mpr
  refine ⟨D.cellCirculation i, D.cellCirculation_mem i, ?_⟩
  rw [← Function.mem_support, D.support_cellCirculation]
  exact ⟨k, Subtype.ext he⟩

def SeparatorsTight : Prop :=
  ∀ j, |D.boundary.sourceLabel D.develop (D.boundary.joinUpper j) -
      D.boundary.sourceLabel D.develop (D.boundary.joinLower j)| =
    dist (D.separator j).L (D.separator j).U

variable (hspan : affineSpan ℝ (D.boundary.shortestPathVectors D.develop) =
  D.boundary.unitFlows D.develop)

include hspan

theorem exists_shortest_path_mem_edges_of_span {e : Sym2 D.boundary.Vertex}
    (he : e ∈ D.boundary.H.edgeSet) :
    ∃ P : D.boundary.H.Path D.boundary.source D.boundary.target,
      D.boundary.walkLength D.develop P.val = D.boundary.terminalDistance D.develop ∧
      e ∈ P.val.edges := by
  obtain ⟨f, hf, h1⟩ := D.unitFlows_apply_surjective ⟨e, he⟩ 1
  rw [← hspan] at hf
  exact D.boundary.exists_shortest_path_mem_edges_of_mem_affineSpan D.develop hf
    (h1.trans_ne one_ne_zero)

theorem sourceLabel_tight_of_span {x y : D.boundary.Vertex} (hxy : D.boundary.H.Adj x y) :
    |D.boundary.sourceLabel D.develop x - D.boundary.sourceLabel D.develop y| =
      dist (D.develop x) (D.develop y) := by
  obtain ⟨P, hP, he⟩ := D.exists_shortest_path_mem_edges_of_span hspan (e := s(x, y)) hxy
  exact D.boundary.sourceLabel_tight_of_mem_edges D.develop hP he

theorem separatorsTight_of_span : D.SeparatorsTight := by
  intro j
  rw [abs_sub_comm, D.sourceLabel_tight_of_span hspan (D.boundary.adj_join j),
    D.develop_joinLower, D.develop_joinUpper]

end AuxiliaryDevelopment

namespace AuxiliaryTest.Maximizes

variable [NeZero n] {M B : ℕ} {r₀ δ : ℝ} {T : AuxiliaryTest n}
  (hT : T.Maximizes M B r₀ δ) (hδ : 0 < δ) (hd : r₀ < T.distance)

include hT hδ hd

theorem separatorsTight : T.SeparatorsTight :=
  T.separatorsTight_of_span (hT.affineSpan_shortestPathVectors_eq_unitFlows hδ hd)

end AuxiliaryTest.Maximizes

end DelaunayDirect.SaturatedPrice
