module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryUnitFlows

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open SimpleGraph

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) {x y : B.Vertex}

def pathVector (P : B.H.Path x y) (e : B.H.edgeSet) : ℝ :=
  if e.val ∈ P.val.edges then 1 else 0

theorem pathVector_eq_one_iff (P : B.H.Path x y) (e : B.H.edgeSet) :
    B.pathVector P e = 1 ↔ e.val ∈ P.val.edges := by
  simp [pathVector]

theorem pathVector_eq_zero_iff (P : B.H.Path x y) (e : B.H.edgeSet) :
    B.pathVector P e = 0 ↔ e.val ∉ P.val.edges := by
  simp [pathVector]

theorem pathVector_zero_or_one (P : B.H.Path x y) (e : B.H.edgeSet) :
    B.pathVector P e = 0 ∨ B.pathVector P e = 1 := by
  rw [pathVector_eq_zero_iff, pathVector_eq_one_iff]
  exact em' _

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

theorem sum_pathVector_smul (P : B.H.Path x y) (w : B.H.edgeSet → E) :
    (∑ e, B.pathVector P e • w e) =
      (P.val.darts.map fun d => w ⟨d.edge, d.edge_mem⟩).sum := by
  let l := P.val.darts.map fun d => (⟨d.edge, d.edge_mem⟩ : B.H.edgeSet)
  have hl : l.map Subtype.val = P.val.edges := by
    simp only [l, List.map_map, Function.comp_def, Walk.edges_eq_map_darts]
  have hn : l.Nodup := List.Nodup.of_map Subtype.val (hl.symm ▸ P.isTrail.edges_nodup)
  have hf : (Finset.univ.filter fun e : B.H.edgeSet => e.val ∈ P.val.edges) = l.toFinset := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, ← hl,
      List.mem_map_of_injective Subtype.val_injective]
  simp only [pathVector, ite_smul, one_smul, zero_smul, ← Finset.sum_filter, hf,
    List.sum_toFinset w hn]
  simp only [l, List.map_map, Function.comp_def]

theorem sum_pathVector_smul_edges (P : B.H.Path x y) (w : Sym2 B.Vertex → E) :
    (∑ e, B.pathVector P e • w e.val) = (P.val.edges.map w).sum := by
  rw [B.sum_pathVector_smul P (fun e => w e.val), Walk.edges_eq_map_darts, List.map_map]
  rfl

variable (p : B.Vertex → ℂ)

theorem sum_pathVector_mul_edgeLength (P : B.H.Path x y) :
    (∑ e, B.pathVector P e * B.edgeLength p e.val) = B.walkLength p P.val :=
  B.sum_pathVector_smul_edges P (B.edgeLength p)

theorem sum_flowIncidence_darts (w : B.H.Walk x y)
    (h : ∀ d ∈ w.darts, B.Forward p d) :
    (w.darts.map fun d => (B.flowIncidence p).col ⟨d.edge, d.edge_mem⟩).sum =
      Pi.single x 1 - Pi.single y 1 := by
  induction w with
  | nil => simp
  | @cons a b c e v ih =>
    let d : B.H.Dart := ⟨(a, b), e⟩
    have hd : B.orient p ⟨d.edge, d.edge_mem⟩ = d :=
      (B.orient_eq_iff p _ d).mpr ⟨rfl, h d List.mem_cons_self⟩
    rw [Walk.darts_cons, List.map_cons, List.sum_cons, flowIncidence_col, hd,
      ih (fun f hf => h f (List.mem_cons_of_mem _ hf))]
    exact sub_add_sub_cancel _ _ _

theorem netOutflow_pathVector (P : B.H.Path x y)
    (h : ∀ d ∈ P.val.darts, B.Forward p d) :
    B.netOutflow p (B.pathVector P) = Pi.single x 1 - Pi.single y 1 := by
  calc
    _ = ∑ e, B.pathVector P e • (B.flowIncidence p).col e := by
      funext a
      simp only [netOutflow, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col, Matrix.transpose_apply, mul_comm]
    _ = _ := (B.sum_pathVector_smul P (B.flowIncidence p).col).trans
      (B.sum_flowIncidence_darts p P.val h)

theorem pathVector_mem_unitFlows (P : B.H.Path B.source B.target)
    (h : ∀ d ∈ P.val.darts, B.Forward p d) :
    B.pathVector P ∈ B.unitFlows p :=
  (B.mem_unitFlows_iff p _).mpr (B.netOutflow_pathVector p P h)

def shortestPathVectors : Set (B.H.edgeSet → ℝ) :=
  B.pathVector '' {P : B.H.Path B.source B.target |
    B.walkLength p P.val = B.terminalDistance p}

theorem mem_shortestPathVectors_iff (f : B.H.edgeSet → ℝ) :
    f ∈ B.shortestPathVectors p ↔ ∃ P : B.H.Path B.source B.target,
      B.walkLength p P.val = B.terminalDistance p ∧ B.pathVector P = f :=
  Iff.rfl

theorem shortestPathVectors_finite : (B.shortestPathVectors p).Finite :=
  (Set.toFinite _).image _

theorem shortestPathVectors_nonempty : (B.shortestPathVectors p).Nonempty := by
  obtain ⟨P, hP⟩ := B.exists_shortest_path p B.source B.target
  exact ⟨_, P, hP, rfl⟩

end BoundaryLists

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)
  {P : D.boundary.H.Path D.boundary.source D.boundary.target}

theorem pathVector_mem_unitFlows_of_shortest
    (hP : D.boundary.walkLength D.develop P.val = D.boundary.terminalDistance D.develop) :
    D.boundary.pathVector P ∈ D.boundary.unitFlows D.develop := by
  apply D.boundary.pathVector_mem_unitFlows D.develop P
  intro d hd
  exact (D.boundary.forward_iff D.develop d).mpr (.inl (D.sourceLabel_lt_of_mem_darts hP hd))

theorem shortestPathVectors_subset_unitFlows :
    D.boundary.shortestPathVectors D.develop ⊆ D.boundary.unitFlows D.develop := by
  rintro _ ⟨P, hP, rfl⟩
  exact D.pathVector_mem_unitFlows_of_shortest hP

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
