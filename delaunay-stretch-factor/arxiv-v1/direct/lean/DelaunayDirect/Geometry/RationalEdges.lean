module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.Topology.GDelta.Basic
public import DelaunayDirect.EdgeReading.TriangleCoverage
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Sym

@[expose] public section

namespace DelaunayDirect.Geometry

variable {ι : Type*} [DecidableEq ι] {i j k : ι} {t u : Finset ι}

def faceSides (t : Finset ι) : Finset (Sym2 ι) :=
  t.sym2.filter fun p => ¬ p.IsDiag

theorem mk_mem_faceSides :
    s(i, j) ∈ faceSides t ↔ i ≠ j ∧ i ∈ t ∧ j ∈ t := by
  rw [faceSides, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_comm]

theorem faceSides_triple (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    faceSides {i, j, k} = {s(i, j), s(i, k), s(j, k)} := by
  ext ⟨a, b⟩
  simp only [mk_mem_faceSides, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  grind

theorem faceSides_inter (t u : Finset ι) :
    faceSides (t ∩ u) = faceSides t ∩ faceSides u := by
  ext ⟨a, b⟩
  simp only [mk_mem_faceSides, Finset.mem_inter]
  tauto

theorem faceSides_inter_eq_singleton (ht : t.card = 3) (hu : u.card = 3) (hne : t ≠ u)
    {p : Sym2 ι} (hp : p ∈ faceSides t ∩ faceSides u) :
    faceSides t ∩ faceSides u = {p} := by
  rw [← faceSides_inter] at hp ⊢
  obtain ⟨i, j⟩ := p
  obtain ⟨hij, hi, hj⟩ := mk_mem_faceSides.mp hp
  have hlt : (t ∩ u).card < 3 := by
    by_contra! hge
    exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (ht.le.trans hge)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hu.le.trans hge)))
  have he : ({i, j} : Finset ι) = t ∩ u := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
    · rw [Finset.card_pair hij]
      exact Nat.le_of_lt_succ hlt
  rw [← he]
  ext ⟨a, b⟩
  simp only [mk_mem_faceSides, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  grind

end DelaunayDirect.Geometry
