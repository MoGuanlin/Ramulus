module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryJourneyDevelopment
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Tactic.Choose

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion

open Set SimpleGraph TerminalRefinement SegmentNormalization

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j : Fin (n + 1)}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex} (P : D.TransversePortion i j p x y)

local notation "m" => (j.val - i.val)
local notation "S" => p i.castSucc
local notation "T" => p j.succ

private theorem vertexMap_eq_succ_iff (E : AuxiliaryDevelopment n)
    {k : Fin (n + 1)} {r : Fin n} (hlt : k < r.succ)
    (a : (E.cell k).Vertex) (b : (E.cell r.succ).Vertex) :
    E.vertexMap k a = E.vertexMap r.succ b ↔
      (b = (E.cell r.succ).entry ∧
        E.vertexMap k a = E.vertexMap r.castSucc ((E.cell r.castSucc).exit + 1)) ∨
      (b = (E.cell r.succ).entry + 1 ∧
        E.vertexMap k a = E.vertexMap r.castSucc (E.cell r.castSucc).exit) := by
  have hu := (E.vertexMap_entry_endpoints r).1.trans (E.vertexMap_exit_endpoints r).2.symm
  have hl := (E.vertexMap_entry_endpoints r).2.trans (E.vertexMap_exit_endpoints r).1.symm
  constructor
  · intro h
    rcases (E.vertexMap_mem_previous_iff r b).mp (mem_iUnion₂_of_mem hlt ⟨a, h⟩) with rfl | rfl
    · exact .inl ⟨rfl, h.trans hu⟩
    · exact .inr ⟨rfl, h.trans hl⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact h.trans hu.symm
    · exact h.trans hl.symm

private theorem vertexMap_eq_iff_of_le {k l : Fin (m + 1)} (hkl : k ≤ l)
    (a : (P.development.cell k).Vertex) (b : (P.development.cell l).Vertex) :
    P.development.vertexMap k a = P.development.vertexMap l b ↔
      D.vertexMap (P.cellIndex k) a = D.vertexMap (P.cellIndex l) b := by
  induction l using Fin.induction with
  | zero =>
    obtain rfl := le_antisymm hkl (Fin.zero_le k)
    exact (P.development.vertexMap_injective 0).eq_iff.trans
      (D.vertexMap_injective (P.cellIndex 0)).eq_iff.symm
  | succ r ih =>
    rcases hkl.lt_or_eq with hlt | rfl
    · have ho : P.cellIndex k < (P.separatorIndex r).succ := P.cellIndex.strictMono hlt
      refine (vertexMap_eq_succ_iff P.development hlt a b).trans
        (Iff.trans ?_ (vertexMap_eq_succ_iff D ho a b).symm)
      rw [P.entry_internal, P.exit_internal]
      have h := ih (Fin.le_castSucc_iff.mpr hlt)
      exact or_congr (and_congr Iff.rfl (h _)) (and_congr Iff.rfl (h _))
    · exact (P.development.vertexMap_injective r.succ).eq_iff.trans
        (D.vertexMap_injective (P.cellIndex r.succ)).eq_iff.symm

theorem vertexMap_eq_iff {k l : Fin (m + 1)}
    (a : (P.development.cell k).Vertex) (b : (P.development.cell l).Vertex) :
    P.development.vertexMap k a = P.development.vertexMap l b ↔
      D.vertexMap (P.cellIndex k) a = D.vertexMap (P.cellIndex l) b := by
  rcases le_total k l with h | h
  · exact P.vertexMap_eq_iff_of_le h a b
  · exact eq_comm.trans ((P.vertexMap_eq_iff_of_le h b a).trans eq_comm)

theorem existsUnique_originalVertex :
    ∃! f : P.development.boundary.Vertex → D.boundary.Vertex,
      ∀ k a, f (P.development.vertexMap k a) = D.vertexMap (P.cellIndex k) a := by
  choose k a ha using P.development.exists_vertexMap
  refine ⟨fun z => D.vertexMap (P.cellIndex (k z)) (a z),
    fun l b => (P.vertexMap_eq_iff _ b).mp (ha _), ?_⟩
  intro f hf
  funext z
  exact (congrArg f (ha z).symm).trans (hf _ _)

def originalVertex : P.development.boundary.Vertex → D.boundary.Vertex :=
  P.existsUnique_originalVertex.exists.choose

@[simp] theorem originalVertex_vertexMap (k : Fin (m + 1)) (a : (P.development.cell k).Vertex) :
    P.originalVertex (P.development.vertexMap k a) = D.vertexMap (P.cellIndex k) a :=
  P.existsUnique_originalVertex.exists.choose_spec k a

@[simp] theorem originalVertex_source : P.originalVertex P.development.boundary.source = x := by
  rw [← P.development.vertexMap_source, P.originalVertex_vertexMap, P.original_source]

@[simp] theorem originalVertex_target : P.originalVertex P.development.boundary.target = y := by
  rw [← P.development.vertexMap_target, P.originalVertex_vertexMap, P.original_target]

theorem sideAdmissible_iff (f : D.boundary.Vertex → ℝ) :
    P.development.boundary.SideAdmissible P.development.develop
      (fun v => f (P.originalVertex v) / dist S T) ↔
    ∀ k ∈ Icc i j, SideBounds (D.cell k).radius (D.cell k).θ (f ∘ D.vertexMap k) := by
  rw [P.development.sideAdmissible_iff, ← P.range_cellIndex, forall_mem_range]
  refine forall_congr' fun k => ?_
  simp only [Function.comp_def, P.originalVertex_vertexMap]
  exact P.development_sideBounds_iff k (f ∘ D.vertexMap (P.cellIndex k))

theorem sideAdmissible {f : D.boundary.Vertex → ℝ} (hf : D.boundary.SideAdmissible D.develop f) :
    P.development.boundary.SideAdmissible P.development.develop
      (fun v => f (P.originalVertex v) / dist S T) :=
  (P.sideAdmissible_iff f).mpr fun k _ => (D.sideAdmissible_iff f).mp hf k

theorem d_H_div_le_d_H (u v : P.development.boundary.Vertex) :
    D.boundary.d_H D.develop (P.originalVertex u) (P.originalVertex v) / dist S T ≤
      P.development.boundary.d_H P.development.develop u v := by
  have hf := D.boundary.admissible_d_H D.develop (P.originalVertex u)
  have hd := (P.sideAdmissible hf).le_d_H u v
  simpa only [BoundaryLists.d_H_self, zero_div, zero_sub, abs_neg, abs_div,
    abs_of_nonneg (D.boundary.d_H_nonneg D.develop _ _), abs_of_nonneg dist_nonneg] using hd

theorem d_H_div_le_terminalDistance :
    D.boundary.d_H D.develop x y / dist S T ≤
      P.development.boundary.terminalDistance P.development.develop := by
  simpa only [P.originalVertex_source, P.originalVertex_target, BoundaryLists.terminalDistance]
    using P.d_H_div_le_d_H P.development.boundary.source P.development.boundary.target

theorem d_H_le_test_distance_mul (h : D.StrictlyLegal) :
    D.boundary.d_H D.develop x y ≤ (P.test h).distance * dist S T :=
  (div_le_iff₀ (dist_pos.mpr P.ne)).mp P.d_H_div_le_terminalDistance

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion
