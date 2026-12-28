module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryBoundaryEdges
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace DelaunayDirect.SaturatedPrice

namespace RunGluing

theorem ofFn_steps {k : ℕ} {α : Type*} (r : Fin k → ℕ) (f : Fin (∑ i, r i) → α) :
    List.ofFn f =
      (List.ofFn fun i => List.ofFn fun x : Fin (r i) => f (stepEquiv r ⟨i, x⟩)).flatten := by
  let row (i : Fin k) := List.ofFn fun x : Fin (r i) => f (stepEquiv r ⟨i, x⟩)
  have h (a : Fin (k + 1)) :
      (List.ofFn f).take (cut r a).val = ((List.ofFn row).take a.val).flatten := by
    induction a using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hi : i.val < (List.ofFn row).length := by simp
      rw [val_cut_succ, List.take_add, ih, Fin.val_castSucc, Fin.val_succ,
        List.take_succ_eq_append_getElem hi, List.flatten_append, List.flatten_singleton,
        List.getElem_ofFn]
      apply congrArg (_ ++ ·)
      change ((List.ofFn f).drop (cut r i.castSucc).val).take (r i) = row i
      apply List.ext_getElem
      · have hb := (cut r i.succ).isLt
        rw [val_cut_succ] at hb
        simp only [row, List.length_ofFn, List.length_take, List.length_drop]
        omega
      · intro j hj hj'
        simp only [List.getElem_take, List.getElem_drop, row, List.getElem_ofFn]
        exact congrArg f (Fin.ext (val_stepEquiv r i ⟨j, by simpa [row] using hj'⟩).symm)
  have hl := h (Fin.last _)
  rw [cut_last, Fin.val_last, Fin.val_last, List.take_of_length_le (by simp),
    List.take_of_length_le (by simp)] at hl
  exact hl

end RunGluing

namespace BoundaryLists

open RunGluing SimpleGraph

variable {n : ℕ} (B : BoundaryLists n)

def H : SimpleGraph B.Vertex := SimpleGraph.fromEdgeSet B.edges

theorem edgeSet_H : B.H.edgeSet = ↑B.edges :=
  (SimpleGraph.edgeSet_eq_iff _ _).mpr
    ⟨rfl, Set.disjoint_left.mpr fun _ he => B.not_isDiag_of_mem_edges he⟩

theorem adj_iff (x y : B.Vertex) : B.H.Adj x y ↔ s(x, y) ∈ B.edges := by
  rw [← SimpleGraph.mem_edgeSet, edgeSet_H, Finset.mem_coe]

instance instDecidableAdj : DecidableRel B.H.Adj :=
  fun x y => decidable_of_iff _ (B.adj_iff x y).symm

theorem edgeFinset_H : B.H.edgeFinset = B.edges :=
  Finset.coe_injective (B.H.coe_edgeFinset.trans B.edgeSet_H)

theorem adj_boundary (z : B.Vertex) : B.H.Adj z (z + 1) :=
  (B.adj_iff _ _).mpr (B.boundarySide_mem_edges z)

theorem adj_lower (x : Fin B.L) : B.H.Adj (B.lower x.castSucc) (B.lower x.succ) := by
  rw [lower_step]
  exact B.adj_boundary _

theorem adj_upper (y : Fin B.U) : B.H.Adj (B.upper y.castSucc) (B.upper y.succ) := by
  rw [← upper_step]
  exact (B.adj_boundary _).symm

theorem adj_join (i : Fin n) : B.H.Adj (B.joinLower i) (B.joinUpper i) :=
  (B.adj_iff _ _).mpr (B.joiningSide_mem_edges i)

theorem adj_lower_run (i : Fin (n + 1)) (x : Fin (B.lowerSteps i)) :
    B.H.Adj (B.lower (index B.lowerSteps i x.castSucc))
      (B.lower (index B.lowerSteps i x.succ)) := by
  rw [index_castSucc, index_succ]
  exact B.adj_lower _

theorem adj_upper_run (i : Fin (n + 1)) (y : Fin (B.upperSteps i)) :
    B.H.Adj (B.upper (index B.upperSteps i y.castSucc))
      (B.upper (index B.upperSteps i y.succ)) := by
  rw [index_castSucc, index_succ]
  exact B.adj_upper _

section

variable {k : ℕ} (f : Fin (k + 1) → B.Vertex) (hf : Function.Injective f)
  (hs : f 0 = B.source) (ht : f (Fin.last _) = B.target)
  (ha : ∀ i : Fin k, B.H.Adj (f i.castSucc) (f i.succ))

def outerPath : B.H.Path B.source B.target := by
  have hn : List.ofFn f ≠ [] := mt List.ofFn_eq_nil_iff.mp (Nat.succ_ne_zero _)
  have hc : (List.ofFn f).IsChain B.H.Adj :=
    List.isChain_ofFn.mpr fun i hi => ha ⟨i, Nat.lt_of_succ_lt_succ hi⟩
  refine ⟨(Walk.ofSupport _ hn hc).copy ((List.head_ofFn hn).trans hs)
    ((List.getLast_ofFn hn).trans ht), ?_⟩
  rw [Walk.isPath_def, Walk.support_copy, Walk.support_ofSupport]
  exact List.nodup_ofFn.mpr hf

theorem support_outerPath :
    (B.outerPath f hf hs ht ha).val.support = List.ofFn f := by
  simp only [outerPath, Walk.support_copy, Walk.support_ofSupport]

theorem edges_outerPath :
    (B.outerPath f hf hs ht ha).val.edges =
      List.ofFn fun i : Fin k => s(f i.castSucc, f i.succ) := by
  rw [Walk.edges_eq_zipWith_support, support_outerPath]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_zipWith, List.getElem_tail, List.getElem_ofFn]
    rfl

end

def lowerPath : B.H.Path B.source B.target :=
  B.outerPath B.lower B.lower_injective B.lower_zero B.lower_last B.adj_lower

def upperPath : B.H.Path B.source B.target :=
  B.outerPath B.upper B.upper_injective B.upper_zero B.upper_last B.adj_upper

theorem support_lowerPath : B.lowerPath.val.support = List.ofFn B.lower :=
  B.support_outerPath _ _ _ _ _

theorem support_upperPath : B.upperPath.val.support = List.ofFn B.upper :=
  B.support_outerPath _ _ _ _ _

theorem mem_support_lowerPath_iff (z : B.Vertex) :
    z ∈ B.lowerPath.val.support ↔ z ∈ Set.range B.lower := by
  rw [support_lowerPath, List.mem_ofFn']

theorem mem_support_upperPath_iff (z : B.Vertex) :
    z ∈ B.upperPath.val.support ↔ z ∈ Set.range B.upper := by
  rw [support_upperPath, List.mem_ofFn']

theorem paths_cover (z : B.Vertex) :
    z ∈ B.lowerPath.val.support ∨ z ∈ B.upperPath.val.support := by
  rw [mem_support_lowerPath_iff, mem_support_upperPath_iff]
  exact B.vertices z

theorem reachable_source (z : B.Vertex) : B.H.Reachable B.source z := by
  rcases B.paths_cover z with hl | hu
  · exact Walk.reachable_of_mem_support B.lowerPath.val.start_mem_support hl
  · exact Walk.reachable_of_mem_support B.upperPath.val.start_mem_support hu

theorem connected : B.H.Connected :=
  B.H.connected_iff_exists_forall_reachable.mpr ⟨B.source, B.reachable_source⟩

theorem edges_lowerPath :
    B.lowerPath.val.edges = List.ofFn fun x : Fin B.L => s(B.lower x.castSucc, B.lower x.succ) :=
  B.edges_outerPath _ _ _ _ _

theorem edges_upperPath :
    B.upperPath.val.edges = List.ofFn fun y : Fin B.U => s(B.upper y.castSucc, B.upper y.succ) :=
  B.edges_outerPath _ _ _ _ _

theorem edges_lowerPath_runs :
    B.lowerPath.val.edges = (List.ofFn fun i => List.ofFn fun x : Fin (B.lowerSteps i) =>
      s(B.lower (index B.lowerSteps i x.castSucc), B.lower (index B.lowerSteps i x.succ))).flatten := by
  rw [edges_lowerPath, ofFn_steps B.lowerSteps]
  simp only [index_castSucc, index_succ]

theorem edges_upperPath_runs :
    B.upperPath.val.edges = (List.ofFn fun i => List.ofFn fun y : Fin (B.upperSteps i) =>
      s(B.upper (index B.upperSteps i y.castSucc), B.upper (index B.upperSteps i y.succ))).flatten := by
  rw [edges_upperPath, ofFn_steps B.upperSteps]
  simp only [index_castSucc, index_succ]

end BoundaryLists

end DelaunayDirect.SaturatedPrice
