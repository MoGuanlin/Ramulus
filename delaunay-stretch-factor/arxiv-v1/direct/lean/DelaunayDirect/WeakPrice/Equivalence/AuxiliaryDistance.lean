module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryGraph
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Topology.Order.Lattice

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.BoundaryLists

open RunGluing SimpleGraph
open scoped Topology

variable {n : ℕ} (B : BoundaryLists n) (p : B.Vertex → ℂ) {x y z : B.Vertex}

def edgeLength : Sym2 B.Vertex → ℝ :=
  Sym2.lift ⟨fun x y => dist (p x) (p y), fun _ _ => dist_comm _ _⟩

@[simp] theorem edgeLength_mk (x y : B.Vertex) :
    B.edgeLength p s(x, y) = dist (p x) (p y) := rfl

theorem edgeLength_nonneg (e : Sym2 B.Vertex) : 0 ≤ B.edgeLength p e :=
  Sym2.inductionOn e fun a b => (dist_nonneg : 0 ≤ dist (p a) (p b))

def walkLength (w : B.H.Walk x y) : ℝ := (w.edges.map (B.edgeLength p)).sum

@[simp] theorem walkLength_nil (x : B.Vertex) :
    B.walkLength p (.nil : B.H.Walk x x) = 0 := rfl

@[simp] theorem walkLength_cons (e : B.H.Adj x y) (w : B.H.Walk y z) :
    B.walkLength p (w.cons e) = dist (p x) (p y) + B.walkLength p w := rfl

@[simp] theorem walkLength_append (w : B.H.Walk x y) (v : B.H.Walk y z) :
    B.walkLength p (w.append v) = B.walkLength p w + B.walkLength p v := by
  simp [walkLength, Walk.edges_append]

@[simp] theorem walkLength_reverse (w : B.H.Walk x y) :
    B.walkLength p w.reverse = B.walkLength p w := by
  simp [walkLength, Walk.edges_reverse]

theorem walkLength_bypass_le (w : B.H.Walk x y) :
    B.walkLength p w.bypass ≤ B.walkLength p w := by
  apply (w.edges_bypass_sublist_edges.map (B.edgeLength p)).sum_le_sum
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact B.edgeLength_nonneg p e

theorem dist_le_walkLength (w : B.H.Walk x y) : dist (p x) (p y) ≤ B.walkLength p w := by
  induction w with
  | nil => simp
  | cons _ _ ih => exact (dist_triangle _ _ _).trans (add_le_add le_rfl ih)

def d_H (x y : B.Vertex) : ℝ :=
  sInf (Set.range fun w : B.H.Walk x y => B.walkLength p w)

theorem d_H_le_walkLength (w : B.H.Walk x y) : B.d_H p x y ≤ B.walkLength p w := by
  refine csInf_le ⟨dist (p x) (p y), ?_⟩ ⟨w, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact B.dist_le_walkLength p v

theorem paths_nonempty (x y : B.Vertex) :
    (Finset.univ : Finset (B.H.Path x y)).Nonempty := by
  obtain ⟨w⟩ := B.connected x y
  exact ⟨w.toPath, Finset.mem_univ _⟩

theorem d_H_eq_inf' (x y : B.Vertex) :
    B.d_H p x y = Finset.univ.inf' (B.paths_nonempty x y)
      (fun w => B.walkLength p w.val) := by
  obtain ⟨w⟩ := B.connected x y
  refine le_antisymm (Finset.le_inf' _ _ fun v _ => B.d_H_le_walkLength p v.val)
    (le_csInf ⟨_, w, rfl⟩ ?_)
  rintro _ ⟨v, rfl⟩
  exact Finset.inf'_le_of_le _ (Finset.mem_univ v.toPath) (B.walkLength_bypass_le p v)

theorem exists_shortest_path (x y : B.Vertex) :
    ∃ w : B.H.Path x y, B.walkLength p w.val = B.d_H p x y := by
  rw [d_H_eq_inf']
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_inf' (B.paths_nonempty x y)
    (fun w => B.walkLength p w.val)
  exact ⟨w, hw.symm⟩

theorem continuous_walkLength (w : B.H.Walk x y) :
    Continuous (fun q => B.walkLength q w) := by
  induction w with
  | nil => exact continuous_const
  | @cons a b c e v ih =>
    simp only [walkLength_cons]
    exact ((continuous_apply a).dist (continuous_apply b)).add ih

theorem continuous_d_H (x y : B.Vertex) : Continuous (fun q => B.d_H q x y) := by
  simp_rw [d_H_eq_inf']
  exact Continuous.finset_inf'_apply (B.paths_nonempty x y)
    (f := fun (w : B.H.Path x y) q => B.walkLength q w.val)
    fun w _ => B.continuous_walkLength w.val

theorem tendsto_d_H {ι : Type*} {l : Filter ι} {q : ι → B.Vertex → ℂ}
    (hq : ∀ v, Filter.Tendsto (fun i => q i v) l (𝓝 (p v))) (x y : B.Vertex) :
    Filter.Tendsto (fun i => B.d_H (q i) x y) l (𝓝 (B.d_H p x y)) :=
  ((B.continuous_d_H x y).tendsto p).comp (tendsto_pi_nhds.mpr hq)

def SideAdmissible (h : B.Vertex → ℝ) : Prop :=
  ∀ ⦃x y⦄, B.H.Adj x y → |h x - h y| ≤ dist (p x) (p y)

section
variable {B p} {h : B.Vertex → ℝ}

theorem SideAdmissible.le_walkLength (hh : B.SideAdmissible p h) (w : B.H.Walk x y) :
    |h x - h y| ≤ B.walkLength p w := by
  induction w with
  | nil => simp
  | cons e _ ih => exact (abs_sub_le _ _ _).trans (add_le_add (hh e) ih)

theorem SideAdmissible.le_d_H (hh : B.SideAdmissible p h) (x y : B.Vertex) :
    |h x - h y| ≤ B.d_H p x y := by
  obtain ⟨w, hw⟩ := B.exists_shortest_path p x y
  exact (hh.le_walkLength w.val).trans_eq hw

theorem SideAdmissible.eq_of_d_H_eq_zero (hh : B.SideAdmissible p h)
    (hxy : B.d_H p x y = 0) : h x = h y := by
  simpa only [hxy, abs_nonpos_iff, sub_eq_zero] using hh.le_d_H x y

end

theorem dist_le_d_H (x y : B.Vertex) : dist (p x) (p y) ≤ B.d_H p x y := by
  obtain ⟨w, hw⟩ := B.exists_shortest_path p x y
  exact (B.dist_le_walkLength p w.val).trans_eq hw

theorem d_H_nonneg (x y : B.Vertex) : 0 ≤ B.d_H p x y :=
  dist_nonneg.trans (B.dist_le_d_H p x y)

@[simp] theorem d_H_self (x : B.Vertex) : B.d_H p x x = 0 :=
  le_antisymm (B.d_H_le_walkLength p (.nil : B.H.Walk x x)) (B.d_H_nonneg p x x)

theorem d_H_eq_dist_of_adj (e : B.H.Adj x y) : B.d_H p x y = dist (p x) (p y) := by
  refine le_antisymm ?_ (B.dist_le_d_H p x y)
  simpa [Adj.toWalk] using B.d_H_le_walkLength p e.toWalk

theorem d_H_eq_zero_iff_of_adj (e : B.H.Adj x y) : B.d_H p x y = 0 ↔ p x = p y := by
  rw [d_H_eq_dist_of_adj _ _ e, dist_eq_zero]

theorem d_H_comm (x y : B.Vertex) : B.d_H p x y = B.d_H p y x := by
  have h (a b : B.Vertex) : B.d_H p a b ≤ B.d_H p b a := by
    obtain ⟨w, hw⟩ := B.exists_shortest_path p b a
    simpa only [walkLength_reverse, hw] using B.d_H_le_walkLength p w.val.reverse
  exact le_antisymm (h x y) (h y x)

theorem d_H_triangle (x y z : B.Vertex) :
    B.d_H p x z ≤ B.d_H p x y + B.d_H p y z := by
  obtain ⟨w, hw⟩ := B.exists_shortest_path p x y
  obtain ⟨v, hv⟩ := B.exists_shortest_path p y z
  simpa only [walkLength_append, hw, hv] using B.d_H_le_walkLength p (w.val.append v.val)

theorem admissible_d_H (a : B.Vertex) : B.SideAdmissible p (B.d_H p a) := by
  intro x y e
  rw [← B.d_H_eq_dist_of_adj p e, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨?_, B.d_H_triangle p a x y⟩
  rw [B.d_H_comm p x y]
  exact B.d_H_triangle p a y x

theorem d_H_le_iff_labels (x y : B.Vertex) (b : ℝ) :
    B.d_H p x y ≤ b ↔ ∀ h, B.SideAdmissible p h → |h x - h y| ≤ b := by
  refine ⟨fun hb _ hh => (hh.le_d_H x y).trans hb, fun h => ?_⟩
  simpa [abs_of_nonneg (B.d_H_nonneg p x y)] using h _ (B.admissible_d_H p x)

def sourceLabel : B.Vertex → ℝ := B.d_H p B.source

def terminalDistance : ℝ := B.d_H p B.source B.target

theorem sourceLabel_admissible : B.SideAdmissible p (B.sourceLabel p) :=
  B.admissible_d_H p B.source

@[simp] theorem sourceLabel_source : B.sourceLabel p B.source = 0 := B.d_H_self p _

@[simp] theorem sourceLabel_target : B.sourceLabel p B.target = B.terminalDistance p := rfl

theorem terminalDistance_isGreatest :
    IsGreatest {d | ∃ h, B.SideAdmissible p h ∧ h B.source = 0 ∧ h B.target = d}
      (B.terminalDistance p) := by
  refine ⟨⟨B.sourceLabel p, B.sourceLabel_admissible p, B.sourceLabel_source p, rfl⟩, ?_⟩
  rintro _ ⟨h, hh, hs, rfl⟩
  simpa only [terminalDistance, hs, sub_zero] using
    (abs_sub_le_iff.mp (hh.le_d_H B.source B.target)).2

def lowerRunLength (i : Fin (n + 1)) : ℝ :=
  ∑ x : Fin (B.lowerSteps i), dist (p (B.lower (index B.lowerSteps i x.castSucc)))
    (p (B.lower (index B.lowerSteps i x.succ)))

def upperRunLength (i : Fin (n + 1)) : ℝ :=
  ∑ y : Fin (B.upperSteps i), dist (p (B.upper (index B.upperSteps i y.castSucc)))
    (p (B.upper (index B.upperSteps i y.succ)))

theorem walkLength_lowerPath :
    B.walkLength p B.lowerPath.val = ∑ i, B.lowerRunLength p i := by
  simp only [walkLength, edges_lowerPath_runs, List.map_flatten, List.sum_flatten,
    List.map_ofFn, Function.comp_def, Fin.sum_ofFn, edgeLength_mk, lowerRunLength]

theorem walkLength_upperPath :
    B.walkLength p B.upperPath.val = ∑ i, B.upperRunLength p i := by
  simp only [walkLength, edges_upperPath_runs, List.map_flatten, List.sum_flatten,
    List.map_ofFn, Function.comp_def, Fin.sum_ofFn, edgeLength_mk, upperRunLength]

private theorem sum_differences {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm _ (f 0),
    add_comm (f (Fin.last k)), ← Fin.sum_univ_succ f, ← Fin.sum_univ_castSucc f]

section
variable {B p} {h : B.Vertex → ℝ}

theorem SideAdmissible.sub_le_sum (hh : B.SideAdmissible p h) {k : ℕ}
    (v : Fin (k + 1) → B.Vertex) (hv : ∀ i : Fin k, B.H.Adj (v i.castSucc) (v i.succ)) :
    h (v (Fin.last k)) - h (v 0) ≤ ∑ i : Fin k, dist (p (v i.castSucc)) (p (v i.succ)) := by
  refine (sum_differences (fun i => h (v i))).symm.trans_le (Finset.sum_le_sum ?_)
  exact fun i _ => (abs_sub_le_iff.mp (hh (hv i))).2

theorem SideAdmissible.sub_le_lowerRunLength (hh : B.SideAdmissible p h) (i : Fin (n + 1)) :
    h (B.lowerCut i.succ) - h (B.lowerCut i.castSucc) ≤ B.lowerRunLength p i := by
  simpa only [index_last, index_zero, lowerCut, lowerRunLength] using
    hh.sub_le_sum (fun x => B.lower (index B.lowerSteps i x)) (B.adj_lower_run i)

theorem SideAdmissible.sub_le_upperRunLength (hh : B.SideAdmissible p h) (i : Fin (n + 1)) :
    h (B.upperCut i.succ) - h (B.upperCut i.castSucc) ≤ B.upperRunLength p i := by
  simpa only [index_last, index_zero, upperCut, upperRunLength] using
    hh.sub_le_sum (fun y => B.upper (index B.upperSteps i y)) (B.adj_upper_run i)

end

private theorem sum_eq_iff {k : ℕ} (f : Fin (k + 1) → ℝ) (L : Fin k → ℝ)
    (h : ∀ i, f i.succ - f i.castSucc ≤ L i) :
    ∑ i, L i = f (Fin.last k) - f 0 ↔ ∀ i, f i.succ - f i.castSucc = L i := by
  rw [eq_comm, ← sum_differences f, Finset.sum_eq_sum_iff_of_le (fun i _ => h i)]
  simp

theorem lowerPath_shortest_iff :
    B.walkLength p B.lowerPath.val = B.terminalDistance p ↔
      ∀ i, B.sourceLabel p (B.lowerCut i.succ) - B.sourceLabel p (B.lowerCut i.castSucc) =
        B.lowerRunLength p i := by
  rw [walkLength_lowerPath]
  simpa only [lowerCut_last, lowerCut_zero, sourceLabel_target, sourceLabel_source, sub_zero]
    using sum_eq_iff (fun a => B.sourceLabel p (B.lowerCut a)) (B.lowerRunLength p)
      (B.sourceLabel_admissible p).sub_le_lowerRunLength

theorem upperPath_shortest_iff :
    B.walkLength p B.upperPath.val = B.terminalDistance p ↔
      ∀ i, B.sourceLabel p (B.upperCut i.succ) - B.sourceLabel p (B.upperCut i.castSucc) =
        B.upperRunLength p i := by
  rw [walkLength_upperPath]
  simpa only [upperCut_last, upperCut_zero, sourceLabel_target, sourceLabel_source, sub_zero]
    using sum_eq_iff (fun a => B.sourceLabel p (B.upperCut a)) (B.upperRunLength p)
      (B.sourceLabel_admissible p).sub_le_upperRunLength

end DelaunayDirect.SaturatedPrice.BoundaryLists
