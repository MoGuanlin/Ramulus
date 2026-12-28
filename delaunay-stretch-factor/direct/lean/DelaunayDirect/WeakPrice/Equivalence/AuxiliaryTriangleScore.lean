module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTriangleLabels
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryReadings
import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open SimpleGraph

variable {V : Type*} {p q : V} {S T : ℂ} {n N : ℕ}

structure DevelopedGraph (V : Type*) where
  graph : SimpleGraph V
  point : V → ℂ
  connected : graph.Connected

namespace DevelopedGraph

variable (G : DevelopedGraph V) {x y : V}

def edgeLength : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => dist (G.point x) (G.point y), fun _ _ => dist_comm _ _⟩

@[simp] theorem edgeLength_mk (x y : V) :
    G.edgeLength s(x, y) = dist (G.point x) (G.point y) := rfl

def walkLength (w : G.graph.Walk x y) : ℝ := (w.edges.map G.edgeLength).sum

def d_G (x y : V) : ℝ := sInf (Set.range fun w : G.graph.Walk x y => G.walkLength w)

def Admissible (h : V → ℝ) : Prop :=
  ∀ ⦃x y⦄, G.graph.Adj x y → |h x - h y| ≤ dist (G.point x) (G.point y)

theorem Admissible.le_walkLength {G : DevelopedGraph V} {h : V → ℝ}
    (hh : G.Admissible h) (w : G.graph.Walk x y) : |h x - h y| ≤ G.walkLength w := by
  induction w with
  | nil => simp [walkLength]
  | cons e _ ih => exact (abs_sub_le _ _ _).trans (add_le_add (hh e) ih)

theorem dist_le_walkLength (w : G.graph.Walk x y) :
    dist (G.point x) (G.point y) ≤ G.walkLength w := by
  have hh : G.Admissible (fun z => dist (G.point z) (G.point y)) :=
    fun _ _ _ => abs_dist_sub_le _ _ _
  simpa only [dist_self, sub_zero, abs_of_nonneg dist_nonneg] using hh.le_walkLength w

theorem d_G_le_walkLength (w : G.graph.Walk x y) : G.d_G x y ≤ G.walkLength w := by
  refine csInf_le ⟨dist (G.point x) (G.point y), ?_⟩ ⟨w, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact G.dist_le_walkLength v

theorem le_d_G_iff {a : ℝ} : a ≤ G.d_G x y ↔ ∀ w : G.graph.Walk x y, a ≤ G.walkLength w := by
  obtain ⟨w⟩ := G.connected x y
  refine ⟨fun h v => h.trans (G.d_G_le_walkLength v), fun h => le_csInf ⟨_, w, rfl⟩ ?_⟩
  rintro _ ⟨v, rfl⟩
  exact h v

theorem dist_le_d_G (x y : V) : dist (G.point x) (G.point y) ≤ G.d_G x y :=
  G.le_d_G_iff.mpr G.dist_le_walkLength

theorem d_G_nonneg (x y : V) : 0 ≤ G.d_G x y :=
  dist_nonneg.trans (G.dist_le_d_G x y)

@[simp] theorem d_G_self (x : V) : G.d_G x x = 0 :=
  le_antisymm (G.d_G_le_walkLength (.nil : G.graph.Walk x x)) (G.d_G_nonneg x x)

theorem d_G_eq_dist_of_adj (e : G.graph.Adj x y) :
    G.d_G x y = dist (G.point x) (G.point y) := by
  refine le_antisymm ?_ (G.dist_le_d_G x y)
  simpa [walkLength] using G.d_G_le_walkLength e.toWalk

theorem d_G_sub_le_of_adj (p : V) (e : G.graph.Adj x y) :
    G.d_G p y - G.d_G p x ≤ dist (G.point x) (G.point y) := by
  rw [sub_le_comm, G.le_d_G_iff]
  intro w
  rw [sub_le_iff_le_add]
  simpa [walkLength, Walk.edges_append] using G.d_G_le_walkLength (w.append e.toWalk)

theorem admissible_d_G (p : V) : G.Admissible (G.d_G p) := by
  intro x y e
  refine abs_sub_le_iff.mpr ⟨?_, G.d_G_sub_le_of_adj p e⟩
  rw [dist_comm]
  exact G.d_G_sub_le_of_adj p e.symm

def score (p q : V) : ℝ := G.d_G p q / dist (G.point p) (G.point q)

theorem score_eq_one_of_adj (hne : G.point p ≠ G.point q) (e : G.graph.Adj p q) :
    G.score p q = 1 := by
  rw [score, G.d_G_eq_dist_of_adj e, div_self (dist_pos.mpr hne).ne']

theorem score_le_auxiliarySupremum_of_adj (hne : G.point p ≠ G.point q) (e : G.graph.Adj p q)
    (hw : weakPrices.Nonempty) (M b : ℕ) : G.score p q ≤ auxiliarySupremum M b := by
  rw [G.score_eq_one_of_adj hne e]
  exact one_le_auxiliarySupremum (bddAbove_auxiliaryDistances hw M b)

end DevelopedGraph

namespace TrianglePath

structure InGraph (P : TrianglePath S T n) (G : DevelopedGraph V) (p q : V) where
  index : Fin (n + 1) → Fin 3 → V
  compatible : P.Compatible index
  point : ∀ i k, G.point (index i k) = (P.face i).points k
  edge : ∀ i k l, k ≠ l → G.graph.Adj (index i k) (index i l)
  start : index 0 P.start = p
  finish : index (Fin.last n) P.finish = q

namespace InGraph

variable {G : DevelopedGraph V}

section
variable {P : TrianglePath S T n} (I : P.InGraph G p q)
include I

theorem source : G.point p = S := by rw [← I.start, I.point, P.source]

theorem target : G.point q = T := by rw [← I.finish, I.point, P.target]

theorem edgeBounds {h : V → ℝ} (hh : G.Admissible h) :
    P.EdgeBounds (fun i k => h (I.index i k)) := by
  intro i k l hkl
  rw [abs_sub_comm, ← I.point, ← I.point]
  exact hh (I.edge i k l hkl)

theorem sideAdmissible {h : V → ℝ} (hh : G.Admissible h) :
    P.development.boundary.SideAdmissible P.development.develop
      (fun x => h (I.compatible.glue x) / dist S T) := by
  refine (sideAdmissible_iff_of_vertex ?_).mpr (I.edgeBounds hh)
  intro i k
  rw [I.compatible.glue_vertex]

theorem d_G_div_le_d_H (x y : P.development.boundary.Vertex) :
    G.d_G (I.compatible.glue x) (I.compatible.glue y) / dist S T ≤
      P.development.boundary.d_H P.development.develop x y := by
  have hd := (I.sideAdmissible (G.admissible_d_G (I.compatible.glue x))).le_d_H x y
  simpa only [G.d_G_self, zero_div, zero_sub, abs_neg, abs_div,
    abs_of_nonneg (G.d_G_nonneg _ _), abs_of_nonneg dist_nonneg] using hd

theorem d_G_div_le_terminalDistance :
    G.d_G p q / dist S T ≤ P.development.boundary.terminalDistance P.development.develop := by
  simpa only [I.compatible.glue_source, I.compatible.glue_target, I.start, I.finish,
    BoundaryLists.terminalDistance] using
    I.d_G_div_le_d_H P.development.boundary.source P.development.boundary.target

theorem score_le_terminalDistance :
    G.score p q ≤ P.development.boundary.terminalDistance P.development.develop := by
  rw [DevelopedGraph.score, I.source, I.target]
  exact I.d_G_div_le_terminalDistance

theorem score_le_auxiliarySupremum (hlegal : P.Legal) (hN : n + 3 ≤ N)
    (hw : weakPrices.Nonempty) (M : ℕ) :
    G.score p q ≤ auxiliarySupremum M ((6 * M + 1) * N) :=
  I.score_le_terminalDistance.trans
    (P.development.terminalDistance_le_auxiliarySupremum_of_size hlegal.weaklyLegal
      (P.boundary_size.trans_le hN) (bddAbove_auxiliaryDistances hw M _))

end

end InGraph

end TrianglePath

end DelaunayDirect.SaturatedPrice
