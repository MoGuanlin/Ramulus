module

public import DelaunayDirect.LowerGP.LiftGraph
import DelaunayDirect.LowerGP.CircleTriangulation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set

theorem inter_frontier_nonempty_of_preconnected {t C : Set Point} (ht : IsPreconnected t)
    (hin : (t ∩ C).Nonempty) (hout : ¬ t ⊆ C) : (t ∩ frontier C).Nonempty := by
  obtain ⟨x, hx, hi⟩ := hin
  obtain ⟨y, hy, ho⟩ := Set.not_subset.mp hout
  have cover : t ⊆ closure C ∪ closure Cᶜ := by
    rw [← closure_union, union_compl_self, closure_univ]
    exact subset_univ _
  rw [frontier_eq_closure_inter_closure]
  exact isPreconnected_closed_iff.mp ht _ _ isClosed_closure isClosed_closure cover
    ⟨x, hx, subset_closure hi⟩ ⟨y, hy, subset_closure ho⟩

namespace LiftMinimum

open EuclideanGeometry

variable {S : Finset Point} {G : Face S} {u v : S} {x : Point}

theorem Supported.exists_side_of_preconnected (H : Supported G) {t : Set Point}
    (ht : IsPreconnected t) (hoff : ∀ w : S, (w : Point) ∉ t)
    (hin : (t ∩ (G.map site).hull).Nonempty) (hout : ¬ t ⊆ (G.map site).hull) :
    ∃ F ∈ G.sides, ∃ x ∈ t, Sbtw ℝ (F.src : Point) x (F.dst : Point) := by
  obtain ⟨x, hx, hf⟩ := inter_frontier_nonempty_of_preconnected ht hin hout
  obtain ⟨F, hF, hs⟩ := Face.exists_side_of_mem_frontier H.clockwise hf
  exact ⟨F, hF, x, hx, mem_segment_iff_wbtw.mp hs,
    fun he => hoff F.src (he ▸ hx), fun he => hoff F.dst (he ▸ hx)⟩

theorem Supported.exists_crossing_side_of_not_adj (H : Supported G) (hc : Consecutive u v)
    (hn : ¬ (supportedGraph S).Adj u v)
    (hin : (openSegment ℝ (u : Point) (v : Point) ∩ (G.map site).hull).Nonempty) :
    ∃ F ∈ G.sides, ∃ x : Point, Sbtw ℝ (u : Point) x (v : Point) ∧
      Sbtw ℝ (F.src : Point) x (F.dst : Point) := by
  have hbtw {y : Point} (hy : y ∈ openSegment ℝ (u : Point) (v : Point)) :
      Sbtw ℝ (u : Point) y (v : Point) := by
    rw [sbtw_iff_mem_image_Ioo_and_ne, ← openSegment_eq_image_lineMap]
    exact ⟨hy, Subtype.val_injective.ne hc.1⟩
  have hout : ¬ openSegment ℝ (u : Point) (v : Point) ⊆ (G.map site).hull := by
    intro hsub
    have hcl := closure_minimal hsub (Face.isCompact_hull _).isClosed
    rw [closure_openSegment] at hcl
    exact hn (supportedGraph_adj_iff_exists_hull.mpr
      ⟨hc.1, G, H, hcl (left_mem_segment ..), hcl (right_mem_segment ..)⟩)
  obtain ⟨F, hf, y, hy, hs⟩ := H.exists_side_of_preconnected (convex_openSegment ..).isPreconnected
    (fun w hw => hc.2 w (hbtw hw)) hin hout
  exact ⟨F, hf, y, hbtw hy, hs⟩

theorem exists_crossing_of_not_adj (hS : GeneralPosition S) (hcard : 3 ≤ S.card)
    (hc : Consecutive u v) (hn : ¬ (supportedGraph S).Adj u v) :
    ∃ p q : S, (supportedGraph S).Adj p q ∧ s(u, v) ≠ s(p, q) ∧
      ∃ x : Point, Sbtw ℝ (u : Point) x (v : Point) ∧ Sbtw ℝ (p : Point) x (q : Point) := by
  have hm : midpoint ℝ (u : Point) (v : Point) ∈ convexHull ℝ (S : Set Point) :=
    segment_subset_convexHull u.property v.property (midpoint_mem_segment ..)
  obtain ⟨G, H, hg⟩ := (mem_convexHull_iff_exists_supported hS hcard).mp hm
  obtain ⟨F, hf, hcross⟩ := H.exists_crossing_side_of_not_adj hc hn
    ⟨_, midpoint_mem_openSegment .., hg⟩
  have he := (H.of_mem_sides hf).adj
  exact ⟨F.src, F.dst, he, fun e => hn (((supportedGraph S).adj_congr_of_sym2 e).mpr he), hcross⟩

theorem supportedGraph_maximal (hS : GeneralPosition S) (hcard : 3 ≤ S.card)
    (hc : Consecutive u v) (hcomp : Compatible (supportedGraph S) u v) :
    (supportedGraph S).Adj u v := by
  by_contra hn
  obtain ⟨_, _, hpq, hne, _, hx, hy⟩ := exists_crossing_of_not_adj hS hcard hc hn
  exact hne (hcomp hpq hx hy)

def legalDelaunay (hS : GeneralPosition S) (hcard : 3 ≤ S.card) : LegalDelaunay S where
  card_ge := le_trans (by decide : 2 ≤ 3) hcard
  graph := supportedGraph S
  clear := fun _ _ => supportedGraph_clear
  noncrossing := fun _ _ => supportedGraph_noncrossing
  maximal := fun _ _ => supportedGraph_maximal hS hcard
  empty_circle := fun _ _ => supportedGraph_emptyCircle

@[simp] theorem legalDelaunay_graph (hS : GeneralPosition S) (hcard : 3 ≤ S.card) :
    (legalDelaunay hS hcard).graph = supportedGraph S := rfl

theorem supportedGraph_le_legal_graph (D : LegalDelaunay S) : supportedGraph S ≤ D.graph := by
  intro u v huv
  refine D.maximal (supportedGraph_clear huv) ?_
  intro p q hpq y hx hy
  obtain ⟨_, hp, hq, hc⟩ := D.empty_circle hpq
  exact (compatible_of_emptyCircle hc hp hq huv hy hx).symm

theorem legal_graph_eq_supportedGraph (hS : GeneralPosition S) (hcard : 3 ≤ S.card)
    (D : LegalDelaunay S) : D.graph = supportedGraph S :=
  le_antisymm (legal_graph_le_supportedGraph hS hcard D) (supportedGraph_le_legal_graph D)

theorem Supported.mem_hull_iff_of_legal_adj (H : Supported G) {D : LegalDelaunay S}
    (huv : D.graph.Adj u v) (hx : Sbtw ℝ (u : Point) x (v : Point)) :
    x ∈ (G.map site).hull ↔ u ∈ corners G ∧ v ∈ corners G := by
  obtain ⟨_, hu, hv, hc⟩ := D.empty_circle huv
  exact H.mem_hull_iff_of_sbtw hc hu hv hx

theorem legal_eq_legalDelaunay (hS : GeneralPosition S) (hcard : 3 ≤ S.card)
    (D : LegalDelaunay S) : D = legalDelaunay hS hcard := by
  have he := legal_graph_eq_supportedGraph hS hcard D
  cases D
  simpa only [legalDelaunay, LegalDelaunay.mk.injEq] using he

abbrev uniqueLegalDelaunay (hS : GeneralPosition S) (hcard : 3 ≤ S.card) :
    Unique (LegalDelaunay S) where
  default := legalDelaunay hS hcard
  uniq := legal_eq_legalDelaunay hS hcard

end LiftMinimum

end DelaunayDirect.LowerGP
