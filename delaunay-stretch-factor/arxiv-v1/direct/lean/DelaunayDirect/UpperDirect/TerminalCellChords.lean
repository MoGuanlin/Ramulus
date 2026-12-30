module

public import DelaunayDirect.UpperDirect.TerminalIncidentCircle
public import Mathlib.Analysis.Convex.Exposed

@[expose] public section

noncomputable section

namespace DelaunayDirect

open EuclideanGeometry Set

variable {S : Finset Point} {c d : Sphere Point}

namespace TerminalRefinement

def cellHull (S : Finset Point) (c : Sphere Point) : Set Point :=
  convexHull ℝ ((S : Set Point) ∩ (c : Set Point))

theorem cellHull_subset_closedBall (S : Finset Point) (c : Sphere Point) :
    cellHull S c ⊆ Metric.closedBall c.center c.radius :=
  convexHull_min (fun _ hp => Metric.mem_closedBall.mpr (mem_sphere.mp hp.2).le)
    (convex_closedBall _ _)

theorem mem_chord_line_iff {X Q Z : Point} (hx : X ∈ c) (hq : Q ∈ c) (hz : Z ∈ c)
    (hne : X ≠ Q) : Z ∈ line[ℝ, X, Q] ↔ Z = X ∨ Z = Q := by
  constructor
  · intro h
    by_contra! hne'
    exact affineIndependent_iff_not_collinear_set.mp
      (c.cospherical.affineIndependent_of_mem_of_ne hz hx hq hne'.1 hne'.2 hne)
      (collinear_insert_of_mem_affineSpan_pair h)
  · rintro (rfl | rfl)
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _

theorem chord_intersection_of_sOppSide {X Q A B : Point} (hx : X ∈ c) (hq : Q ∈ c)
    (ha : A ∈ c) (hb : B ∈ c) (hne : X ≠ Q) (hop : line[ℝ, X, Q].SOppSide A B) :
    ∃ Y : Point, Sbtw ℝ X Y Q ∧ Sbtw ℝ A Y B := by
  obtain ⟨Y, hy, hab⟩ := hop.exists_sbtw
  have hlt := c.dist_center_lt_radius_of_sbtw ha hb hab
  rw [dist_comm] at hlt
  refine ⟨Y, sbtw_of_collinear_of_dist_center_lt_radius ?_ hx hlt hq hne, hab⟩
  rw [insert_comm]
  exact collinear_insert_of_mem_affineSpan_pair hy

end TerminalRefinement

open TerminalRefinement

variable {X Q A B : S} {Y : Point}

namespace EmptyCircle

theorem mem_cellHull_iff (hc : EmptyCircle S c) (Z : S) :
    (Z : Point) ∈ cellHull S c ↔ (Z : Point) ∈ c := by
  refine ⟨fun hz => mem_sphere.mpr (le_antisymm ?_ (hc Z)),
    fun hz => subset_convexHull ℝ _ ⟨Z.property, hz⟩⟩
  exact Metric.mem_closedBall.mp (cellHull_subset_closedBall S c hz)

end EmptyCircle

theorem LegalDelaunay.mem_of_edge_inter_chord (D : LegalDelaunay S) (hc : EmptyCircle S c)
    (hx : (X : Point) ∈ c) (hq : (Q : Point) ∈ c) (e : D.graph.Adj A B)
    (hxy : Sbtw ℝ (X : Point) Y (Q : Point)) (hab : Sbtw ℝ (A : Point) Y (B : Point)) :
    (A : Point) ∈ c ∧ (B : Point) ∈ c := by
  obtain ⟨d, ha, hb, hd⟩ := D.empty_circle e
  exact hc.mem_of_chord_intersection hd hx hq ha hb hxy hab

namespace TerminalRefinement.Crossing

variable {D : LegalDelaunay S} {t : ℝ}

theorem mem_of_chord (cut : Crossing D X Q A B t) (hc : EmptyCircle S c)
    (hx : (X : Point) ∈ c) (hq : (Q : Point) ∈ c) :
    (A : Point) ∈ c ∧ (B : Point) ∈ c :=
  D.mem_of_edge_inter_chord hc hx hq cut.edge cut.onQuery cut.onEdge

end TerminalRefinement.Crossing

namespace LegalDelaunay

variable (D : LegalDelaunay S)

theorem exists_crossing_of_missing_chord (hc : EmptyCircle S c) (hx : (X : Point) ∈ c)
    (hq : (Q : Point) ∈ c) (hXQ : X ≠ Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ (t : ℝ) (A B : S), Crossing D X Q A B t ∧ (A : Point) ∈ c ∧ (B : Point) ∈ c ∧
      IsLeast (crossingFractions D X Q) t := by
  obtain ⟨t, A, B, cut, hmin, _⟩ := exists_first_crossing (hc.consecutive hXQ hx hq) hne
  obtain ⟨ha, hb⟩ := cut.mem_of_chord hc hx hq
  exact ⟨t, A, B, cut, ha, hb, hmin⟩

theorem not_adj_chord_iff (hc : EmptyCircle S c) (hx : (X : Point) ∈ c)
    (hq : (Q : Point) ∈ c) (hXQ : X ≠ Q) :
    ¬ D.graph.Adj X Q ↔ ∃ A B : S, D.graph.Adj A B ∧ (A : Point) ∈ c ∧ (B : Point) ∈ c ∧
      line[ℝ, (X : Point), (Q : Point)].SOppSide (A : Point) (B : Point) := by
  constructor
  · intro hne
    obtain ⟨_, A, B, cut, ha, hb, _⟩ := D.exists_crossing_of_missing_chord hc hx hq hXQ hne
    exact ⟨A, B, cut.edge, ha, hb, (cut.transverse (hc.consecutive hXQ hx hq) hne).2⟩
  · rintro ⟨A, B, e, ha, hb, hop⟩ edge
    obtain ⟨_, hy, hz⟩ := chord_intersection_of_sOppSide hx hq ha hb
      (Subtype.coe_ne_coe.mpr hXQ) hop
    apply hop.left_notMem
    rcases Sym2.eq_iff.mp (D.noncrossing edge e hy hz) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _

theorem adj_of_cell_side (hc : EmptyCircle S c) (hx : (X : Point) ∈ c)
    (hq : (Q : Point) ∈ c) (hXQ : X ≠ Q) {P : Point}
    (hs : ∀ Z : S, (Z : Point) ∈ c → Z ≠ X → Z ≠ Q →
      line[ℝ, (X : Point), (Q : Point)].SSameSide (Z : Point) P) :
    D.graph.Adj X Q := by
  by_contra hne
  obtain ⟨A, B, _, ha, hb, hop⟩ := (D.not_adj_chord_iff hc hx hq hXQ).mp hne
  have h (Z : S) (hz : (Z : Point) ∈ c)
      (ho : (Z : Point) ∉ line[ℝ, (X : Point), (Q : Point)]) :
      line[ℝ, (X : Point), (Q : Point)].SSameSide (Z : Point) P := by
    rw [mem_chord_line_iff hx hq hz (Subtype.coe_ne_coe.mpr hXQ), not_or] at ho
    exact hs Z hz (Subtype.coe_ne_coe.mp ho.1) (Subtype.coe_ne_coe.mp ho.2)
  exact hop.not_sSameSide ((h A ha hop.left_notMem).trans (h B hb hop.right_notMem).symm)

end LegalDelaunay

end DelaunayDirect
