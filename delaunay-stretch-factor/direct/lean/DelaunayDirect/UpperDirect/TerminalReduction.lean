module

public import DelaunayDirect.UpperDirect.TerminalTriangle
import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

noncomputable section

namespace DelaunayDirect

variable {S : Finset Point} {U : ℝ}

theorem Consecutive.induction {F : S → S → Prop}
    (base : ∀ x y, Consecutive x y → F x y)
    (split : ∀ x z y : S, Sbtw ℝ (x : Point) (z : Point) (y : Point) →
      F x z → F z y → F x y) {p q : S} (hpq : p ≠ q) : F p q := by
  have wf := Finite.wellFounded_of_trans_of_irrefl
    (InvImage (· < ·) (fun t : S × S => dist t.1 t.2))
  refine wf.induction (C := fun t => t.1 ≠ t.2 → F t.1 t.2) (p, q) ?_ hpq
  rintro ⟨x, y⟩ ih hxy
  by_cases h : ∃ z : S, Sbtw ℝ (x : Point) (z : Point) (y : Point)
  · obtain ⟨z, hz⟩ := h
    have hxz : x ≠ z := Subtype.coe_ne_coe.mp hz.left_ne
    have hzy : z ≠ y := Subtype.coe_ne_coe.mp hz.ne_right
    have hd : dist x z + dist z y = dist x y := hz.wbtw.dist_add_dist
    have hl := (lt_add_of_pos_right _ (dist_pos.mpr hzy)).trans_eq hd
    have hr := (lt_add_of_pos_left _ (dist_pos.mpr hxz)).trans_eq hd
    exact split x z y hz (ih (x, z) hl hxz) (ih (z, y) hr hzy)
  · exact base x y ⟨hxy, not_exists.mp h⟩

namespace LegalDelaunay

variable (D : LegalDelaunay S)

theorem d_D_lt_of_consecutive
    (h : ∀ x y : S, Consecutive x y → d_D D x y < U * dist x y)
    {p q : S} (hpq : p ≠ q) : d_D D p q < U * dist p q := by
  refine Consecutive.induction (F := fun x y => d_D D x y < U * dist x y) h ?_ hpq
  intro x z y hz hl hr
  have hd : dist x z + dist z y = dist x y := hz.wbtw.dist_add_dist
  rw [← hd, mul_add]
  exact (d_D_triangle D x z y).trans_lt (add_lt_add hl hr)

theorem d_D_lt_iff_consecutive_nonedge (hU : 1 < U) :
    (∀ p q : S, p ≠ q → d_D D p q < U * dist p q) ↔
      ∀ x y : S, Consecutive x y → ¬ D.graph.Adj x y → d_D D x y < U * dist x y := by
  refine ⟨fun h x y hxy _ => h x y hxy.1, fun h _ _ hpq => D.d_D_lt_of_consecutive ?_ hpq⟩
  intro x y hxy
  by_cases e : D.graph.Adj x y
  · rw [d_D_eq_dist_of_adj e]
    exact lt_mul_of_one_lt_left (dist_pos.mpr hxy.1) hU
  · exact h x y hxy e

theorem d_D_le_of_consecutive
    (h : ∀ x y : S, Consecutive x y → d_D D x y ≤ U * dist x y)
    (p q : S) : d_D D p q ≤ U * dist p q := by
  by_cases hpq : p = q
  · simp [hpq]
  refine Consecutive.induction (F := fun x y => d_D D x y ≤ U * dist x y) h ?_ hpq
  intro x z y hz hl hr
  have hd : dist x z + dist z y = dist x y := hz.wbtw.dist_add_dist
  rw [← hd, mul_add]
  exact (d_D_triangle D x z y).trans (add_le_add hl hr)

theorem exists_max_stretch :
    ∃ x y : S, Consecutive x y ∧
      ∀ p q : S, p ≠ q → d_D D p q / dist p q ≤ d_D D x y / dist x y := by
  let T := {t : S × S // Consecutive t.1 t.2}
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp
    (show 1 < Fintype.card S by rw [Fintype.card_coe]; exact D.card_ge)
  have : Nonempty T := Consecutive.induction (F := fun _ _ => Nonempty T)
    (fun x y h => ⟨⟨(x, y), h⟩⟩) (fun _ _ _ _ hl _ => hl) hab
  obtain ⟨⟨⟨x, y⟩, hxy⟩, hmax⟩ :=
    Finite.exists_max (fun t : T => d_D D t.val.1 t.val.2 / dist t.val.1 t.val.2)
  refine ⟨x, y, hxy, fun p q hpq => (div_le_iff₀ (dist_pos.mpr hpq)).mpr
    (D.d_D_le_of_consecutive ?_ p q)⟩
  exact fun u v huv => (div_le_iff₀ (dist_pos.mpr huv.1)).mp (hmax ⟨(u, v), huv⟩)

theorem exists_stretch_gap (hlt : ∀ p q : S, p ≠ q → d_D D p q < U * dist p q) :
    ∃ ε > 0, ∀ p q : S, p ≠ q → d_D D p q / dist p q ≤ U - ε := by
  obtain ⟨x, y, hxy, hmax⟩ := D.exists_max_stretch
  have hr := (div_lt_iff₀ (dist_pos.mpr hxy.1)).mpr (hlt x y hxy.1)
  exact ⟨_, sub_pos.mpr hr, by rw [sub_sub_cancel]; exact hmax⟩

theorem not_collinear_of_triangle {X A B : S}
    (eXA : D.graph.Adj X A) (eAB : D.graph.Adj A B) (eXB : D.graph.Adj X B) :
    ¬ Collinear ℝ ({↑X, ↑A, ↑B} : Set Point) := by
  have hXA := Subtype.coe_ne_coe.mpr eXA.ne
  have hAB := Subtype.coe_ne_coe.mpr eAB.ne
  have hXB := Subtype.coe_ne_coe.mpr eXB.ne
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact (D.clear eXB).2 A ⟨h, hXA.symm, hAB⟩
  · exact (D.clear eXA).2 B ⟨h.symm, hXB.symm, hAB.symm⟩
  · exact (D.clear eAB).2 X ⟨h.symm, hXA, hXB⟩

end LegalDelaunay

namespace TerminalRefinement

structure FirstExit (D : LegalDelaunay S) (X Q : S) where
  A : S
  B : S
  Y : Point
  edgeXA : D.graph.Adj X A
  edgeAB : D.graph.Adj A B
  edgeXB : D.graph.Adj X B
  onSide : Y ∈ segment ℝ (A : Point) (B : Point)
  between : Wbtw ℝ (X : Point) Y (Q : Point)

variable {D : LegalDelaunay S} {X Q : S} {P : ℝ} {R : SideReading}

theorem FirstExit.gain_pos (e : FirstExit D X Q) : 0 < triangleGain X e.A e.B :=
  triangleGain_pos (D.not_collinear_of_triangle e.edgeXA e.edgeAB e.edgeXB)

def FirstExit.RemainingEstimate (e : FirstExit D X Q) (P : ℝ) (R : SideReading)
    (h : S → ℝ) : Prop :=
  h Q - exitAt R (X : Point) e.A e.B e.Y (h e.A) (h e.B) ≤ P * dist (Q : Point) e.Y

def FirstExitEstimates (D : LegalDelaunay S) (P : ℝ) (R : SideReading) : Prop :=
  ∀ X Q : S, Consecutive X Q → ¬ D.graph.Adj X Q →
    ∃ e : FirstExit D X Q, e.RemainingEstimate P R (d_D D X)

namespace PentagonComparison

variable (hc : PentagonComparison P R) (he : EndpointExact R)
include hc he

theorem terminal_comparison_with_gain (e : FirstExit D X Q) {h : S → ℝ}
    (hh : Admissible D h) (hrest : e.RemainingEstimate P R h) :
    h Q - h X + triangleGain X e.A e.B ≤ P * dist X Q := by
  have hfirst := hc.triangle_comparison_with_gain he
    (D.not_collinear_of_triangle e.edgeXA e.edgeAB e.edgeXB)
    ((abs_sub_comm _ _).trans_le (hh e.edgeXA))
    ((abs_sub_comm _ _).trans_le (hh e.edgeAB))
    ((abs_sub_comm _ _).trans_le (hh e.edgeXB)) e.onSide
  unfold FirstExit.RemainingEstimate at hrest
  have hsum := add_le_add hrest hfirst
  rw [← add_assoc, sub_add_sub_cancel, ← mul_add, e.between.symm.dist_add_dist,
    dist_comm (Q : Point) (X : Point)] at hsum
  exact hsum

theorem d_D_add_triangleGain_le (e : FirstExit D X Q)
    (hrest : e.RemainingEstimate P R (d_D D X)) :
    d_D D X Q + triangleGain X e.A e.B ≤ P * dist X Q := by
  simpa only [d_D_self, sub_zero] using
    hc.terminal_comparison_with_gain he e (admissible_d_D D X) hrest

end PentagonComparison

end TerminalRefinement

end DelaunayDirect
