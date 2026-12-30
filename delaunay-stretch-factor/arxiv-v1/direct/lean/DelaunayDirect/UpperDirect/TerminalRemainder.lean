module

public import DelaunayDirect.UpperDirect.TerminalReduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

def AngularMonotone (R : SideReading) : Prop :=
  ∀ ⦃L a b z : ℝ⦄, 0 < L → |b - a| ≤ L → z ∈ Icc 0 1 →
    MonotoneOn (fun φ => R L a b φ z) (Ioo 0 π)

def OrientationIndependent (R : SideReading) : Prop :=
  ∀ ⦃L a b φ z : ℝ⦄, 0 < L → |b - a| ≤ L → φ ∈ Ioo 0 π → z ∈ Icc 0 1 →
    R L b a φ (1 - z) = R L a b φ z

def TriangleComparison (P : ℝ) (R : SideReading) : Prop :=
  ∀ ⦃A B C : Point⦄, ¬ Collinear ℝ ({A, B, C} : Set Point) →
    ∀ ⦃a b c : ℝ⦄, |b - a| ≤ dist A B → |c - b| ≤ dist B C → |c - a| ≤ dist A C →
    ∀ ⦃Y Z : Point⦄, Y ∈ segment ℝ A B → Z ∈ segment ℝ A C →
      exitAt R B A C Z a c - R (dist A B) a b (∠ A C B) (dist Y A / dist A B) ≤
        P * dist Z Y

variable {F : ℝ → ℝ → ℝ → ℝ}

private theorem slope_mem {L a b : ℝ} (hL : 0 < L) (hab : |b - a| ≤ L) :
    (b - a) / L ∈ Icc (-1 : ℝ) 1 := by
  rwa [mem_Icc, ← abs_le, abs_div, abs_of_pos hL, div_le_one hL]

theorem angularMonotone_ofNormalized
    (hF : ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      MonotoneOn (fun φ => F φ k z) (Ioo 0 π)) :
    AngularMonotone (ofNormalized F) := by
  intro L a b z hL hab hz φ hφ ψ hψ hle
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (hF _ (slope_mem hL hab) z hz hφ hψ hle) hL.le) a

theorem orientationIndependent_ofNormalized
    (hF : ∀ φ ∈ Ioo 0 π, ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      F φ k z = k + F φ (-k) (1 - z)) :
    OrientationIndependent (ofNormalized F) := by
  intro L a b φ z hL hab hφ hz
  unfold ofNormalized
  rw [hF φ hφ _ (slope_mem hL hab) z hz, ← neg_div, neg_sub, mul_add,
    mul_div_cancel₀ _ hL.ne']
  ring

variable {S : Finset Point} {D : LegalDelaunay S} {X Q : S}
variable {P : ℝ} {R : SideReading} {h : S → ℝ}

structure FaceExit (D : LegalDelaunay S) where
  X : S
  A : S
  B : S
  Y : Point
  edgeXA : D.graph.Adj X A
  edgeAB : D.graph.Adj A B
  edgeXB : D.graph.Adj X B
  onSide : Y ∈ segment ℝ (A : Point) (B : Point)

def FirstExit.toFaceExit (e : FirstExit D X Q) : FaceExit D :=
  ⟨X, e.A, e.B, e.Y, e.edgeXA, e.edgeAB, e.edgeXB, e.onSide⟩

namespace FaceExit

variable (u : FaceExit D)

def exitAngle : ℝ := ∠ (u.A : Point) (u.X : Point) (u.B : Point)

def entryAngle : ℝ := ∠ (u.A : Point) (u.B : Point) (u.X : Point)

def outgoing (R : SideReading) (h : S → ℝ) : ℝ :=
  exitAt R (u.X : Point) u.A u.B u.Y (h u.A) (h u.B)

def incoming (R : SideReading) (h : S → ℝ) (Y : Point) : ℝ :=
  R (dist u.A u.X) (h u.A) (h u.X) u.entryAngle (dist Y (u.A : Point) / dist u.A u.X)

theorem supplement_mem : π - u.exitAngle ∈ Ioo 0 π := by
  have hn := D.not_collinear_of_triangle u.edgeXA.symm u.edgeXB u.edgeAB
  exact ⟨sub_pos.mpr (angle_lt_pi_of_not_collinear hn),
    sub_lt_self _ (angle_pos_of_not_collinear hn)⟩

theorem entryAngle_mem : u.entryAngle ∈ Ioo 0 π := by
  have hn := D.not_collinear_of_triangle u.edgeAB u.edgeXB.symm u.edgeXA.symm
  exact ⟨angle_pos_of_not_collinear hn, angle_lt_pi_of_not_collinear hn⟩

theorem fraction_mem : dist u.Y (u.A : Point) / dist u.A u.B ∈ Icc (0 : ℝ) 1 := by
  have hd : dist u.A u.B = dist (u.A : Point) u.Y + dist u.Y (u.B : Point) :=
    (dist_add_dist_of_mem_segment u.onSide).symm
  refine ⟨div_nonneg dist_nonneg dist_nonneg, (div_le_one (dist_pos.mpr u.edgeAB.ne)).mpr ?_⟩
  rw [hd, dist_comm u.Y]
  exact le_add_of_nonneg_right dist_nonneg

theorem reverse_fraction :
    dist u.Y (u.B : Point) / dist u.B u.A = 1 - dist u.Y (u.A : Point) / dist u.A u.B := by
  rw [dist_comm u.B, one_sub_div (dist_pos.mpr u.edgeAB.ne).ne', dist_comm u.Y (u.A : Point)]
  exact congrArg (· / dist u.A u.B)
    (eq_sub_of_add_eq' (dist_add_dist_of_mem_segment u.onSide))

theorem outgoing_eq_label (he : EndpointExact R) (hh : Admissible D h) (hQ : u.Y = Q) :
    u.outgoing R h = h Q := by
  have hend := he (dist_pos.mpr u.edgeAB.ne)
    ((abs_sub_comm _ _).trans_le (hh u.edgeAB)) u.supplement_mem
  have hsite : Q = u.A ∨ Q = u.B := by
    by_contra! hne
    have hb := mem_segment_iff_wbtw.mp u.onSide
    rw [hQ] at hb
    exact (D.clear u.edgeAB).2 Q ⟨hb, Subtype.coe_ne_coe.mpr hne.1, Subtype.coe_ne_coe.mpr hne.2⟩
  unfold outgoing exitAt
  rw [hQ]
  rcases hsite with rfl | rfl
  · rw [dist_self, zero_div]
    exact hend.1
  · rw [dist_comm (u.B : Point), div_self (dist_pos.mpr (Subtype.coe_ne_coe.mpr u.edgeAB.ne)).ne']
    exact hend.2

theorem comparison (hc : TriangleComparison P R) (hh : Admissible D h)
    {Y : Point} (hY : Y ∈ segment ℝ (u.A : Point) (u.X : Point)) :
    u.outgoing R h - u.incoming R h Y ≤ P * dist u.Y Y :=
  hc (D.not_collinear_of_triangle u.edgeXA.symm u.edgeXB u.edgeAB)
    ((abs_sub_comm _ _).trans_le (hh u.edgeXA.symm))
    ((abs_sub_comm _ _).trans_le (hh u.edgeXB))
    ((abs_sub_comm _ _).trans_le (hh u.edgeAB)) hY u.onSide

theorem comparison_from_vertex (he : EndpointExact R) (hc : TriangleComparison P R)
    (hh : Admissible D h) : u.outgoing R h - h u.X ≤ P * dist u.Y (u.X : Point) := by
  have hend := he (dist_pos.mpr u.edgeXA.symm.ne)
    ((abs_sub_comm _ _).trans_le (hh u.edgeXA.symm)) u.entryAngle_mem
  have hfrac : dist (u.X : Point) (u.A : Point) / dist u.A u.X = 1 := by
    rw [dist_comm]
    exact div_self (dist_pos.mpr u.edgeXA.symm.ne).ne'
  have hle := u.comparison hc hh (right_mem_segment ℝ _ _)
  rwa [incoming, hfrac, hend.2] at hle

end FaceExit

structure Transit (u v : FaceExit D) : Prop where
  shared : s(u.A, u.B) = s(v.A, v.X)
  legal : u.exitAngle + v.entryAngle ≤ π

namespace Transit

variable {u v : FaceExit D} (t : Transit u v)
include t

theorem onEntry : u.Y ∈ segment ℝ (v.A : Point) (v.X : Point) := by
  rcases Sym2.eq_iff.mp t.shared with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb]
    exact u.onSide
  · rw [← ha, ← hb, segment_symm]
    exact u.onSide

theorem incoming_eq (hr : OrientationIndependent R) (hh : Admissible D h) :
    v.incoming R h u.Y = R (dist u.A u.B) (h u.A) (h u.B) v.entryAngle
      (dist u.Y (u.A : Point) / dist u.A u.B) := by
  unfold FaceExit.incoming
  rcases Sym2.eq_iff.mp t.shared with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb]
  · rw [← ha, ← hb, u.reverse_fraction, dist_comm u.B]
    exact hr (dist_pos.mpr u.edgeAB.ne) ((abs_sub_comm _ _).trans_le (hh u.edgeAB))
      v.entryAngle_mem u.fraction_mem

theorem hinge (hr : OrientationIndependent R) (hm : AngularMonotone R)
    (hh : Admissible D h) : v.incoming R h u.Y ≤ u.outgoing R h := by
  rw [t.incoming_eq hr hh]
  exact hm (dist_pos.mpr u.edgeAB.ne) ((abs_sub_comm _ _).trans_le (hh u.edgeAB))
    u.fraction_mem v.entryAngle_mem u.supplement_mem (le_sub_iff_add_le'.mpr t.legal)

end Transit

structure Subdivision (e : FirstExit D X Q) (n : ℕ) where
  cut : Fin (n + 1) → FaceExit D
  first : cut 0 = e.toFaceExit
  last : (cut (Fin.last n)).Y = Q
  transit : ∀ i : Fin n, Transit (cut i.castSucc) (cut i.succ)
  between : ∀ i : Fin n, Wbtw ℝ (cut i.castSucc).Y (cut i.succ).Y (Q : Point)

namespace Subdivision

variable {e : FirstExit D X Q} {n : ℕ} (s : Subdivision e n)

def increase (R : SideReading) (h : S → ℝ) (i : Fin n) : ℝ :=
  (s.cut i.succ).outgoing R h - (s.cut i.succ).incoming R h (s.cut i.castSucc).Y

def hingeDrop (R : SideReading) (h : S → ℝ) (i : Fin n) : ℝ :=
  (s.cut i.castSucc).outgoing R h - (s.cut i.succ).incoming R h (s.cut i.castSucc).Y

private theorem sum_differences (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

theorem sum_lengths :
    ∑ i : Fin n, dist (s.cut i.succ).Y (s.cut i.castSucc).Y = dist (Q : Point) e.Y := by
  let f (j : Fin (n + 1)) := -dist (Q : Point) (s.cut j).Y
  calc
    _ = ∑ i : Fin n, (f i.succ - f i.castSucc) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold f
      rw [neg_sub_neg, ← (s.between i).symm.dist_add_dist, add_sub_cancel_left]
    _ = _ := by
      rw [sum_differences]
      unfold f
      rw [s.last, dist_self, s.first, neg_zero, zero_sub, neg_neg]
      rfl

theorem sum_increases (he : EndpointExact R) (hh : Admissible D h) :
    ∑ i, s.increase R h i =
      h Q - e.toFaceExit.outgoing R h + ∑ i, s.hingeDrop R h i := by
  let f (j : Fin (n + 1)) := (s.cut j).outgoing R h
  calc
    _ = ∑ i : Fin n, (f i.succ - f i.castSucc + s.hingeDrop R h i) :=
      Finset.sum_congr rfl fun i _ => (sub_add_sub_cancel _ _ _).symm
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_differences]
      unfold f
      rw [(s.cut (Fin.last n)).outgoing_eq_label he hh s.last, s.first]

theorem hingeDrop_nonneg (hr : OrientationIndependent R) (hm : AngularMonotone R)
    (hh : Admissible D h) (i : Fin n) : 0 ≤ s.hingeDrop R h i :=
  sub_nonneg.mpr ((s.transit i).hinge hr hm hh)

theorem remaining_with_drops (he : EndpointExact R) (hc : TriangleComparison P R)
    (hh : Admissible D h) :
    h Q - e.toFaceExit.outgoing R h + ∑ i, s.hingeDrop R h i ≤ P * dist (Q : Point) e.Y := by
  rw [← s.sum_increases he hh, ← s.sum_lengths, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (s.cut i.succ).comparison hc hh (s.transit i).onEntry

include s in
theorem remainingEstimate (he : EndpointExact R) (hr : OrientationIndependent R)
    (hm : AngularMonotone R) (hc : TriangleComparison P R) (hh : Admissible D h) :
    e.RemainingEstimate P R h :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => s.hingeDrop_nonneg hr hm hh i)).trans
    (s.remaining_with_drops he hc hh)

end Subdivision

theorem FirstExit.RemainingEstimate.terminal_comparison {e : FirstExit D X Q}
    (hrest : e.RemainingEstimate P R h) (he : EndpointExact R)
    (hc : TriangleComparison P R) (hh : Admissible D h) : h Q - h X ≤ P * dist X Q := by
  calc
    _ = h Q - e.toFaceExit.outgoing R h + (e.toFaceExit.outgoing R h - h X) :=
      (sub_add_sub_cancel _ _ _).symm
    _ ≤ P * dist (Q : Point) e.Y + P * dist e.Y (X : Point) :=
      add_le_add hrest (e.toFaceExit.comparison_from_vertex he hc hh)
    _ = _ := by
      rw [← mul_add, e.between.symm.dist_add_dist, dist_comm (Q : Point)]
      rfl

def HasSubdivisions (D : LegalDelaunay S) : Prop :=
  ∀ X Q : S, Consecutive X Q → ¬ D.graph.Adj X Q →
    ∃ (e : FirstExit D X Q) (n : ℕ), Nonempty (Subdivision e n)

theorem HasSubdivisions.firstExitEstimates (hs : HasSubdivisions D)
    (he : EndpointExact R) (hr : OrientationIndependent R) (hm : AngularMonotone R)
    (hc : TriangleComparison P R) : FirstExitEstimates D P R := by
  intro X Q hXQ hne
  obtain ⟨e, n, ⟨s⟩⟩ := hs X Q hXQ hne
  exact ⟨e, s.remainingEstimate he hr hm hc (admissible_d_D D X)⟩

theorem HasSubdivisions.d_D_le (hs : HasSubdivisions D) (he : EndpointExact R)
    (hr : OrientationIndependent R) (hm : AngularMonotone R) (hc : TriangleComparison P R)
    (hP : 1 ≤ P) (p q : S) : d_D D p q ≤ P * dist p q := by
  refine D.d_D_le_of_consecutive ?_ p q
  intro X Q hXQ
  by_cases hadj : D.graph.Adj X Q
  · rw [d_D_eq_dist_of_adj hadj]
    exact le_mul_of_one_le_left dist_nonneg hP
  obtain ⟨e, hrest⟩ := hs.firstExitEstimates he hr hm hc X Q hXQ hadj
  simpa only [d_D_self, sub_zero] using
    hrest.terminal_comparison he hc (admissible_d_D D X)

end DelaunayDirect.TerminalRefinement
