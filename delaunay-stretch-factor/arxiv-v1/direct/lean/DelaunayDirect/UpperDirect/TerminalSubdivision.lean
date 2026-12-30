module

public import DelaunayDirect.UpperDirect.TerminalFaceTransit
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Choose

@[expose] public section

noncomputable section

namespace DelaunayDirect

variable {S : Finset Point}

namespace TerminalRefinement.OrderedCuts

variable {D : LegalDelaunay S} {X Q : S} {n : ℕ} (s : OrderedCuts D X Q n)

structure IsExit (k : Fin (n + 1)) (u : FaceExit D) : Prop where
  mark : u.Y = s.point k
  crossing : k ≠ Fin.last n → Crossing D X Q u.A u.B (s.fraction k) ∧
    line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (u.X : Point) (X : Point)
  terminal : k = Fin.last n → u.B = Q

theorem exists_transit (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    {i : Fin n} {u : FaceExit D} (hu : s.IsExit i.castSucc u) :
    ∃ v : FaceExit D, s.IsExit i.succ v ∧ Transit u v := by
  obtain ⟨cut, hx⟩ := hu.crossing i.castSucc_ne_last
  rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨j, hij⟩ | hi
  · obtain ⟨v, hv, tr, d, hx'⟩ := s.exists_next_transit h hne hij (u := u) cut hx
    rw [← hij] at d
    exact ⟨v, ⟨hv, fun _ => ⟨d, hx'⟩,
      fun he => (j.castSucc_ne_last (hij.symm.trans he)).elim⟩, tr⟩
  · obtain ⟨v, hv, hq, tr⟩ := s.exists_last_transit h hne hi (u := u) cut hx
    exact ⟨v, ⟨hv, fun hne => (hne hi).elim, fun _ => hq⟩, tr⟩

theorem exists_subdivision_with_crossings (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ (e : FirstExit D X Q) (a : Subdivision e n), ∀ k, s.IsExit k (a.cut k) := by
  obtain ⟨e, he, cut, hx⟩ := s.exists_firstExit h hne
  let Exit (k : Fin (n + 1)) := {u : FaceExit D // s.IsExit k u}
  have hzero : (0 : Fin (n + 1)) ≠ Fin.last n := Fin.castSucc_ne_last ⟨0, s.pos⟩
  let start : Exit 0 := ⟨e.toFaceExit, he, fun _ => ⟨cut, hx.side⟩, fun eq => (hzero eq).elim⟩
  have step (i : Fin n) (u : Exit i.castSucc) : ∃ v : Exit i.succ, Transit u.val v.val := by
    obtain ⟨v, hv, tr⟩ := s.exists_transit h hne u.property
    exact ⟨⟨v, hv⟩, tr⟩
  choose next hnext using step
  let f (k : Fin (n + 1)) : Exit k := Fin.induction (motive := Exit) start next k
  have tr (i : Fin n) : Transit (f i.castSucc).val (f i.succ).val := by
    unfold f
    rw [Fin.induction_succ]
    exact hnext i _
  have mark (k : Fin (n + 1)) := (f k).property.mark
  refine ⟨e, ⟨fun k => (f k).val, rfl, (mark _).trans s.point_last, tr, ?_⟩,
    fun k => (f k).property⟩
  intro i
  rw [mark, mark]
  exact s.between i

theorem exists_subdivision (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ (e : FirstExit D X Q) (a : Subdivision e n), ∀ k, (a.cut k).Y = s.point k := by
  obtain ⟨e, a, ha⟩ := s.exists_subdivision_with_crossings h hne
  exact ⟨e, a, fun k => (ha k).mark⟩

end TerminalRefinement.OrderedCuts

namespace LegalDelaunay

open TerminalRefinement

variable (D : LegalDelaunay S) {P U : ℝ} {R : SideReading}

theorem hasSubdivisions : HasSubdivisions D := by
  intro X Q h hne
  obtain ⟨n, ⟨s⟩⟩ := exists_orderedCuts h hne
  obtain ⟨e, a, _⟩ := s.exists_subdivision h hne
  exact ⟨e, n, ⟨a⟩⟩

variable (he : EndpointExact R) (hr : OrientationIndependent R) (hm : AngularMonotone R)
  (hc : TriangleComparison P R)
include he hr hm hc

theorem d_D_le_of_reading (hP : 1 ≤ P) (p q : S) : d_D D p q ≤ P * dist p q :=
  D.hasSubdivisions.d_D_le he hr hm hc hP p q

end LegalDelaunay

end DelaunayDirect
