module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.MinimizingTravel
public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.ArcProjection

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

variable {b n : ℕ} (C : Core b n) {r s : Fin (n + 1)} {x y : Vertex n}

private theorem adj_on_active {u v : unitInterval} (hx : C.mark r u = .inl x)
    (hy : C.mark r v = .inl y) (hne : x ≠ y) : C.graph.Adj x y := by
  have endpoint {p : Vertex n} {a : unitInterval} (h : C.mark r a = .inl p) :
      ∃ c, C.endpoint r c = p := by
    have h₁ : InPrefix r (.inl p) ∧ C.InSuffix r (.inl p) :=
      C.inPrefix_and_inSuffix_iff.mpr ⟨a, h⟩
    exact h₁.2.resolve_left (not_lt_of_ge h₁.1)
  obtain ⟨a, rfl⟩ := endpoint hx
  obtain ⟨c, rfl⟩ := endpoint hy
  cases a <;> cases c
  · exact (hne rfl).elim
  · exact C.adj_active r
  · exact (C.adj_active r).symm
  · exact (hne rfl).elim

private theorem adj_of_wall (h : C.wall (.inl x) (.inl y)) (hne : x ≠ y) :
    C.graph.Adj x y := by
  rcases h with (he | ⟨i, hi⟩) | ⟨j, _, u, v, hu, hv⟩
  · exact (hne he).elim
  · exact ⟨Or.inr ⟨i, hi.symm⟩, hne⟩
  · exact C.adj_on_active hu.symm hv.symm hne

private theorem wall_self {p q : Mark n} (h : C.wall p q) :
    C.wall p p ∧ C.wall q q := by
  rcases h with h | ⟨j, hj, u, v, hu, hv⟩
  · rcases p with x | p <;> rcases q with y | q
    · exact ⟨.inl (.inl rfl), .inl (.inl rfl)⟩
    all_goals exact False.elim h
  · exact ⟨.inr ⟨j, hj, u, u, hu, hu⟩, .inr ⟨j, hj, v, v, hv, hv⟩⟩

theorem vertex_of_wall_mark (hr : 0 < r) (hs : r < Fin.last n) {u : unitInterval}
    (hw : C.wall (C.mark r u) (C.mark r u)) : ∃ v, C.mark r u = .inl v := by
  generalize he : C.mark r u = p at hw ⊢
  rcases p with x | ⟨k, t⟩
  · exact ⟨x, rfl⟩
  have index {i : Fin (n + 1)} {a : unitInterval} (h : C.mark i a = .inr (k, t)) : i = k := by
    have h₁ : InPrefix i (.inr (k, t)) ∧ C.InSuffix i (.inr (k, t)) :=
      C.inPrefix_and_inSuffix_iff.mpr ⟨a, h⟩
    exact le_antisymm h₁.2 h₁.1
  rcases hw with h | ⟨j, hj, a, _, ha, _⟩
  · exact False.elim h
  have eq := (index he).trans (index ha.symm).symm
  rw [← eq] at hj
  exact (hj.elim hr.ne' hs.ne).elim

variable (z : Fin (n + 1) → unitInterval)

theorem d_I_between_of_min
    (hmin : C.faces.d_I (C.mark r (z r)) (C.mark s (z s)) = C.travelTime z s - C.travelTime z r)
    {i j : Fin (n + 1)} (hri : r ≤ i) (hij : i ≤ j) (hjs : j ≤ s) :
    C.faces.d_I (C.mark i (z i)) (C.mark j (z j)) = C.travelTime z j - C.travelTime z i := by
  have path := C.travel_between z hij
  refine le_antisymm (Faces.d_I_le path) (le_csInf ⟨_, path⟩ ?_)
  intro D hD
  have h := Faces.d_I_le (((C.travel_between z hri).join hD id).join (C.travel_between z hjs) id)
  rw [hmin] at h
  linarith only [h]

theorem interior_route_between (hrs : r < s)
    (ends : ¬ C.wall (C.mark r (z r)) (C.mark s (z s)))
    (clear : ∀ j, r < j → j < s → ¬ C.wall (C.mark j (z j)) (C.mark j (z j))) :
    C.faces.Route C.wall (C.mark r (z r)) (C.mark s (z s))
      (C.travelTime z s - C.travelTime z r) := by
  refine C.route_between z hrs.le ?_ clear
  intro i hi hj hw
  obtain ⟨hw₁, hw₂⟩ := C.wall_self hw
  rcases hi.eq_or_lt with rfl | h
  · rcases hj.eq_or_lt with rfl | h
    · exact ends hw
    · exact clear _ Fin.castSucc_lt_succ h hw₂
  · exact clear _ h (Fin.castSucc_lt_succ.trans_le hj) hw₁

variable {V : ℝ} (bound : LiftBound b) (scores : CappedScoreBound b V) (hV : 3 / 2 ≤ V)
include bound scores hV

theorem compare_minimizing_transits (hrs : r < s)
    (hx : C.mark r (z r) = .inl x) (hy : C.mark s (z s) = .inl y)
    (hmin : C.faces.d_I (C.mark r (z r)) (C.mark s (z s)) = C.travelTime z s - C.travelTime z r) :
    C.d_G x y ≤ V * (C.travelTime z s - C.travelTime z r) := by
  induction len : s.val - r.val using Nat.strong_induction_on generalizing r s x y with
  | ind m ih =>
    have path := C.travel_between z hrs.le
    rw [hx, hy] at path
    by_cases hne : x = y
    · subst y
      rw [d_G, WeightedGraph.d_G_self]
      exact mul_nonneg (by linarith only [hV]) (Faces.travel_nonneg path)
    by_cases hadj : C.graph.Adj x y
    · exact C.single_edge (by linarith only [hV]) hadj path
    by_cases hit : ∃ i, r < i ∧ i < s ∧ C.wall (C.mark i (z i)) (C.mark i (z i))
    · obtain ⟨i, hi, hj, hw⟩ := hit
      obtain ⟨v, hv⟩ := C.vertex_of_wall_mark ((Fin.zero_le _).trans_lt hi)
        (hj.trans_le (Fin.le_last _)) hw
      have left := ih (i.val - r.val) (by omega) hi hx hv
        (C.d_I_between_of_min z hmin le_rfl hi.le hj.le) rfl
      have right := ih (s.val - i.val) (by omega) hj hv hy
        (C.d_I_between_of_min z hmin hi.le hj.le le_rfl) rfl
      refine (C.weighted.d_G_triangle x v y).trans ((add_le_add left right).trans_eq ?_)
      rw [← mul_add, add_comm, sub_add_sub_cancel]
    have ends : ¬ C.wall (C.mark r (z r)) (C.mark s (z s)) := by
      rw [hx, hy]
      exact fun h => hadj (C.adj_of_wall h hne)
    have route := C.interior_route_between z hrs ends (fun i hi hj hw => hit ⟨i, hi, hj, hw⟩)
    rw [hx, hy] at route hmin
    have lift : C.InteriorLift x y (C.travelTime z s - C.travelTime z r) := ⟨hne, hmin, route⟩
    rcases lt_or_ge (C.travelTime z s - C.travelTime z r) (R b / 100) with h | h
    · exact C.short_chord bound hV lift h
    · cases n with
      | zero => omega
      | succ n => exact C.long_chord scores lift h

theorem d_G_le_mul_d_I (x y : Vertex n) : C.d_G x y ≤ V * C.d_I x y := by
  have ordered {i j : Fin (n + 1)} {u v : unitInterval} {p q : Vertex n}
      (h : i ≤ j) (hp : C.mark i u = .inl p) (hq : C.mark j v = .inl q) :
      C.d_G p q ≤ V * C.d_I p q := by
    rcases h.eq_or_lt with rfl | h
    · by_cases he : p = q
      · subst q
        rw [d_G, WeightedGraph.d_G_self]
        exact mul_nonneg (by linarith only [hV]) (Faces.travel_nonneg (C.travel_d_I p p))
      exact C.single_edge (by linarith only [hV]) (C.adj_on_active hp hq he) (C.travel_d_I p q)
    obtain ⟨w, hu, hv, hd⟩ := C.exists_minimizing_transits h u v
    rw [← hu, ← hv] at hd
    rw [← hu] at hp
    rw [← hv] at hq
    rw [d_I, ← hp, ← hq, hd]
    exact C.compare_minimizing_transits w bound scores hV h hp hq hd
  obtain ⟨i, u, hx⟩ := C.exists_vertex_mark x
  obtain ⟨j, v, hy⟩ := C.exists_vertex_mark y
  rcases le_total i j with h | h
  · exact ordered h hx hy
  · rw [d_G, WeightedGraph.d_G_comm, C.d_I_comm]
    exact ordered h hy hx

theorem d_G_le_mul_travel {D : ℝ} (path : C.faces.Travel (.inl x) (.inl y) D) :
    C.d_G x y ≤ V * D :=
  (C.d_G_le_mul_d_I bound scores hV x y).trans
    (mul_le_mul_of_nonneg_left (Faces.d_I_le path) (by linarith only [hV]))

end DelaunayDirect.WeakPrice.UnitPolygon.Core
