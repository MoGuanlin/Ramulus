module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.ChordCrossings
import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

variable {b n : ℕ} (C : Core b n) {r s : Fin (n + 1)} {p q : Mark n} {D : ℝ}

private theorem sameHalf_or_split (r : Fin (n + 1)) (path : C.faces.Travel p q D) :
    C.SameHalf r p q ∨ ∃ z d e, C.faces.Travel p (C.mark r z) d ∧
      C.faces.Travel (C.mark r z) q e ∧ d + e = D := by
  induction path with
  | refl x =>
    exact .inl ((C.inPrefix_or_inSuffix r x).imp (fun h => ⟨h, h⟩) (fun h => ⟨h, h⟩))
  | single h _ => exact .inl (C.leg_sameHalf r h)
  | symm _ ih =>
    rcases ih with h | ⟨z, d, e, hl, hr, rfl⟩
    · exact .inl h.symm
    · exact .inr ⟨z, e, d, hr.symm, hl.symm, add_comm _ _⟩
  | @join x u y a c left right _ ih ik =>
    rcases ih with hl | ⟨z, d, e, hd, he, rfl⟩
    · rcases ik with hr | ⟨z, d, e, hd, he, rfl⟩
      · have cut (h : InPrefix r u ∧ C.InSuffix r u) :
            ∃ z, C.mark r z = u := C.inPrefix_and_inSuffix_iff.mp h
        rcases hl with ⟨hx, hu⟩ | ⟨hx, hu⟩ <;> rcases hr with ⟨hv, hy⟩ | ⟨hv, hy⟩
        · exact .inl (.inl ⟨hx, hy⟩)
        · obtain ⟨z, rfl⟩ := cut ⟨hu, hv⟩
          exact .inr ⟨z, a, c, left, right, rfl⟩
        · obtain ⟨z, rfl⟩ := cut ⟨hv, hu⟩
          exact .inr ⟨z, a, c, left, right, rfl⟩
        · exact .inl (.inr ⟨hx, hy⟩)
      · exact .inr ⟨z, a + d, e, left.join hd id, he, add_assoc _ _ _⟩
    · exact .inr ⟨z, d, e + c, hd, he.join right id, (add_assoc _ _ _).symm⟩

theorem split_closed_hinge (path : C.faces.Travel p q D)
    (hp : InPrefix r p) (hq : C.InSuffix r q) :
    ∃ z d e, C.faces.Travel p (C.mark r z) d ∧
      C.faces.Travel (C.mark r z) q e ∧ d + e = D := by
  rcases C.sameHalf_or_split r path with (⟨_, h⟩ | ⟨h, _⟩) | h
  · obtain ⟨z, rfl⟩ := C.inPrefix_and_inSuffix_iff.mp ⟨h, hq⟩
    exact ⟨z, D, 0, path, .refl _, add_zero _⟩
  · obtain ⟨z, rfl⟩ := C.inPrefix_and_inSuffix_iff.mp ⟨hp, h⟩
    exact ⟨z, 0, D, .refl _, path, zero_add _⟩
  · exact h

variable (z : Fin (n + 1) → unitInterval)

def travelTime : Fin (n + 1) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) 0 fun i d =>
    d + C.transit i (z i.castSucc) (z i.succ)

@[simp] theorem travelTime_zero : C.travelTime z 0 = 0 := rfl

theorem travelTime_succ (i : Fin n) :
    C.travelTime z i.succ =
      C.travelTime z i.castSucc + C.transit i (z i.castSucc) (z i.succ) := rfl

theorem travelTime_last :
    C.travelTime z (Fin.last n) = ∑ i : Fin n, C.transit i (z i.castSucc) (z i.succ) := by
  have h := (Fin.sum_univ_castSucc (C.travelTime z)).symm.trans (Fin.sum_univ_succ _)
  simp only [travelTime_zero, zero_add, travelTime_succ, Finset.sum_add_distrib] at h
  exact add_left_cancel h

theorem continuous_travelTime (j : Fin (n + 1)) :
    Continuous (fun w => C.travelTime w j) := by
  induction j using Fin.induction with
  | zero => exact continuous_const
  | succ i ih =>
    simp only [travelTime_succ]
    apply ih.add
    unfold transit fromHeld
    cases C.move i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem travelTime_congr {z w : Fin (n + 1) → unitInterval}
    (h : ∀ j, j ≤ s → z j = w j) : C.travelTime z s = C.travelTime w s := by
  induction s using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [travelTime_succ, travelTime_succ, h _ le_rfl, h _ i.castSucc_le_succ,
      ih (fun j hj => h j (hj.trans i.castSucc_le_succ))]

theorem route_between {W : Mark n → Mark n → Prop} (hrs : r ≤ s)
    (leg : ∀ i : Fin n, r ≤ i.castSucc → i.succ ≤ s →
      ¬ W (C.mark i.castSucc (z i.castSucc)) (C.mark i.succ (z i.succ)))
    (joint : ∀ j, r < j → j < s → ¬ W (C.mark j (z j)) (C.mark j (z j))) :
    C.faces.Route W (C.mark r (z r)) (C.mark s (z s)) (C.travelTime z s - C.travelTime z r) := by
  induction s using Fin.induction with
  | zero =>
    rw [le_antisymm hrs (Fin.zero_le _), sub_self]
    exact .refl _
  | succ i ih =>
    rcases hrs.eq_or_lt with rfl | h
    · rw [sub_self]
      exact .refl _
    have hi := Fin.le_castSucc_iff.mpr h
    have last := Faces.Route.single (A := C.faces) (Leg.across i _ _) (leg i hi le_rfl)
    rw [travelTime_succ, add_sub_right_comm]
    rcases hi.eq_or_lt with rfl | hr
    · rw [sub_self, zero_add]
      exact last
    · exact (ih hi (fun j hj hj' => leg j hj (hj'.trans i.castSucc_le_succ))
        (fun j hj hj' => joint j hj (hj'.trans Fin.castSucc_lt_succ))).join last
          (joint _ hr Fin.castSucc_lt_succ)

theorem travel_between (hrs : r ≤ s) :
    C.faces.Travel (C.mark r (z r)) (C.mark s (z s)) (C.travelTime z s - C.travelTime z r) :=
  C.route_between z hrs (fun _ _ _ => id) (fun _ _ _ => id)

theorem travel_transits :
    C.faces.Travel (C.mark 0 (z 0)) (C.mark (Fin.last n) (z (Fin.last n)))
      (∑ i : Fin n, C.transit i (z i.castSucc) (z i.succ)) := by
  simpa only [travelTime_last, travelTime_zero, sub_zero] using
    C.travel_between z (Fin.zero_le (Fin.last n))

variable {u v : unitInterval}

theorem straighten_travel (hrs : r < s)
    (path : C.faces.Travel (C.mark r u) (C.mark s v) D) :
    ∃ w, w r = u ∧ w s = v ∧ C.travelTime w s - C.travelTime w r ≤ D := by
  induction s using Fin.induction generalizing v D with
  | zero => exact ((Fin.zero_le _).not_gt hrs).elim
  | succ i ih =>
    have hi := Fin.le_castSucc_iff.mpr hrs
    obtain ⟨w, d, e, hw, hd, tail, rfl⟩ :
        ∃ w d e, w r = u ∧ C.travelTime w i.castSucc - C.travelTime w r ≤ d ∧
          C.faces.Travel (C.mark i.castSucc (w i.castSucc)) (C.mark i.succ v) e ∧ d + e = D := by
      rcases hi.eq_or_lt with rfl | h
      · exact ⟨fun _ => u, 0, D, rfl, (sub_self _).le, path, zero_add _⟩
      obtain ⟨a, d, e, left, right, he⟩ := C.split_closed_hinge path
        (C.inPrefix_mark hi u) (C.inSuffix_mark i.castSucc_le_succ v)
      obtain ⟨w, hw, ha, hd⟩ := ih h left
      exact ⟨w, d, e, hw, hd, ha.symm ▸ right, he⟩
    let f := Function.update w i.succ v
    have agree (j) (hj : j ≤ i.castSucc) : f j = w j :=
      Function.update_of_ne (hj.trans_lt Fin.castSucc_lt_succ).ne _ _
    have endval : f i.succ = v := Function.update_self _ _ _
    refine ⟨f, (agree _ hi).trans hw, endval, ?_⟩
    rw [travelTime_succ, C.travelTime_congr agree,
      C.travelTime_congr (fun j hj => agree j (hj.trans hi)), agree _ le_rfl, endval,
      add_sub_right_comm, ← C.dist_develop_across]
    exact add_le_add hd (C.dist_develop_le_travel tail)

theorem exists_minimizing_transits (hrs : r < s) (u v : unitInterval) :
    ∃ w, w r = u ∧ w s = v ∧
      C.faces.d_I (C.mark r u) (C.mark s v) = C.travelTime w s - C.travelTime w r := by
  let S := {w : Fin (n + 1) → unitInterval | w r = u ∧ w s = v}
  have hc : IsCompact S :=
    ((isClosed_eq (continuous_apply r) continuous_const).inter
      (isClosed_eq (continuous_apply s) continuous_const)).isCompact
  have hne : S.Nonempty := ⟨Function.update (fun _ => u) s v,
    Function.update_of_ne hrs.ne _ _, Function.update_self _ _ _⟩
  obtain ⟨w, ⟨hu, hv⟩, hmin⟩ := hc.exists_isMinOn hne
    ((C.continuous_travelTime s).sub (C.continuous_travelTime r)).continuousOn
  have path := C.travel_between w hrs.le
  rw [hu, hv] at path
  refine ⟨w, hu, hv, le_antisymm (Faces.d_I_le path) (le_csInf ⟨_, path⟩ ?_)⟩
  intro D hD
  obtain ⟨f, h₁, h₂, h₃⟩ := C.straighten_travel hrs hD
  exact (hmin (show f ∈ S from ⟨h₁, h₂⟩)).trans h₃

theorem d_I_along (r : Fin (n + 1)) (u v : unitInterval) :
    C.faces.d_I (C.mark r u) (C.mark r v) = dist (u : ℝ) v * C.L r := by
  have path := C.travel_along r u v
  refine le_antisymm (Faces.d_I_le path) (le_csInf ⟨_, path⟩ ?_)
  intro D hD
  rw [← C.dist_develop_along]
  exact C.dist_develop_le_travel hD

theorem exists_vertex_mark (x : Vertex n) : ∃ j u, C.mark j u = .inl x := by
  rcases x with a | i
  · cases a
    · exact ⟨0, 0, C.mark_zero _⟩
    · exact ⟨0, 1, C.mark_one _⟩
  · rw [← C.endpoint_move i]
    cases C.move i
    · exact ⟨i.succ, 0, C.mark_zero _⟩
    · exact ⟨i.succ, 1, C.mark_one _⟩

theorem travel_d_I (x y : Vertex n) : C.faces.Travel (.inl x) (.inl y) (C.d_I x y) := by
  have ordered {i j : Fin (n + 1)} (h : i ≤ j) (a c : unitInterval) :
      C.faces.Travel (C.mark i a) (C.mark j c) (C.faces.d_I (C.mark i a) (C.mark j c)) := by
    rcases h.eq_or_lt with rfl | h
    · rw [C.d_I_along]
      exact C.travel_along _ _ _
    obtain ⟨w, ha, hc, hd⟩ := C.exists_minimizing_transits h a c
    rw [hd, ← ha, ← hc]
    exact C.travel_between w h.le
  obtain ⟨i, a, ha⟩ := C.exists_vertex_mark x
  obtain ⟨j, c, hc⟩ := C.exists_vertex_mark y
  rcases le_total i j with h | h
  · rw [d_I, ← ha, ← hc]
    exact ordered h a c
  · rw [C.d_I_comm, d_I, ← ha, ← hc]
    exact (ordered h c a).symm

end DelaunayDirect.WeakPrice.UnitPolygon.Core
