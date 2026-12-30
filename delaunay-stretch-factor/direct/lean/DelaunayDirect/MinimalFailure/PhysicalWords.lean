import DelaunayDirect.MinimalFailure.Shortest

namespace DelaunayDirect.MinimalFailure
open DirectModel Real
noncomputable section

variable {s r : PhysState} {V : ℝ} {x y : Endpoint} {l : List MoveStep} {m n : MoveStep}

theorem ClosedState.of_interior (h : s.IsInterior) : ClosedState s := by
  obtain ⟨p, q, u, v, e, lo, hi⟩ := h
  exact ⟨p.le, q.le, u.le, v.le, e, lo.le, hi.le⟩

theorem ClosedState.interior (hs : ClosedState s) (hm : ¬ Marked s) : s.IsInterior := by
  have lo := hs.lower.lt_of_ne (fun h => hm (.inr h.symm))
  have hi := hs.upper.lt_of_ne (fun h => hm (.inl h))
  have ne := (lo.trans hi).ne
  refine ⟨hs.φ₀.lt_of_ne ?_, hs.φπ.lt_of_ne ?_, hs.t₀.lt_of_ne ?_, hs.tπ.lt_of_ne ?_,
    hs.label, lo, hi⟩
  all_goals intro h; apply ne
  · simp [← h]
  · simp [cos_add, cos_sub, h]
  · simp [← h]
  · simp [h]

theorem entry_info (h : s.IsEntry) (V : ℝ) :
    ClosedState s ∧ Marked s ∧ markPrice V s = V * sin s.φ := by
  obtain ⟨p, q, ht, he, hh⟩ := h
  have hn : ¬ Horizontal s := not_or.mpr ⟨p.ne', q.ne⟩
  refine ⟨⟨p.le, q.le, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Marked, markPrice, hn, ht, he, hh, pi_pos.le]

theorem exit_info (h : s.IsExit) (V : ℝ) :
    ClosedState s ∧ Marked s ∧ markPrice V s = -(V * sin s.φ) := by
  obtain ⟨p, q, ht, he, hh⟩ := h
  have hn : ¬ Horizontal s := not_or.mpr ⟨p.ne', q.ne⟩
  refine ⟨⟨p.le, q.le, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Marked, markPrice, hn, ht, he, hh, pi_pos.le]

theorem ClosedState.of_physical (h : s.IsPhysical) : ClosedState s := by
  rcases h with h | h | h
  · exact (entry_info h 0).1
  · exact (exit_info h 0).1
  · exact of_interior h

theorem closed_of_valid (h : m.IsValid) : ClosedMove m := by
  cases m with
  | face =>
    obtain ⟨hw, hs, hr, hh, hg⟩ := h
    exact ⟨hw, .of_physical hs, .of_physical hr, hh, hg⟩
  | trial =>
    obtain ⟨hw, hv, hs, hr, rest⟩ := h
    exact ⟨hw, hv, .of_interior hs, .of_interior hr,
      sin_pos_of_pos_of_lt_pi hs.2.2.1 hs.2.2.2.1,
      sin_pos_of_pos_of_lt_pi hr.2.2.1 hr.2.2.2.1, rest⟩

theorem runs_of_composable (h : IsComposable l) (ha : l.head? = some m)
    (hb : l.getLast? = some n) : Runs (src m) l (dst n) := by
  induction l generalizing m with
  | nil => contradiction
  | cons a l ih =>
    cases ha
    cases l with
    | nil =>
      cases hb
      exact ⟨rfl, closed_of_valid h, rfl⟩
    | cons b l =>
      obtain ⟨hv, hs, hw, hc⟩ := h
      have hj : dst a = src b := Prod.ext hw hs
      exact ⟨rfl, closed_of_valid hv, hj.symm ▸ ih hc rfl hb⟩

theorem physical_excess (A : PhysWord) (V : ℝ) :
    (∃ x y, Runs x A.moves y ∧ Marked x.2 ∧ Marked y.2) ∧
    excess V A.moves = totalFaceGain A.moves - V * A.X_denom := by
  obtain ⟨a, ha, he⟩ := A.hhead
  obtain ⟨b, hb, hx⟩ := A.hlast
  have path := runs_of_composable A.hcomp ha hb
  obtain ⟨_, ma, pa⟩ := entry_info he V
  obtain ⟨_, mb, pb⟩ := exit_info hx V
  refine ⟨⟨_, _, path, ma, mb⟩, ?_⟩
  rw [path.excess_eq]
  simp only [src, dst, pa, pb, PhysWord.X_denom, PhysWord.w_in, PhysWord.w_out,
    PhysWord.φ_in, PhysWord.φ_out, ha, hb]
  ring

theorem failure_iff (A : PhysWord) (V : ℝ) : ¬ A.PassesAt V ↔ 0 < excess V A.moves := by
  rw [PhysWord.PassesAt, (physical_excess A V).2, sub_pos, not_le]

theorem violation_of_failure (A : PhysWord) (hf : ¬ A.PassesAt V) :
    ∃ x y, Violation V x A.moves y := by
  obtain ⟨x, y, path, mx, my⟩ := (physical_excess A V).1
  exact ⟨x, y, path, mx, my, (failure_iff A V).mp hf⟩

theorem Runs.composable (h : Runs x l y) (hne : l ≠ []) (hv : ∀ a ∈ l, a.IsValid) :
    IsComposable l := by
  induction l generalizing x with
  | nil => contradiction
  | cons a l ih =>
    have ha := hv a (by simp)
    cases l with
    | nil => exact ha
    | cons b l =>
      have tail : Runs (dst a) (b :: l) y := h.2.2
      have hj : dst a = src b := tail.1
      exact ⟨ha, congrArg Prod.snd hj, congrArg Prod.fst hj,
        ih tail (by simp) (fun c hc => hv c (List.mem_cons_of_mem _ hc))⟩

theorem Shortest.valid (h : Shortest V x l y) (he : x.2.IsEntry) (hx : y.2.IsExit)
    (hm : m ∈ l) : m.IsValid := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
  obtain ⟨_, hp, rfl, hv, hq⟩ := runs_append.mp h.path
  have hs : m.src.IsEntry ∨ ¬ Marked m.src := by
    by_cases e : p = []
    · subst p
      change x = src m at hp
      rw [hp] at he
      exact .inl he
    exact .inr (h.unmarked e (List.cons_ne_nil _ _) hp ⟨rfl, hv, hq⟩)
  have hr : m.dst.IsExit ∨ ¬ Marked m.dst := by
    by_cases e : q = []
    · subst q
      change dst m = y at hq
      rw [← hq] at hx
      exact .inl hx
    rw [List.append_cons] at h
    exact .inr (h.unmarked (by simp) e (runs_append.mpr ⟨_, hp, rfl, hv, rfl⟩) hq)
  cases m with
  | face w s r =>
    obtain ⟨hw, cs, cr, hh, hg⟩ := hv
    exact ⟨hw, hs.imp_right (fun u => .inr (cs.interior u)),
      .inr (hr.imp_right cr.interior), hh, hg⟩
  | trial w v s r =>
    obtain ⟨hw, hv, cs, cr, ps, pr, rest⟩ := hv
    have ns : ¬ s.IsEntry := fun e => by simp [e.2.2.1] at ps
    have nr : ¬ r.IsExit := fun e => by simp [e.2.2.1] at pr
    exact ⟨hw, hv, cs.interior (hs.resolve_left ns), cr.interior (hr.resolve_left nr), rest⟩

theorem Shortest.physical (h : Shortest V x l y) (he : x.2.IsEntry) (hx : y.2.IsExit) :
    ∃ A : PhysWord, A.moves = l ∧ ¬ A.PassesAt V := by
  cases l with
  | nil => simpa [excess] using h.pos
  | cons a l =>
    have first : x = src a := h.path.1
    have last := List.getLast?_eq_some_getLast (List.cons_ne_nil a l)
    obtain ⟨p, ep⟩ := List.getLast?_eq_some_iff.mp last
    obtain ⟨_, _, _, _, hy⟩ := runs_append.mp (ep ▸ h.path : Runs x (p ++ [_]) y)
    have comp := h.path.composable (by simp) (fun _ => h.valid he hx)
    rw [first] at he
    rw [← show dst _ = y from hy] at hx
    let A : PhysWord := ⟨a :: l, comp, ⟨a, rfl, he⟩, ⟨_, last, hx⟩⟩
    exact ⟨A, rfl, (failure_iff A V).mpr h.pos⟩

end
end DelaunayDirect.MinimalFailure
