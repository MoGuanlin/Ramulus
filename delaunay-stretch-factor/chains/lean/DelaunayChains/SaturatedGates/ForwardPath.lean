import DelaunayChains.SaturatedGates.GateGap
import DelaunayChains.SaturatedGates.LadderCut

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder SimpleGraph Filter Topology

variable {n : ℕ} {e : Edge n}

def railPair (j : Fin n) (s : Side) :
    (graph n).Walk (.inl (tag j.castSucc.castSucc s)) (.inl (tag j.succ.succ s)) :=
  (step (.rail j.castSucc s)).append (step (.rail j.succ s))

@[simp] theorem walkCost_railPair (w : Edge n → ℝ) (j : Fin n) (s : Side) :
    walkCost (cost w) (railPair j s) = w (.rail j.castSucc s) + w (.rail j.succ s) := by
  unfold railPair
  erw [walkCost_append, walkCost_step, walkCost_step]

theorem gate_incident (j : Fin n) (s : Side)
    (h : (graph n).Adj (.inl (tag j.castSucc.succ s)) (.inr e)) :
    e = .rail j.castSucc s ∨ e = .rung j ∨ e = .rail j.succ s := by
  rw [tag_gate] at h
  cases e with
  | rung k =>
    rcases h with h | h <;> cases h <;> exact Or.inr (.inl rfl)
  | rail i t =>
    rcases h with h | h
    · cases i using Fin.cases with
      | zero => cases h
      | succ k =>
        rw [Edge.left, Fin.castSucc_succ, tag_gate] at h
        cases h
        exact Or.inr (.inr rfl)
    · cases i using Fin.lastCases with
      | last => rw [Edge.right, Fin.succ_last, tag_last] at h; cases h
      | cast k =>
        rw [Edge.right, tag_gate] at h
        cases h
        exact Or.inl rfl

private theorem leave_gate (j : Fin n) (s : Side)
    {q : (graph n).Walk (.inl (tag j.castSucc.succ s)) (.inl .sink)}
    (hq : q.IsPath) (ha : Sum.inr (.rail j.castSucc s) ∉ q.support)
    (hg : Sum.inr (.rung j) ∉ q.support) :
    ∃ r, q = (step (.rail j.succ s)).append r := by
  obtain ⟨x, h, q, rfl⟩ := Walk.exists_eq_cons_of_ne (by simp) q
  rcases x with x | e
  · cases h
  have he : e = .rail j.succ s := by
    rcases gate_incident j s h with rfl | rfl | he
    · exact (ha (by simp)).elim
    · exact (hg (by simp)).elim
    · exact he
  subst e
  obtain ⟨x, k, q, rfl⟩ := Walk.exists_eq_cons_of_ne (by simp) q
  rcases x with x | x
  · rcases k with rfl | rfl
    · exact (((Walk.cons_isPath_iff _ _).mp hq).2
        (List.mem_cons_of_mem _ q.start_mem_support)).elim
    · exact ⟨q, rfl⟩
  · cases k

theorem same_side_of_avoids (p : (graph n).Path (.inl .source) (.inl .sink)) (j : Fin n)
    (hj : Sum.inr (.rung j) ∉ p.val.support) :
    ∃ s, (railPair j s).IsSubwalk p.val := by
  obtain ⟨s, ⟨q, r, hr⟩, _⟩ := terminal_forward p j.castSucc
  have hp := p.property
  rw [hr] at hp hj ⊢
  have ha : Sum.inr (.rail j.castSucc s) ∉ r.support := fun hm =>
    hp.ne_of_mem_support_of_append (by simp) (by simp [step]) hm rfl
  have hg : Sum.inr (.rung j) ∉ r.support := fun hm => hj (by simp [hm])
  obtain ⟨t, rfl⟩ := leave_gate j s hp.of_append_right ha hg
  refine ⟨s, q, t, ?_⟩
  unfold railPair
  erw [Walk.append_assoc, Walk.append_assoc q]
  rfl

theorem railPair_outer_columns (p : (graph n).Path (.inl .source) (.inl .sink))
    {j : Fin n} {s : Side}
    {q : (graph n).Walk (.inl .source) (.inl (tag j.castSucc.castSucc s))}
    {r : (graph n).Walk (.inl (tag j.succ.succ s)) (.inl .sink)}
    (hp : p.val = (q.append (railPair j s)).append r) :
    (∀ e, Sum.inr e ∈ q.support → column e.right ≤ j.val) ∧
    (∀ e, Sum.inr e ∈ r.support → j.val + 2 ≤ column e.left) := by
  have hq : q.IsSubwalk p.val := by
    rw [← Walk.append_assoc] at hp
    exact Walk.isSubwalk_of_append_left hp
  have hr := Walk.isSubwalk_of_append_right hp
  constructor
  · intro e he
    simpa only [column_tag, Fin.val_castSucc] using (subwalk_edge_bounds p hq he).2
  · intro e he
    simpa only [column_tag, Fin.val_succ] using (subwalk_edge_bounds p hr he).1

theorem Balanced.eventually_shortest_same_side {C : DiskChain n} (h : Balanced C) (j : Fin n)
    (hs : |C.d j.castSucc.succ| < C.g j.castSucc.succ)
    {α : Type*} {l : Filter α} {A : α → DiskChain n}
    (hA : ∀ e, Tendsto (fun x => (A x).weight e) l (𝓝 (C.weight e))) :
    ∀ᶠ x in l, ∃ p : (graph n).Path (.inl .source) (.inl .sink),
      walkCost (cost (A x).weight) p.val = (A x).P ∧
      Sum.inr (.rung j) ∉ p.val.support ∧ ∃ s, (railPair j s).IsSubwalk p.val := by
  filter_upwards [h.eventually_not_critical j hs hA] with x hx
  obtain ⟨p, hp⟩ := exists_shortest _ (A x).weight_nonneg
  have hj : Sum.inr (.rung j) ∉ p.val.support := fun hm => hx ⟨p, hp, hm⟩
  exact ⟨p, hp, hj, same_side_of_avoids p j hj⟩

end DelaunayChains.SaturatedGates
