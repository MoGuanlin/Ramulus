import DelaunayChains.SaturatedGates.ForwardPath

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side SimpleGraph

variable {n : ℕ} {k : Fin (n + 2)} {i : Fin (n + 1)} {s t : Side}
  {a b c : Tag n}

def InPrefix (k : Fin (n + 2)) (p : (graph n).Walk (.inl a) (.inl b)) : Prop :=
  ∀ e, Sum.inr e ∈ p.support → column e.right ≤ k.val

theorem InPrefix.tag_le {p : (graph n).Walk (.inl .source) (.inl b)}
    (hp : InPrefix k p) (a : Tag n) (ha : Sum.inl a ∈ p.support) : column a ≤ k.val := by
  by_cases h : a = .source
  · subst a
    exact Nat.zero_le _
  obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp ha
  obtain ⟨_, hq, q, rfl⟩ := Walk.exists_eq_cons_of_ne (by simp [Ne.symm h]) q
  obtain ⟨x, u, hx, he⟩ := Walk.exists_cons_eq_concat hq q
  rcases x with x | e
  · cases hx
  have hr := hp e (by rw [he]; simp)
  rcases hx with rfl | rfl
  · refine le_trans ?_ hr
    cases e with
    | rail i s => simp [Edge.left, Edge.right]
    | rung j => exact le_rfl
  · exact hr

theorem inPrefix_iff_tags {p : (graph n).Walk (.inl .source) (.inl b)} (hp : p.IsPath) :
    InPrefix k p ↔ ∀ a : Tag n, Sum.inl a ∈ p.support → column a ≤ k.val := by
  refine ⟨InPrefix.tag_le, fun h e he => h e.right ?_⟩
  rcases subdivision_traversed hp he with hs | hs
  · exact hs.support_subset (step e).end_mem_support
  · exact hs.support_subset (step e).reverse.start_mem_support

theorem InPrefix.append {p : (graph n).Walk (.inl a) (.inl b)}
    {q : (graph n).Walk (.inl b) (.inl c)} (hp : InPrefix k p) (hq : InPrefix k q) :
    InPrefix k (p.append q) := by
  intro e he
  exact ((Walk.mem_support_append_iff _ _).mp he).elim (hp e) (hq e)

theorem InPrefix.bypass {p : (graph n).Walk (.inl a) (.inl b)} (hp : InPrefix k p) :
    InPrefix k p.bypass :=
  fun e he => hp e (p.support_bypass_subset_support he)

theorem InPrefix.last (p : (graph n).Walk (.inl a) (.inl b)) :
    InPrefix (Fin.last (n + 1)) p := by
  intro e _
  cases e.right <;> simp [column]

theorem InPrefix.append_rail {q : (graph n).Walk (.inl a) (.inl (Edge.rail i s).left)}
    (hq : InPrefix i.castSucc q) : InPrefix i.succ (q.append (step (.rail i s))) := by
  apply InPrefix.append
  · exact fun e he => (hq e he).trans i.castSucc_lt_succ.le
  · intro e he
    have heq : e = .rail i s := by simpa [step] using he
    subst e
    simp [Edge.right]

theorem exists_prefix_walk (k : Fin (n + 2)) (s : Side) :
    ∃ p : (graph n).Walk (.inl .source) (.inl (tag k s)), InPrefix k p := by
  induction k using Fin.induction with
  | zero => exact ⟨.nil, by simp [InPrefix]⟩
  | succ i ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨_, InPrefix.append_rail (s := s) hq⟩

theorem exists_gate_walk (C : DiskChain n) (k : Fin (n + 2)) (s t : Side) (hst : s ≠ t) :
    ∃ p : (graph n).Path (.inl (tag k s)) (.inl (tag k t)),
      InPrefix k p.val ∧ walkCost (cost C.weight) p.val = C.g k := by
  cases k using Fin.cases with
  | zero => exact ⟨⟨.nil, .nil⟩, by simp [InPrefix], by simp⟩
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last, tag_last]
      exact ⟨⟨.nil, .nil⟩, by simp [InPrefix], by simp⟩
    | cast j =>
      rw [tag_gate, tag_gate]
      have inc (u : Side) : (graph n).Adj (.inl (.gate j u)) (.inr (.rung j)) := by
        cases u
        · exact Or.inl rfl
        · exact Or.inr rfl
      refine ⟨⟨.cons (inc s) (.cons (inc t).symm .nil), by simp [hst]⟩, ?_, ?_⟩
      · simp [InPrefix, Edge.right, column]
      · simp [cost, add_halves, DiskChain.weight]

theorem inPrefix_before_rail {q : (graph n).Walk (.inl .source) (.inl (Edge.rail i s).left)}
    (hp : (q.append (step (.rail i s))).IsPath) : InPrefix i.castSucc q := by
  refine (inPrefix_iff_tags hp.of_append_left).mpr ?_
  intro a ha
  by_contra! hlt
  obtain ⟨u, v, hu, _, heq⟩ := hp.of_append_left.mem_support_iff_exists_append.mp ha
  obtain ⟨t, ht, _⟩ := existsUnique_rail hu i (Nat.zero_le _) hlt
  have hq : Sum.inr (.rail i t) ∈ q.support := by simp [heq, ht]
  have hts : t = s := (existsUnique_rail hp i (Nat.zero_le _) (by simp [Edge.right])).unique
    (by simp [hq]) (by simp [step])
  subst t
  exact hp.ne_of_mem_support_of_append (by simp) hq (by simp [step]) rfl

private theorem final_gate_cost (C : DiskChain n)
    {r : (graph n).Walk (.inl (tag i.succ t)) (.inl (tag i.succ s))}
    (hr : r.IsPath) (hb : InPrefix i.succ r) (ha : Sum.inr (.rail i t) ∉ r.support) :
    walkCost (cost C.weight) r = if t = s then 0 else C.g i.succ := by
  by_cases hts : t = s
  · subst t
    simp [(Walk.isPath_iff_nil.mp hr).eq_nil]
  rw [ite_eq_right hts]
  cases i using Fin.lastCases with
  | last =>
    clear hb ha
    revert r
    rw [Fin.succ_last, tag_last, tag_last, C.g_last]
    intro r hr
    rw [(Walk.isPath_iff_nil.mp hr).eq_nil, walkCost_nil]
  | cast j =>
    obtain ⟨x, h, r, rfl⟩ := Walk.exists_eq_cons_of_ne (by simp [hts]) r
    rcases x with x | e
    · cases h
    have he : e = .rung j := by
      rcases gate_incident j t h with rfl | he | rfl
      · exact (ha (by simp)).elim
      · exact he
      · have hle := hb (.rail j.succ t) (by simp)
        simp [Edge.right] at hle
    subst e
    obtain ⟨y, k, r, rfl⟩ := Walk.exists_eq_cons_of_ne (by simp) r
    rcases y with v | e
    · have hv : v = tag j.castSucc.succ t ∨ v = tag j.castSucc.succ s := by
        rw [tag_gate, tag_gate]
        cases t <;> cases s <;> first | exact (hts rfl).elim | exact k | exact Or.symm k
      rcases hv with rfl | rfl
      · exact (((Walk.cons_isPath_iff _ _).mp hr).2
          (List.mem_cons_of_mem _ r.start_mem_support)).elim
      · rw [(Walk.isPath_iff_nil.mp hr.of_cons.of_cons).eq_nil]
        simp [cost, add_halves, DiskChain.weight]
    · cases k

theorem prefix_path_split (C : DiskChain n)
    {p : (graph n).Walk (.inl .source) (.inl (tag i.succ s))}
    (hp : p.IsPath) (hb : InPrefix i.succ p) :
    ∃ (t : Side) (q : (graph n).Walk (.inl .source) (.inl (tag i.castSucc t))),
      InPrefix i.castSucc q ∧ walkCost (cost C.weight) p =
        walkCost (cost C.weight) q + C.rail i t + (if t = s then 0 else C.g i.succ) := by
  obtain ⟨t, ⟨q, r, he⟩, _⟩ := one_forward_rail hp i (Nat.zero_le _) (by simp)
  rw [he] at hp hb ⊢
  have hr : InPrefix i.succ r := fun e hm => hb e (by simp [hm])
  have ha : Sum.inr (.rail i t) ∉ r.support := fun hm =>
    hp.ne_of_mem_support_of_append (by simp) (by simp [step]) hm rfl
  refine ⟨t, q, inPrefix_before_rail hp.of_append_left, ?_⟩
  rw [walkCost_append, walkCost_append, walkCost_step]
  exact congrArg (_ + ·) (final_gate_cost C hp.of_append_right hr ha)

end DelaunayChains.SaturatedGates
