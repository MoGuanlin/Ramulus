import DelaunayChains.DiskChain.Ladder

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side SimpleGraph

variable {n : ℕ} {a b : Tag n} {e : Edge n}

private theorem incidences (h : (graph n).Adj (.inl a) (.inr e))
    (k : (graph n).Adj (.inr e) (.inl b)) (hne : a ≠ b) :
    (a = e.left ∧ b = e.right) ∨ (a = e.right ∧ b = e.left) := by
  rcases h with ha | ha <;> rcases k with hb | hb
  · exact (hne (ha.trans hb.symm)).elim
  · exact .inl ⟨ha, hb⟩
  · exact .inr ⟨ha, hb⟩
  · exact (hne (ha.trans hb.symm)).elim

theorem subdivision_traversed {p : (graph n).Walk (.inl a) (.inl b)}
    (hp : p.IsPath) (he : Sum.inr e ∈ p.support) :
    (step e).IsSubwalk p ∨ (step e).reverse.IsSubwalk p := by
  obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp he
  obtain ⟨_, h, q', rfl⟩ := Walk.exists_eq_cons_of_ne (by simp) q
  obtain ⟨u, q, h, heq⟩ := Walk.exists_cons_eq_concat h q'
  rw [heq, Walk.concat_append] at hp ⊢
  obtain ⟨v, k, r, rfl⟩ := Walk.exists_eq_cons_of_ne (by simp) r
  rcases u with u | u
  · rcases v with v | v
    · have hne : u ≠ v := by
        rintro rfl
        exact ((Walk.cons_isPath_iff _ _).mp hp.of_append_right).2 (by simp)
      rcases incidences h k hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨q, r, Walk.append_assoc q (step e) r⟩
      · exact Or.inr ⟨q, r, Walk.append_assoc q (step e).reverse r⟩
    · cases k
  · cases h

def column : Tag n → ℕ
  | .source => 0
  | .gate j _ => j.val + 1
  | .sink => n + 1

@[simp] theorem column_tag (i : Fin (n + 2)) (s : Side) : column (tag i s) = i.val := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last]; rfl
    | cast j => rw [tag_gate]; rfl

private def shore (i : Fin (n + 1)) (v : Tag n) : ℕ :=
  if column v ≤ i.val then 0 else 1

private theorem edge_parity (i : Fin (n + 1)) (e : Edge n) :
    (shore i e.left + shore i e.right + (if e = .rail i upper then 1 else 0) +
      (if e = .rail i lower then 1 else 0)) % 2 = 0 := by
  cases e with
  | rung j =>
    simp [shore, Edge.left, Edge.right, column]
    split <;> decide
  | rail k s =>
    cases s <;> simp [shore, Edge.left, Edge.right] <;> split_ifs <;> omega

private theorem cut_parity (i : Fin (n + 1))
    {p : (graph n).Walk (.inl a) (.inl b)}
    (hp : p.IsPath) :
    (shore i a + shore i b + p.support.count (.inr (.rail i upper)) +
      p.support.count (.inr (.rail i lower))) % 2 = 0 := by
  induction hlen : p.length using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    cases p with
    | nil => simp; omega
    | @cons _ u _ h r =>
      rcases u with u | e
      · cases h
      cases r with
      | @cons _ v _ k q =>
        rcases v with v | v
        · have hne : a ≠ v := by
            rintro rfl
            exact ((Walk.cons_isPath_iff _ _).mp hp).2 (by simp)
          have hq := ih q.length (by simp at hlen; omega) hp.of_cons.of_cons rfl
          have he := edge_parity i e
          simp only [Walk.support_cons, List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte,
            add_zero, Sum.inr.injEq]
          rcases incidences h k hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · cases k

section Cut

variable {p : (graph n).Walk (.inl a) (.inl b)}

theorem rail_crossing_count (hp : p.IsPath) (i : Fin (n + 1))
    (ha : column a ≤ i.val) (hb : i.val < column b) :
    p.support.count (.inr (.rail i upper)) + p.support.count (.inr (.rail i lower)) = 1 := by
  have h := cut_parity i hp
  simp only [shore, ha, ↓reduceIte, not_le.mpr hb] at h
  have hu := List.nodup_iff_count_le_one.mp hp.support_nodup (.inr (.rail i upper))
  have hl := List.nodup_iff_count_le_one.mp hp.support_nodup (.inr (.rail i lower))
  omega

theorem existsUnique_rail (hp : p.IsPath) (i : Fin (n + 1))
    (ha : column a ≤ i.val) (hb : i.val < column b) :
    ∃! s, Sum.inr (.rail i s) ∈ p.support := by
  have h := rail_crossing_count hp i ha hb
  by_cases hu : Sum.inr (.rail i upper) ∈ p.support
  · have hpos := List.count_pos_iff.mpr hu
    refine ⟨upper, hu, ?_⟩
    rintro (_ | _) ht
    · rfl
    · have := List.count_pos_iff.mpr ht
      omega
  · have hz := List.count_eq_zero.mpr hu
    refine ⟨lower, List.count_pos_iff.mp (by omega), ?_⟩
    rintro (_ | _) ht
    · exact (hu ht).elim
    · rfl

theorem one_forward_rail (hp : p.IsPath) (i : Fin (n + 1))
    (ha : column a ≤ i.val) (hb : i.val < column b) :
    ∃ s, (step (.rail i s)).IsSubwalk p ∧
      ∀ t, Sum.inr (.rail i t) ∈ p.support ↔ t = s := by
  obtain ⟨s, hs, huniq⟩ := existsUnique_rail hp i ha hb
  refine ⟨s, ?_, fun t => ⟨huniq t, by rintro rfl; exact hs⟩⟩
  rcases subdivision_traversed hp hs with h | ⟨q, r, rfl⟩
  · exact h
  have hq := hp.of_append_left
  obtain ⟨t, ht, _⟩ := existsUnique_rail hq.of_append_left i ha (by simp [Edge.right])
  have hts := huniq t (by simp [ht])
  subst t
  exact (hq.ne_of_mem_support_of_append (by simp) ht (by simp [step]) rfl).elim

end Cut

theorem terminal_forward (p : (graph n).Path (.inl .source) (.inl .sink)) (i : Fin (n + 1)) :
    ∃ s, (step (.rail i s)).IsSubwalk p.val ∧
      ∀ t, Sum.inr (.rail i t) ∈ p.val.support ↔ t = s :=
  one_forward_rail p.property i (Nat.zero_le _) i.isLt

theorem subwalk_columns (p : (graph n).Path (.inl .source) (.inl .sink))
    {q : (graph n).Walk (.inl a) (.inl b)} (hq : q.IsSubwalk p.val) :
    column a ≤ column b := by
  by_contra! hlt
  have ha : column a ≤ n + 1 := by cases a <;> simp [column]
  let i : Fin (n + 1) := ⟨column b, hlt.trans_le ha⟩
  obtain ⟨u, v, heq⟩ := hq
  have hp := p.property
  rw [heq] at hp
  obtain ⟨s, hs, _⟩ := existsUnique_rail hp.of_append_left.of_append_left i (Nat.zero_le _) hlt
  obtain ⟨t, ht, _⟩ := existsUnique_rail hp.of_append_right i le_rfl i.isLt
  have hst : s = t := (existsUnique_rail hp i (Nat.zero_le _) i.isLt).unique
    (by simp [hs]) (by simp [ht])
  subst t
  exact hp.ne_of_mem_support_of_append (by simp) (by simp [hs]) ht rfl

theorem subwalk_edge_bounds (p : (graph n).Path (.inl .source) (.inl .sink))
    {q : (graph n).Walk (.inl a) (.inl b)} (hq : q.IsSubwalk p.val)
    (he : Sum.inr e ∈ q.support) :
    column a ≤ column e.left ∧ column e.right ≤ column b := by
  have ends : Sum.inl e.left ∈ q.support ∧ Sum.inl e.right ∈ q.support := by
    rcases subdivision_traversed (Walk.isPath_of_isSubwalk hq p.property) he with h | h
    · exact ⟨h.support_subset (step e).start_mem_support, h.support_subset (step e).end_mem_support⟩
    · exact ⟨h.support_subset (step e).reverse.end_mem_support,
        h.support_subset (step e).reverse.start_mem_support⟩
  constructor
  · obtain ⟨_, _, h⟩ := Walk.mem_support_iff_exists_append.mp ends.1
    exact subwalk_columns p ((Walk.isSubwalk_of_append_left h).trans hq)
  · obtain ⟨_, _, h⟩ := Walk.mem_support_iff_exists_append.mp ends.2
    exact subwalk_columns p ((Walk.isSubwalk_of_append_right h).trans hq)

end DelaunayChains.SaturatedGates
