import DelaunayChains.SaturatedGates.ForwardPath
import DelaunayChains.SaturatedGates.RaisedWedge

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side SimpleGraph

variable {n : ℕ} {i : Fin (n + 1)} {l r : Fin n}

theorem rung_iff_switch (p : (graph n).Path (.inl .source) (.inl .sink))
    {j : Fin n} {s t : Side} (hs : Sum.inr (.rail j.castSucc s) ∈ p.val.support)
    (ht : Sum.inr (.rail j.succ t) ∈ p.val.support) :
    Sum.inr (.rung j) ∈ p.val.support ↔ s ≠ t := by
  have left {u} (hu : Sum.inr (.rail j.castSucc u) ∈ p.val.support) : s = u :=
    (existsUnique_rail p.property j.castSucc (Nat.zero_le _) j.castSucc.isLt).unique hs hu
  have right {u} (hu : Sum.inr (.rail j.succ u) ∈ p.val.support) : t = u :=
    (existsUnique_rail p.property j.succ (Nat.zero_le _) j.succ.isLt).unique ht hu
  constructor
  · intro hg
    have across {a b : Tag n} (ha : j.val < column a) (hb : column b ≤ j.val + 1)
        (hne : a ≠ b) {v : (graph n).Walk (.inl a) (.inl b)} (hv : v.IsSubwalk p.val) :
        s ≠ t := by
      obtain ⟨q, u, he⟩ := hv
      have hp := p.property
      rw [he] at hp
      obtain ⟨s', hq, hs'⟩ := one_forward_rail hp.of_append_left.of_append_left
        j.castSucc (Nat.zero_le _) ha
      obtain ⟨t', hu, ht'⟩ := one_forward_rail hp.of_append_right j.succ hb j.succ.isLt
      have h₁ : s = s' := left (by simp [he, (hs' s').mpr rfl])
      have h₂ : t = t' := right (by simp [he, (ht' t').mpr rfl])
      subst s' t'
      rintro rfl
      let x : Node n := .inl (tag j.castSucc.succ s)
      have hx : x ∈ q.support := hq.support_subset (step _).end_mem_support
      have hy : x ∈ u.support := hu.support_subset (step _).start_mem_support
      have hxb : x = .inl b := by
        by_contra h
        exact hp.ne_of_mem_support_of_append h (by simp [hx]) hy rfl
      rw [← Walk.append_assoc] at hp
      have hxa : x = .inl a := by
        by_contra h
        exact hp.ne_of_mem_support_of_append h hx (by simp [hy]) rfl
      exact hne (Sum.inl.inj (hxa.symm.trans hxb))
    rcases subdivision_traversed p.property hg with h | h <;>
      exact across (Nat.lt_succ_self _) le_rfl (by intro he; cases he) h
  · intro hst
    by_contra hg
    obtain ⟨u, hu⟩ := same_side_of_avoids p j hg
    have h₁ : s = u := left (hu.support_subset (.tail _ (.head _)))
    have h₂ : t = u := right (hu.support_subset (.tail _ (.tail _ (.tail _ (.head _)))))
    exact hst (h₁.trans h₂.symm)

theorem wedge_switches (hl : l.succ = i) (hr : r.castSucc = i)
    (p : (graph n).Path (.inl .source) (.inl .sink))
    (hm : Sum.inr (.rail i upper) ∈ p.val.support) :
    (Sum.inr (.rung l) ∈ p.val.support ↔ Sum.inr (.rail l.castSucc lower) ∈ p.val.support) ∧
    (Sum.inr (.rung r) ∈ p.val.support ↔ Sum.inr (.rail r.succ lower) ∈ p.val.support) := by
  obtain ⟨s, _, hs⟩ := terminal_forward p l.castSucc
  obtain ⟨t, _, ht⟩ := terminal_forward p r.succ
  have hL : Sum.inr (.rail l.succ upper) ∈ p.val.support := hl.symm ▸ hm
  have hR : Sum.inr (.rail r.castSucc upper) ∈ p.val.support := hr.symm ▸ hm
  rw [rung_iff_switch p ((hs s).mpr rfl) hL, rung_iff_switch p hR ((ht t).mpr rfl), hs, ht]
  exact ⟨by cases s <;> simp, by cases t <;> simp⟩

theorem walkCost_eq_sum_edges (w : Edge n → ℝ) {a b : Tag n}
    {p : (graph n).Walk (.inl a) (.inl b)} (hp : p.IsPath) :
    walkCost (cost w) p = ∑ e, if Sum.inr e ∈ p.support then w e else 0 := by
  induction hlen : p.length using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    cases p with
    | nil => simp
    | @cons _ u _ h r =>
      rcases u with u | e
      · cases h
      cases r with
      | @cons _ v _ k q =>
        rcases v with v | v
        · have he := ((Walk.cons_isPath_iff _ _).mp hp.of_cons).2
          have hq := ih q.length (by simp at hlen; omega) hp.of_cons.of_cons rfl
          have term (f : Edge n) :
              (if Sum.inr f ∈ (Walk.cons h (.cons k q)).support then w f else 0) =
                (if f = e then w f else 0) + (if Sum.inr f ∈ q.support then w f else 0) := by
            by_cases hf : f = e
            · subst f; simp [he]
            · simp [hf]
          simp_rw [term]
          rw [Finset.sum_add_distrib, walkCost_cons, walkCost_cons, hq]
          simp [cost, ← add_assoc, add_halves]
        · cases k

namespace RaisedCompetitor

variable {C A : DiskChain n} {s : ℝ}

theorem walkCost_change (h : RaisedCompetitor C i l r s A) (hl : l.succ = i)
    (hr : r.castSucc = i) (p : (graph n).Path (.inl .source) (.inl .sink))
    (hm : Sum.inr (.rail i upper) ∈ p.val.support) :
    walkCost (cost A.weight) p.val - walkCost (cost C.weight) p.val =
      (if Sum.inr (.rail l.castSucc lower) ∈ p.val.support then
        A.weight (.rail l.castSucc lower) + A.weight (.rung l) -
          (C.weight (.rail l.castSucc lower) + C.weight (.rung l)) else 0) +
      (if Sum.inr (.rail r.succ lower) ∈ p.val.support then
        A.weight (.rail r.succ lower) + A.weight (.rung r) -
          (C.weight (.rail r.succ lower) + C.weight (.rung r)) else 0) := by
  let d (e : Edge n) := if Sum.inr e ∈ p.val.support then A.weight e - C.weight e else 0
  let E : Finset (Edge n) := {.rail l.castSucc lower, .rung l, .rail r.succ lower, .rung r}
  have hsum : walkCost (cost A.weight) p.val - walkCost (cost C.weight) p.val = ∑ e, d e := by
    rw [walkCost_eq_sum_edges _ p.property, walkCost_eq_sum_edges _ p.property,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : Sum.inr e ∈ p.val.support <;> simp [d, he]
  have hout (e : Edge n) (_ : e ∈ Finset.univ) (he : e ∉ E) : d e = 0 := by
    simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at he
    obtain ⟨hleft, hlg, hright, hrg⟩ := he
    unfold d
    split
    next hmem =>
      have hi : e ≠ .rail i lower := by
        rintro rfl
        have := (existsUnique_rail p.property i (Nat.zero_le _) i.isLt).unique hm hmem
        cases this
      exact sub_eq_zero.mpr (h.weight_eq e hi hleft hright hlg hrg)
    · rfl
  obtain ⟨hL, hR⟩ := wedge_switches hl hr p hm
  have hlr : l.castSucc < r.castSucc := l.castSucc_lt_succ.trans_eq (hl.trans hr.symm)
  have hg : l ≠ r := (Fin.castSucc_lt_castSucc_iff.mp hlr).ne
  have hd := (hlr.trans r.castSucc_lt_succ).ne
  rw [hsum, ← Finset.sum_subset (Finset.subset_univ E) hout]
  simp [E, d, hg, hd, hL, hR]
  split_ifs <;> abel

theorem walkCost_compare (h : RaisedCompetitor C i l r s A) (hl : l.succ = i)
    (hr : r.castSucc = i) (p : (graph n).Path (.inl .source) (.inl .sink))
    (hm : Sum.inr (.rail i upper) ∈ p.val.support) :
    walkCost (cost C.weight) p.val ≤ walkCost (cost A.weight) p.val ∧
      (walkCost (cost C.weight) p.val < walkCost (cost A.weight) p.val ↔
        Sum.inr (.rail l.castSucc lower) ∈ p.val.support ∨
        Sum.inr (.rail r.succ lower) ∈ p.val.support) := by
  rw [← sub_nonneg, ← sub_pos, h.walkCost_change hl hr p hm]
  have hL := sub_pos.mpr h.left_pair
  have hR := sub_pos.mpr h.right_pair
  split_ifs <;> simp [*, hL.le, hR.le, add_pos hL hR, (add_pos hL hR).le]

end RaisedCompetitor

end DelaunayChains.SaturatedGates
