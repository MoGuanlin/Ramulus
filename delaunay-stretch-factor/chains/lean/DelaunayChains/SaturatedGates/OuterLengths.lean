import DelaunayChains.SaturatedGates.MaximizerBalance

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder SimpleGraph

variable {n : ℕ} (C : DiskChain n) (j : Fin n) (s : Side)

def outerPrefix : ℝ := railSum C.weight s j.castSucc.castSucc

def outerSuffix : ℝ :=
  railSum C.weight s (Fin.last (n + 1)) - railSum C.weight s j.succ.succ

theorem railSum_last_eq_outer :
    railSum C.weight s (Fin.last (n + 1)) =
      outerPrefix C j s + (C.rail j.castSucc s + C.rail j.succ s) + outerSuffix C j s := by
  rw [outerPrefix, outerSuffix, railSum_succ, Fin.castSucc_succ, railSum_succ]
  abel

theorem outer_lengths_pos {l r : Fin n} (hl : l.succ = j.castSucc) (hr : r.castSucc = j.succ) :
    0 < outerPrefix C j s ∧ 0 < outerSuffix C j s := by
  have hmono : Monotone (railSum C.weight s) := by
    refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    rw [railSum_succ]
    exact le_add_of_nonneg_right (C.weight_nonneg (.rail i s))
  constructor
  · have hi : (0 : Fin (n + 1)).succ ≤ j.castSucc.castSucc := by
      rw [← hl, Fin.castSucc_succ]
      exact Fin.succ_le_succ_iff.mpr (Fin.zero_le _)
    refine lt_of_lt_of_le ?_ (hmono hi)
    rw [railSum_succ, Fin.castSucc_zero, railSum, Fin.partialSum_zero, zero_add]
    exact first_positive_pair C s
  · have hi : j.succ.succ ≤ (Fin.last n).castSucc := by
      rw [← hr, ← Fin.castSucc_succ]
      exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)
    apply sub_pos.mpr
    refine lt_of_le_of_lt (hmono hi) ?_
    rw [← Fin.succ_last, railSum_succ]
    exact lt_add_of_pos_right _ (last_positive_pair C s)

def InSuffix {a b : Tag n} (k : Fin (n + 2)) (p : (graph n).Walk (.inl a) (.inl b)) : Prop :=
  ∀ e, Sum.inr e ∈ p.support → k.val ≤ column e.left

structure OuterMinima (a b : ℝ) : Prop where
  prefix_le : ∀ q : (graph n).Walk (.inl .source) (.inl (tag j.castSucc.castSucc s)),
    InPrefix j.castSucc.castSucc q → a ≤ walkCost (cost C.weight) q
  suffix_le : ∀ r : (graph n).Walk (.inl (tag j.succ.succ s)) (.inl .sink),
    InSuffix j.succ.succ r → b ≤ walkCost (cost C.weight) r
  attained : ∃ p : (graph n).Path (.inl .source) (.inl .sink),
    (∀ i, Sum.inr (.rail i s) ∈ p.val.support) ∧
    (∀ k, Sum.inr (.rung k) ∉ p.val.support) ∧
    ∃ q r, p.val = (q.append (railPair j s)).append r ∧
      walkCost (cost C.weight) q = a ∧ walkCost (cost C.weight) r = b

variable {C}

theorem Balanced.outerMinima (h : Balanced C) :
    OuterMinima C j s (outerPrefix C j s) (outerSuffix C j s) := by
  obtain ⟨p, hp, hm, hg⟩ := h.exists_shortest_rail_path s
  obtain ⟨t, ht⟩ := same_side_of_avoids p j (hg j)
  have hst : s = t :=
    (existsUnique_rail p.property j.castSucc (Nat.zero_le _) j.castSucc.isLt).unique
      (hm _) (ht.support_subset (.tail _ (.head _)))
  subst t
  obtain ⟨q, r, he⟩ := ht
  have hq : InPrefix j.castSucc.castSucc q := (railPair_outer_columns p he).1
  rw [he] at hp
  have ha : walkCost (cost C.weight) q = outerPrefix C j s := by
    rw [← Walk.append_assoc] at hp
    exact (prefixDist_eq_of_shortest_append (s := s) hq hp).symm.trans (h.prefixDist_eq _ _)
  have hb : walkCost (cost C.weight) r = outerSuffix C j s := by
    rw [walkCost_append, walkCost_append, walkCost_railPair, ha, h.P_eq s,
      railSum_last_eq_outer C j s] at hp
    exact add_left_cancel hp
  refine ⟨fun q' _ => ?_, fun r' _ => ?_, p, hm, hg, q, r, he, ha, hb⟩
  · have hle : C.P ≤ walkCost (cost C.weight) ((q'.append (railPair j s)).append r) :=
      pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) _
    simpa only [← hp, walkCost_append, add_le_add_iff_right, ha] using hle
  · have hle : C.P ≤ walkCost (cost C.weight) ((q.append (railPair j s)).append r') :=
      pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) _
    simpa only [← hp, walkCost_append, add_le_add_iff_left, hb] using hle

variable {j s} {a b : ℝ}

theorem OuterMinima.isLeast (h : OuterMinima C j s a b) :
    IsLeast {d | ∃ q : (graph n).Walk (.inl .source) (.inl (tag j.castSucc.castSucc s)),
      InPrefix j.castSucc.castSucc q ∧ walkCost (cost C.weight) q = d} a ∧
    IsLeast {d | ∃ r : (graph n).Walk (.inl (tag j.succ.succ s)) (.inl .sink),
      InSuffix j.succ.succ r ∧ walkCost (cost C.weight) r = d} b := by
  obtain ⟨p, _, _, q, r, he, ha, hb⟩ := h.attained
  obtain ⟨hq, hr⟩ := railPair_outer_columns p he
  refine ⟨⟨⟨q, hq, ha⟩, ?_⟩, ⟨⟨r, hr, hb⟩, ?_⟩⟩
  · rintro _ ⟨q', hq', rfl⟩
    exact h.prefix_le q' hq'
  · rintro _ ⟨r', hr', rfl⟩
    exact h.suffix_le r' hr'

theorem OuterMinima.bounds (h : OuterMinima C j s a b)
    (p : (graph n).Path (.inl .source) (.inl .sink))
    {q : (graph n).Walk (.inl .source) (.inl (tag j.castSucc.castSucc s))}
    {r : (graph n).Walk (.inl (tag j.succ.succ s)) (.inl .sink)}
    (he : p.val = (q.append (railPair j s)).append r) :
    a ≤ walkCost (cost C.weight) q ∧ b ≤ walkCost (cost C.weight) r := by
  obtain ⟨hq, hr⟩ := railPair_outer_columns p he
  exact ⟨h.prefix_le q hq, h.suffix_le r hr⟩

end DelaunayChains.SaturatedGates
