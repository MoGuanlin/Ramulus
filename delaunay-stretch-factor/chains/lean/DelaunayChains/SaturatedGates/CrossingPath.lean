import DelaunayChains.DiskChain.Ladder

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder SimpleGraph

variable {n : ℕ}

private def rank (s : Side) : Node n → ℕ
  | .inl .source => 0
  | .inl (.gate j t) => 4 * (j.val + 1) + if t = s then 0 else 2
  | .inl .sink => 4 * (n + 1)
  | .inr (.rail i _) => 4 * i.val + 3
  | .inr (.rung j) => 4 * (j.val + 1) + 1

private theorem rank_tag (s t : Side) (i : Fin (n + 2)) :
    4 * i.val ≤ rank s (.inl (tag i t)) ∧ rank s (.inl (tag i t)) ≤ 4 * i.val + 2 := by
  cases i using Fin.cases with
  | zero => simp [rank]
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last]; simp [rank]
    | cast j => rw [tag_gate, rank]; split <;> simp

private def Rises (s : Side) {u v : Node n} (p : (graph n).Walk u v) : Prop :=
  ∀ d ∈ p.darts, rank s d.fst < rank s d.snd

private theorem Rises.append {s : Side} {u v z : Node n} {p : (graph n).Walk u v}
    {q : (graph n).Walk v z} (hp : Rises s p) (hq : Rises s q) : Rises s (p.append q) := by
  intro d hd
  rw [Walk.darts_append, List.mem_append] at hd
  exact hd.elim (hp d) (hq d)

private theorem Rises.simple {s : Side} {u v : Node n} {p : (graph n).Walk u v}
    (hp : Rises s p) : p.IsPath ∧ ∀ a ∈ p.support, rank s u ≤ rank s a := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    simp only [Rises, Walk.darts_cons, List.forall_mem_cons] at hp
    obtain ⟨hs, hle⟩ := ih hp.2
    refine ⟨hs.cons (fun ha => hp.1.not_ge (hle a ha)), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact hp.1.le.trans (hle x hx)

private theorem rises_rail (s t : Side) (i : Fin (n + 1)) : Rises s (step (.rail i t)) := by
  have hl := (rank_tag s t i.castSucc).2
  have hr := (rank_tag s t i.succ).1
  simp [Rises, step]
  change rank s (.inl (tag i.castSucc t)) < 4 * i.val + 3 ∧
    4 * i.val + 3 < rank s (.inl (tag i.succ t))
  simp only [Fin.val_castSucc, Fin.val_succ] at hl hr
  omega

private theorem exists_prefix (s : Side) (i : Fin (n + 2)) :
    ∃ p : (graph n).Walk (.inl .source) (.inl (tag i s)),
      Rises s p ∧ (∀ j : Fin (n + 1), j.succ ≤ i → Sum.inr (.rail j s) ∈ p.support) ∧
      ∀ w, walkCost (cost w) p = railSum w s i := by
  induction i using Fin.induction with
  | zero =>
    exact ⟨.nil, by simp [Rises], fun j hj => ((Fin.succ_pos j).not_ge hj).elim,
      by simp [railSum]⟩
  | succ i ih =>
    obtain ⟨p, hp, hm, hc⟩ := ih
    refine ⟨p.append (step (.rail i s)), hp.append (rises_rail s s i), ?_, fun w => ?_⟩
    · intro j hj
      apply (Walk.mem_support_append_iff _ _).mpr
      rcases (Fin.succ_le_succ_iff.mp hj).eq_or_lt with rfl | hlt
      · exact .inr (.tail _ (.head _))
      · exact .inl (hm j (Fin.succ_le_castSucc_iff.mpr hlt))
    erw [walkCost_append, hc, walkCost_step]
    exact (Fin.partialSum_succ _ i).symm

theorem exists_full_rail_path (s : Side) :
    ∃ p : (graph n).Path (.inl .source) (.inl .sink),
      (∀ i, Sum.inr (.rail i s) ∈ p.val.support) ∧
      ∀ w, walkCost (cost w) p.val = railSum w s (Fin.last (n + 1)) := by
  have h := exists_prefix s (Fin.last (n + 1))
  rw [tag_last] at h
  obtain ⟨p, hp, hm, hc⟩ := h
  exact ⟨⟨p, hp.simple.1⟩, fun i => hm i (Fin.le_last _), hc⟩

private theorem exists_suffix (s t : Side) (i : Fin (n + 2)) :
    ∃ q : (graph n).Walk (.inl (tag i t)) (.inl .sink),
      Rises s q ∧ ∀ w, walkCost (cost w) q = railSum w t (Fin.last (n + 1)) - railSum w t i := by
  induction i using Fin.reverseInduction with
  | last => rw [tag_last]; exact ⟨.nil, by simp [Rises], by simp⟩
  | cast i ih =>
    obtain ⟨q, hq, hc⟩ := ih
    refine ⟨(step (.rail i t)).append q, (rises_rail s t i).append hq, fun w => ?_⟩
    erw [walkCost_append, walkCost_step, hc]
    simp only [railSum, Fin.partialSum_succ]
    abel

theorem exists_crossing_path (j : Fin n) (s t : Side) (hst : s ≠ t) :
    ∃ p : (graph n).Path (.inl .source) (.inl .sink),
      Sum.inr (.rung j) ∈ p.val.support ∧
      ∀ w, walkCost (cost w) p.val = railSum w s j.castSucc.succ + w (.rung j) +
        (railSum w t (Fin.last (n + 1)) - railSum w t j.castSucc.succ) := by
  have inc (a : Side) : (graph n).Adj (.inl (.gate j a)) (.inr (.rung j)) := by
    cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  let m := Walk.cons (inc s) (.cons (inc t).symm .nil)
  have hm : Rises s m := by simp [Rises, m, rank, Ne.symm hst]
  have h₁ := exists_prefix s j.castSucc.succ
  have h₂ := exists_suffix s t j.castSucc.succ
  rw [tag_gate] at h₁ h₂
  obtain ⟨p, hp, _, cp⟩ := h₁
  obtain ⟨q, hq, cq⟩ := h₂
  refine ⟨⟨(p.append m).append q, ((hp.append hm).append hq).simple.1⟩, ?_, fun w => ?_⟩
  · simp [Walk.mem_support_append_iff, m]
  · simp only [walkCost_append, cp, cq]
    simp [m, cost, add_halves]

end DelaunayChains.SaturatedGates
