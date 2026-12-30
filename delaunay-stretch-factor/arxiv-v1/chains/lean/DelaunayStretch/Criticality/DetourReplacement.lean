module

public import DelaunayStretch.Criticality.DetourPortion

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side

@[simp] theorem walkCost_copy {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (w : V → V → ℝ) (p : G.Walk a b) (ha : a = c) (hb : b = d) :
    walkCost w (p.copy ha hb) = walkCost w p := by
  rw [walkCost, SimpleGraph.Walk.darts_copy]
  rfl

namespace Ladder

variable {n m : ℕ}

theorem cost_comm (w : Edge n → ℝ) (a b : Node n) : cost w a b = cost w b a := by
  cases a <;> cases b <;> rfl

theorem mem_support_step (e : Edge n) : Sum.inr e ∈ (step e).support := by
  simp [step]

def crossGate (l : Fin (n + 2)) :
    (graph n).Walk (.inl (tag l upper)) (.inl (tag l lower)) := by
  cases l using Fin.cases with
  | zero => exact .nil
  | succ i =>
    cases i using Fin.lastCases with
    | last => exact SimpleGraph.Walk.nil.copy rfl (by rw [Fin.succ_last, tag_last, tag_last])
    | cast j =>
      exact (step (.rung j)).copy (congrArg Sum.inl (tag_gate j upper).symm)
        (congrArg Sum.inl (tag_gate j lower).symm)

def gateWalk (l : Fin (n + 2)) : (a b : Side) →
    (graph n).Walk (.inl (tag l a)) (.inl (tag l b))
  | upper, upper | lower, lower => .nil
  | upper, lower => crossGate l
  | lower, upper => (crossGate l).reverse

def railWalk (i : Fin (n + 1)) (a t b : Side) :
    (graph n).Walk (.inl (tag i.castSucc a)) (.inl (tag i.succ b)) :=
  ((gateWalk i.castSucc a t).append (step (.rail i t))).append (gateWalk i.succ b t).reverse

theorem exists_walk_of_edge_walks {w : Edge m → ℝ} {v : Edge n → ℝ}
    (hw : ∀ e, 0 ≤ w e) (f : Tag m → Tag n)
    (r : ∀ e : Edge m, (graph n).Walk (.inl (f e.left)) (.inl (f e.right)))
    (hr : ∀ e, walkCost (cost v) (r e) ≤ w e)
    {a b : Tag m} (p : (graph m).Walk (.inl a) (.inl b)) :
    ∃ q : (graph n).Walk (.inl (f a)) (.inl (f b)),
      walkCost (cost v) q ≤ walkCost (cost w) p := by
  induction p using walk_induction with
  | nil => exact ⟨.nil, le_rfl⟩
  | cons a e c ha hc p ih =>
    obtain ⟨q, hq⟩ := ih
    have hs : ∃ s : (graph n).Walk (.inl (f a)) (.inl (f c)), walkCost (cost v) s ≤ w e := by
      obtain rfl | rfl := ha <;> obtain rfl | rfl := hc
      · exact ⟨.nil, hw e⟩
      · exact ⟨r e, hr e⟩
      · exact ⟨(r e).reverse, by rw [walkCost_reverse _ (cost_comm v)]; exact hr e⟩
      · exact ⟨.nil, hw e⟩
    obtain ⟨s, hs⟩ := hs
    refine ⟨s.append q, ?_⟩
    rw [walkCost_append, walkCost_cons, walkCost_cons, ← add_assoc, cost, cost, add_halves]
    exact add_le_add hs hq

end Ladder

namespace DiskChain

variable {n m : ℕ} (C : DiskChain n)

theorem walkCost_crossGate (l : Fin (n + 2)) :
    walkCost (cost C.weight) (crossGate l) = C.g l := by
  cases l using Fin.cases with
  | zero => rw [C.g_zero]; rfl
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [crossGate, Fin.cases_succ, Fin.lastCases_last, walkCost_copy, walkCost_nil,
        Fin.succ_last, C.g_last]
    | cast j =>
      rw [crossGate, Fin.cases_succ, Fin.lastCases_castSucc, walkCost_copy, walkCost_step]
      rfl

theorem walkCost_gateWalk (l : Fin (n + 2)) (a b : Side) :
    walkCost (cost C.weight) (gateWalk l a b) = if a = b then 0 else C.g l := by
  cases a <;> cases b <;>
    simp [gateWalk, walkCost_reverse _ (cost_comm C.weight), C.walkCost_crossGate]

theorem walkCost_railWalk (i : Fin (n + 1)) (a t b : Side) :
    walkCost (cost C.weight) (railWalk i a t b) =
      (if a = t then 0 else C.g i.castSucc) + C.rail i t + (if b = t then 0 else C.g i.succ) := by
  erw [railWalk, walkCost_append, walkCost_append, walkCost_reverse _ (cost_comm C.weight),
    C.walkCost_gateWalk, walkCost_step, C.walkCost_gateWalk]
  rfl

theorem tag_eq_of_pos_eq {l : Fin (n + 2)} {a b : Side}
    (he : C.pos (tag l a) = C.pos (tag l b)) : tag l a = tag l b := by
  cases l using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last, tag_last]
    | cast j =>
      have hne : C.pos (tag j.castSucc.succ upper) ≠ C.pos (tag j.castSucc.succ lower) :=
        dist_pos.mp (C.g_pos j)
      cases a <;> cases b
      · rfl
      · exact (hne he).elim
      · exact (hne he.symm).elim
      · rfl

variable {C : DiskChain n} {z : Fin (n + 2) → Pt}

namespace IsDetourCut

variable {l : Fin (n + 2)} (hc : C.IsDetourCut z l)

def cutTag : Tag n := tag l hc.choose

theorem pos_cutTag : C.pos hc.cutTag = z l := hc.choose_spec.symm

theorem cutTag_eq {t : Side} (ht : z l = C.pos (tag l t)) : hc.cutTag = tag l t :=
  C.tag_eq_of_pos_eq (hc.pos_cutTag.trans ht)

@[simp] theorem cutTag_zero (h₀ : C.IsDetourCut z 0) : h₀.cutTag = .source := rfl

@[simp] theorem cutTag_last (hl : C.IsDetourCut z (Fin.last (n + 1))) :
    hl.cutTag = .sink := tag_last _

end IsDetourCut

namespace DetourBlock

variable {k : Fin n} {s : Side} (B : C.DetourBlock z m)
  (h : C.IsDetourMinimizer k s z) (hne : B.visit 0 ≠ B.visit (Fin.last (m + 1)))

@[simp] theorem originalTag_source : B.originalTag .source = B.first_cut.cutTag := rfl

@[simp] theorem originalTag_sink : B.originalTag .sink = B.last_cut.cutTag := rfl

def edgeReplacement : (e : Edge m) →
    (graph n).Walk (.inl (B.originalTag e.left)) (.inl (B.originalTag e.right))
  | .rail i t =>
    (railWalk (B.diskIdx i) (B.originalSide i.castSucc t) t (B.originalSide i.succ t)).copy
      (congrArg Sum.inl (B.originalTag_tag i.castSucc t).symm)
      (congrArg Sum.inl (B.originalTag_tag i.succ t).symm)
  | .rung j => step (.rung (B.gateIdx j))

theorem walkCost_edgeReplacement_rail (i : Fin (m + 1)) (t : Side) :
    walkCost (cost C.weight) (B.edgeReplacement (.rail i t)) =
      (if B.originalSide i.castSucc t = t then 0 else C.g (B.diskIdx i).castSucc) +
      C.rail (B.diskIdx i) t +
      (if B.originalSide i.succ t = t then 0 else C.g (B.diskIdx i).succ) := by
  rw [edgeReplacement, walkCost_copy, C.walkCost_railWalk]

theorem walkCost_edgeReplacement_rung (j : Fin m) :
    walkCost (cost C.weight) (B.edgeReplacement (.rung j)) = (B.chain h hne).weight (.rung j) :=
  (walkCost_step C.weight (.rung (B.gateIdx j))).trans (B.chain_g h hne j).symm

theorem walkCost_edgeReplacement_le (e : Edge m) :
    walkCost (cost C.weight) (B.edgeReplacement e) ≤ (B.chain h hne).weight e := by
  cases e with
  | rung j => exact (B.walkCost_edgeReplacement_rung h hne j).le
  | rail i t =>
    rw [B.walkCost_edgeReplacement_rail, weight, B.chain_rail_eq]
    refine add_le_add (add_le_add ?_ le_rfl) ?_
    · split
      · exact le_rfl
      · exact C.g_le_tourArc_entrance _
    · split
      · exact le_rfl
      · exact C.g_le_tourArc_exit _

theorem exists_walk_replacement {a b : Tag m} (p : (graph m).Walk (.inl a) (.inl b)) :
    ∃ q : (graph n).Walk (.inl (B.originalTag a)) (.inl (B.originalTag b)),
      walkCost (cost C.weight) q ≤ walkCost (cost (B.chain h hne).weight) p :=
  Ladder.exists_walk_of_edge_walks (B.chain h hne).weight_nonneg B.originalTag
    B.edgeReplacement (B.walkCost_edgeReplacement_le h hne) p

theorem exists_walk_le_P :
    ∃ p : (graph n).Walk (.inl B.first_cut.cutTag) (.inl B.last_cut.cutTag),
      walkCost (cost C.weight) p ≤ (B.chain h hne).P := by
  obtain ⟨p, hp⟩ := Ladder.exists_shortest _ (B.chain h hne).weight_nonneg
  obtain ⟨q, hq⟩ := B.exists_walk_replacement h hne p.val
  exact ⟨q, hq.trans_eq hp⟩

include h

theorem zero_rail_tags (he : B.visit 0 = B.visit (Fin.last (m + 1))) :
    ∃ t, B.first_cut.cutTag = tag (B.diskIdx 0).castSucc t ∧
      B.last_cut.cutTag = tag (B.diskIdx 0).succ t ∧ C.rail (B.diskIdx 0) t = 0 := by
  obtain ⟨hm, t, ha, hb, hr⟩ := B.zero_rail h he
  subst m
  exact ⟨t, B.first_cut.cutTag_eq ha, B.last_cut.cutTag_eq hb, hr⟩

theorem exists_zero_walk (he : B.visit 0 = B.visit (Fin.last (m + 1))) :
    ∃ p : (graph n).Walk (.inl B.first_cut.cutTag) (.inl B.last_cut.cutTag),
      walkCost (cost C.weight) p = 0 := by
  obtain ⟨t, ha, hb, hr⟩ := B.zero_rail_tags h he
  rw [ha, hb]
  exact ⟨step (.rail (B.diskIdx 0) t), (walkCost_step C.weight _).trans hr⟩

end DetourBlock
end DiskChain
end DelaunayStretch
