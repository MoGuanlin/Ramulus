module

public import DelaunayChains.MaximalChain.AlignedOrder
import DelaunayChains.ChainReduction.LadderComparison

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set
open scoped Real

variable {n m : ℕ} {p q : Fin (n + 2)}

theorem exists_ladder_walk_lift {V : Type*} {G : SimpleGraph V} {w : Edge m → ℝ}
    (hw : ∀ e, 0 ≤ w e) (f : Tag m → V) (d : V → V → ℝ) (hd : ∀ a b, d a b = d b a)
    (he : ∀ e : Edge m, ∃ u : G.Walk (f e.left) (f e.right), walkCost d u ≤ w e)
    {a b : Tag m} (u : (graph m).Walk (.inl a) (.inl b)) :
    ∃ v : G.Walk (f a) (f b), walkCost d v ≤ walkCost (cost w) u := by
  induction u using Ladder.walk_induction with
  | nil => exact ⟨.nil, le_rfl⟩
  | cons a e c ha hc u ih =>
    have step : ∃ v : G.Walk (f a) (f c), walkCost d v ≤ w e := by
      obtain rfl | rfl := ha <;> obtain rfl | rfl := hc
      · exact ⟨.nil, hw e⟩
      · exact he e
      · obtain ⟨v, hv⟩ := he e
        exact ⟨v.reverse, (walkCost_reverse d hd v).trans_le hv⟩
      · exact ⟨.nil, hw e⟩
    obtain ⟨v, hv⟩ := step
    obtain ⟨v', hv'⟩ := ih
    refine ⟨v.append v', ?_⟩
    rw [walkCost_append, walkCost_cons, walkCost_cons, ← add_assoc, cost, cost, add_halves]
    exact add_le_add hv hv'

theorem chord_le_cap (O : Disk) {l u a b : ℝ} (hu : u ≤ l + 2 * π)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
    dist (O.arcPoint upper a) (O.arcPoint upper b) ≤ O.radius * |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact chord_le_sweep O h (hb.2.trans (hu.trans (add_le_add ha.1 le_rfl)))
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact chord_le_sweep O h (ha.2.trans (hu.trans (add_le_add hb.1 le_rfl)))

variable (C : DiskChain n) (i : Fin (n + 1))

theorem entry_chord_le (s a : Side) :
    dist (C.pos (tag i.castSucc s)) (C.pos (tag i.castSucc a)) ≤
      (C.disk i).radius * |entryArg C i s - entryArg C i a| := by
  obtain ⟨_, _, hmid, _, _, hend⟩ := circular_order C i
  have hcap := hmid.trans ((exitArg_mem C i upper).2.trans hend)
  rw [← entry_point C i s, ← entry_point C i a]
  exact chord_le_cap _ hcap (entryArg_mem C i s) (entryArg_mem C i a)

theorem exit_chord_le (a t : Side) :
    dist (C.pos (tag i.succ a)) (C.pos (tag i.succ t)) ≤
      (C.disk i).radius * |exitArg C i a - exitArg C i t| := by
  obtain ⟨_, _, hmid, _, _, hend⟩ := circular_order C i
  have hcap := hend.trans (add_le_add ((entryArg_mem C i upper).1.trans hmid) le_rfl)
  rw [← exit_point C i a, ← exit_point C i t]
  exact chord_le_cap _ hcap (exitArg_mem C i a) (exitArg_mem C i t)

theorem exists_rail_sweep_walk (hi : i ∈ stripDisks p q) (s t a : Side) :
    ∃ w : (stripGraph p q).Walk (.inl (tag i.castSucc s)) (.inl (tag i.succ t)),
      walkCost (cost C.weight) w ≤ (C.disk i).radius * railSweep C i s t a := by
  obtain ⟨hl, hr⟩ := (mem_stripDisks p q i).mp hi
  have h := i.castSucc_lt_succ.le
  obtain ⟨u, hu⟩ := switch_walk p q C i.castSucc ⟨hl, h.trans hr⟩ s a
  obtain ⟨v, hv⟩ := switch_walk p q C i.succ ⟨hl.trans h, hr⟩ a t
  let rail := stripStep p q (.rail i a) ⟨hl, hr⟩
  refine ⟨(u.append rail).append v, ?_⟩
  erw [walkCost_append, walkCost_append, hu, hv, stripStep_cost, railSweep_length]
  exact add_le_add (add_le_add (entry_chord_le C i s a) le_rfl) (exit_chord_le C i a t)

namespace InteriorStripMin

variable {C : DiskChain n} {s t : Side} {v : Fin (n + 2) → Pt}
  (h : InteriorStripMin p q C s t v) (hk : 2 ≤ q.val - p.val) (r : StripSize p q m)
  (ho : h.AlignedOrdered hk r)

theorem exists_aligned_edge_lift (e : Edge m) :
    ∃ w : (stripGraph p q).Walk (.inl (r.liftTag s t e.left)) (.inl (r.liftTag s t e.right)),
      walkCost (cost C.weight) w ≤ (h.alignedChain hk r ho).weight e := by
  cases e with
  | rail i a =>
    rw [Edge.left, Edge.right, r.liftTag_entry, r.liftTag_exit, DiskChain.weight,
      h.alignedChain_rail hk r ho]
    exact exists_rail_sweep_walk C _ (r.disk_mem i) _ _ a
  | rung j =>
    have hj := r.gate_mem j
    have hm : inStrip p q (.rung (r.gate j)) := ⟨hj.1.le, hj.2.le⟩
    exact ⟨stripStep p q _ hm, (stripStep_cost p q C _ hm).le.trans
      (h.alignedChain_g hk r ho j).ge⟩

theorem exists_aligned_walk_lift {a b : Tag m} (u : (graph m).Walk (.inl a) (.inl b)) :
    ∃ w : (stripGraph p q).Walk (.inl (r.liftTag s t a)) (.inl (r.liftTag s t b)),
      walkCost (cost C.weight) w ≤ walkCost (cost (h.alignedChain hk r ho).weight) u := by
  have symm (a b : Node n) : cost C.weight a b = cost C.weight b a := by
    cases a <;> cases b <;> rfl
  exact exists_ladder_walk_lift (h.alignedChain hk r ho).weight_nonneg
    (fun x => .inl (r.liftTag s t x)) _ symm (h.exists_aligned_edge_lift hk r ho) u

theorem stripDist_le_aligned_P :
    stripDist p q C s t ≤ (h.alignedChain hk r (h.aligned_ordered hk r)).P := by
  let D := h.alignedChain hk r (h.aligned_ordered hk r)
  obtain ⟨u, hu⟩ := Ladder.exists_shortest D.weight D.weight_nonneg
  obtain ⟨w, hw⟩ := h.exists_aligned_walk_lift hk r (h.aligned_ordered hk r) u.val
  exact (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) w).trans (hw.trans_eq hu)

end InteriorStripMin
end DelaunayChains.MaximalChain
