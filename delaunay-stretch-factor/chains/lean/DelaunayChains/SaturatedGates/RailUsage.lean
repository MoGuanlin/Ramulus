import DelaunayChains.SaturatedGates.PairCritical
import DelaunayChains.SaturatedGates.ReflectedGate
import DelaunayChains.SaturatedGates.WedgePaths

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side SimpleGraph Interfaces

variable {n N : ℕ} {C A : DiskChain n} {i : Fin (n + 1)}

theorem RaisedCompetitor.P_eq_and_unused {l r : Fin n} {s : ℝ}
    (h : RaisedCompetitor C i l r s A) (hl : l.succ = i) (hr : r.castSucc = i)
    (hle : A.P ≤ C.P)
    (hgap : ∀ p : (graph n).Path (.inl .source) (.inl .sink),
      Sum.inr (.rail i lower) ∈ p.val.support → C.P < walkCost (cost A.weight) p.val) :
    A.P = C.P ∧ ¬Critical A.weight (.rail l.castSucc lower) ∧
      ¬Critical A.weight (.rail r.succ lower) := by
  have shortest (p : (graph n).Path (.inl .source) (.inl .sink))
      (hp : walkCost (cost A.weight) p.val = A.P) :
      C.P ≤ A.P ∧ ¬(Sum.inr (.rail l.castSucc lower) ∈ p.val.support ∨
        Sum.inr (.rail r.succ lower) ∈ p.val.support) := by
    have hnew := hp.trans_le hle
    have hm : Sum.inr (.rail i upper) ∈ p.val.support := by
      obtain ⟨a, _, ha⟩ := terminal_forward p i
      cases a with
      | upper => exact (ha upper).mpr rfl
      | lower => exact (hnew.not_gt (hgap p ((ha lower).mpr rfl))).elim
    have hold : C.P ≤ walkCost (cost C.weight) p.val :=
      pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) p.val
    obtain ⟨hcost, hstrict⟩ := h.walkCost_compare hl hr p hm
    exact ⟨(hold.trans hcost).trans_eq hp, fun hsw => hnew.not_gt (hold.trans_lt (hstrict.mpr hsw))⟩
  obtain ⟨q, hq⟩ := exists_shortest _ A.weight_nonneg
  refine ⟨le_antisymm hle (shortest q hq).1, ?_, ?_⟩
  · rintro ⟨p, hp, hm⟩
    exact (shortest p hp).2 (.inl hm)
  · rintro ⟨p, hp, hm⟩
    exact (shortest p hp).2 (.inr hm)

theorem propagate_unused_lower (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (hp : 0 < C.rail i lower)
    (hu : ¬Critical C.weight (.rail i lower)) :
    ∃ l r : Fin n, l.succ = i ∧ r.castSucc = i ∧
      ∃ A : DiskChain n, A.L = C.L ∧ A.P = B.K_cap N * A.L ∧
        (0 < A.rail l.castSucc lower ∧ ¬Critical A.weight (.rail l.castSucc lower)) ∧
        (0 < A.rail r.succ lower ∧ ¬Critical A.weight (.rail r.succ lower)) := by
  have hw : Wedge C i upper := wedge_of_unused_positive B hn hmax hp hu
  obtain ⟨l, r, hl, hr, F, _, ht, ha⟩ := hw.exists_raised_competitors
  have hgap := eventually_unused_gap hu ht (tendsto_const_nhds (x := C.P))
  obtain ⟨s, h, hg⟩ := (ha.and hgap).exists
  have hle : (F s).P ≤ C.P := by
    rw [hmax, ← h.separation]
    exact B.le_K_cap N n hn (F s)
  obtain ⟨he, hL, hR⟩ := h.P_eq_and_unused hl hr hle hg
  refine ⟨l, r, hl, hr, F s, h.separation, ?_, ⟨h.neighbors_pos.1, hL⟩, h.neighbors_pos.2, hR⟩
  rw [he, hmax, h.separation]

theorem positive_lower_critical (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (hp : 0 < C.rail i lower) :
    Critical C.weight (.rail i lower) := by
  classical
  by_contra hu
  let bad (m : ℕ) : Prop :=
    ∃ (k : ℕ) (D : DiskChain k) (j : Fin (k + 1)),
      k ≤ N ∧ D.L = C.L ∧ D.P = B.K_cap N * D.L ∧ j.val = m ∧
        0 < D.rail j lower ∧ ¬Critical D.weight (.rail j lower)
  have hex : ∃ m, bad m := ⟨i.val, n, C, i, hn, rfl, hmax, rfl, hp, hu⟩
  obtain ⟨k, D, j, hk, hsep, hD, hj, hpos, hun⟩ := Nat.find_spec hex
  obtain ⟨l, _, hl, _, A, hL, hA, hprev, _⟩ := propagate_unused_lower B hk hD hpos hun
  have hlt : l.val < Nat.find hex := by
    rw [← hj, ← hl]
    exact Nat.lt_succ_self _
  exact Nat.find_min hex hlt ⟨k, A, l.castSucc, hk, hL.trans hsep, hA, rfl, hprev⟩

theorem positive_rail_critical (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) {a : Side} (hp : 0 < C.rail i a) :
    Critical C.weight (.rail i a) := by
  cases a with
  | lower => exact positive_lower_critical B hn hmax hp
  | upper =>
    have hr : 0 < (reflect C).rail i lower := by rw [reflect_rail]; exact hp
    exact (reflect_critical_iff C (.rail i lower)).mp
      (positive_lower_critical B hn ((reflect_maximal_iff C _).mpr hmax) hr)

end DelaunayChains.SaturatedGates
