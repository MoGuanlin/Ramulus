import DelaunayChains.SaturatedGates.PrefixDistance
import DelaunayChains.SaturatedGates.RailUsage

noncomputable section
namespace DelaunayChains.SaturatedGates
open Interfaces Ladder Side SimpleGraph

variable {n N : ℕ} {C : DiskChain n} {i : Fin (n + 1)} {s : Side}

theorem prefixDist_eq_of_shortest_append {k : Fin (n + 2)}
    {q : (graph n).Walk (.inl .source) (.inl (tag k s))}
    {r : (graph n).Walk (.inl (tag k s)) (.inl .sink)}
    (hq : InPrefix k q) (hc : walkCost (cost C.weight) (q.append r) = C.P) :
    prefixDist C k s = walkCost (cost C.weight) q := by
  refine le_antisymm (prefixDist_le_walkCost C hq) ?_
  obtain ⟨p, _, hp⟩ := exists_shortest_prefix C k s
  have h : C.P ≤ walkCost (cost C.weight) (p.val.append r) :=
    pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) _
  rwa [← hc, walkCost_append, walkCost_append, hp, add_le_add_iff_right] at h

theorem prefixDist_succ_of_critical (hu : Critical C.weight (.rail i s)) :
    prefixDist C i.succ s = prefixDist C i.castSucc s + C.rail i s := by
  obtain ⟨p, hc, hm⟩ := hu
  obtain ⟨t, ⟨q, r, he⟩, ht⟩ := terminal_forward p i
  have hst := (ht s).mp hm
  subst t
  have hp := p.property
  rw [he] at hp hc
  have hq := inPrefix_before_rail hp.of_append_left
  have hend := prefixDist_eq_of_shortest_append (C := C) (s := s) hq.append_rail hc
  rw [← Walk.append_assoc] at hc
  have hstart := prefixDist_eq_of_shortest_append (C := C) (s := s) hq hc
  rw [hend, hstart]
  erw [walkCost_append, walkCost_step]
  rfl

theorem g_eq_dist_opposite (C : DiskChain n) (k : Fin (n + 2)) (s : Side) :
    C.g k = dist (C.pos (tag k s)) (C.pos (tag k (opposite s))) := by
  cases s
  · rfl
  · exact dist_comm _ _

theorem Wedge.gate_lt (h : Wedge C i s) :
    C.g i.castSucc < C.g i.succ + C.rail i (opposite s) := by
  rw [g_eq_dist_opposite C i.castSucc s, g_eq_dist_opposite C i.succ s, h.apex_eq]
  exact (dist_triangle_right _ _ _).trans_lt (add_lt_add_right (dist_lt_rail h.pos) _)

theorem Wedge.direct_lt_cross (h : Wedge C i s) :
    prefixDist C i.castSucc s + C.rail i s <
      prefixDist C i.castSucc (opposite s) + C.rail i (opposite s) + C.g i.succ := by
  rw [h.zero, add_zero, add_assoc, add_comm (C.rail i (opposite s))]
  exact (prefixDist_le_gate C i.castSucc s).trans_lt (add_lt_add_right h.gate_lt _)

theorem prefixDist_succ_of_zero (hz : C.rail i s = 0) :
    prefixDist C i.succ s = prefixDist C i.castSucc s := by
  have hw := (wedge_iff C i s).mpr hz
  rw [prefixDist_succ, min_eq_left hw.direct_lt_cross.le, hz, add_zero]

theorem prefixDist_succ_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (i : Fin (n + 1)) (s : Side) :
    prefixDist C i.succ s = prefixDist C i.castSucc s + C.rail i s := by
  rcases (show 0 ≤ C.rail i s from C.weight_nonneg (.rail i s)).eq_or_lt with hz | hp
  · rw [prefixDist_succ_of_zero hz.symm, ← hz, add_zero]
  · exact prefixDist_succ_of_critical (positive_rail_critical B hn hmax hp)

theorem railSum_succ (C : DiskChain n) (i : Fin (n + 1)) (s : Side) :
    railSum C.weight s i.succ = railSum C.weight s i.castSucc + C.rail i s :=
  Fin.partialSum_succ _ i

theorem prefixDist_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (k : Fin (n + 2)) (s : Side) :
    prefixDist C k s = railSum C.weight s k := by
  induction k using Fin.induction with
  | zero => simp [railSum]
  | succ i ih => rw [prefixDist_succ_of_maximal B hn hmax, ih, railSum_succ]

theorem balanced_of_prefixDist_eq
    (hp : ∀ k s, prefixDist C k s = railSum C.weight s k) : Balanced C := by
  constructor
  · rw [DiskChain.d, ← hp, ← hp, prefixDist_last, prefixDist_last, sub_self]
  · intro j
    rw [DiskChain.d, ← hp, ← hp]
    exact abs_prefixDist_sub_le C _

theorem balanced_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) : Balanced C :=
  balanced_of_prefixDist_eq (prefixDist_of_maximal B hn hmax)

def railMean (C : DiskChain n) (i : Fin (n + 1)) : ℝ :=
  (C.rail i upper + C.rail i lower) / 2

def railImbalance (C : DiskChain n) (i : Fin (n + 1)) : ℝ :=
  (C.rail i upper - C.rail i lower) / 2

def balancePolytope (m : Fin (n + 1) → ℝ) (h : Fin (n + 2) → ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  {w | (∀ i, |w i| ≤ m i) ∧
    (∀ j : Fin n, |Fin.partialSum w j.castSucc.succ| ≤ h j.castSucc.succ) ∧
    Fin.partialSum w (Fin.last (n + 1)) = 0}

theorem abs_railImbalance_le (C : DiskChain n) (i : Fin (n + 1)) :
    |railImbalance C i| ≤ railMean C i := by
  have hu : 0 ≤ C.rail i upper := C.weight_nonneg (.rail i upper)
  have hl : 0 ≤ C.rail i lower := C.weight_nonneg (.rail i lower)
  rw [railImbalance, railMean, abs_le]
  constructor <;> linarith only [hu, hl]

theorem partialSum_railImbalance (C : DiskChain n) (k : Fin (n + 2)) :
    Fin.partialSum (railImbalance C) k = C.d k / 2 := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih => rw [Fin.partialSum_succ, ih, C.d_succ, add_div, railImbalance]

theorem railImbalance_mem_iff (C : DiskChain n) :
    railImbalance C ∈ balancePolytope (railMean C) C.h ↔ Balanced C := by
  have h₂ : (0 : ℝ) < 2 := two_pos
  simp only [balancePolytope, Set.mem_ofPred_eq, partialSum_railImbalance, DiskChain.h,
    abs_div, abs_of_pos h₂, div_le_div_iff_of_pos_right h₂, div_eq_zero_iff, two_ne_zero, or_false]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨abs_railImbalance_le C, h.gate_le, h.end_eq⟩⟩

theorem railImbalance_mem_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) :
    railImbalance C ∈ balancePolytope (railMean C) C.h :=
  (railImbalance_mem_iff C).mpr (balanced_of_maximal B hn hmax)

theorem Balanced.abs_d_le (h : Balanced C) (k : Fin (n + 2)) : |C.d k| ≤ C.g k := by
  cases k using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [h.end_eq]
    | cast j => exact h.gate_le j

theorem Balanced.railSum_le_opposite (h : Balanced C) (k : Fin (n + 2)) (s : Side) :
    railSum C.weight s k ≤ railSum C.weight (opposite s) k + C.g k := by
  have hd := h.abs_d_le k
  rw [DiskChain.d, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add'] at hd
  cases s
  · exact hd.1
  · exact hd.2

theorem Balanced.prefixDist_eq (h : Balanced C) (k : Fin (n + 2)) (s : Side) :
    prefixDist C k s = railSum C.weight s k := by
  induction k using Fin.induction generalizing s with
  | zero => simp [railSum]
  | succ i ih =>
    rw [prefixDist_succ, ih s, ih (opposite s), ← railSum_succ, ← railSum_succ]
    exact min_eq_left (h.railSum_le_opposite _ _)

theorem Balanced.prefixDist_sub (h : Balanced C) (k : Fin (n + 2)) :
    prefixDist C k upper - prefixDist C k lower = 2 * Fin.partialSum (railImbalance C) k := by
  rw [h.prefixDist_eq, h.prefixDist_eq, partialSum_railImbalance, mul_div_cancel₀ _ two_ne_zero]
  rfl

theorem Balanced.exists_shortest_rail_path (h : Balanced C) (s : Side) :
    ∃ p : (graph n).Path (.inl .source) (.inl .sink),
      walkCost (cost C.weight) p.val = C.P ∧
      (∀ i, Sum.inr (.rail i s) ∈ p.val.support) ∧
      ∀ j, Sum.inr (.rung j) ∉ p.val.support := by
  obtain ⟨p, hm, hc⟩ := exists_full_rail_path (n := n) s
  refine ⟨p, ?_, hm, fun j hg => ?_⟩
  · rw [hc, ← h.prefixDist_eq, prefixDist_last]
  · exact (rung_iff_switch p (hm j.castSucc) (hm j.succ)).mp hg rfl

theorem Balanced.rail_critical (h : Balanced C) (i : Fin (n + 1)) (s : Side) :
    Critical C.weight (.rail i s) := by
  obtain ⟨p, hc, hm, _⟩ := h.exists_shortest_rail_path s
  exact ⟨p, hc, hm i⟩

theorem Balanced.P_eq_mean (h : Balanced C) : C.P = ∑ i, railMean C i :=
  C.P_eq_mean h.end_eq h.gate_le

end DelaunayChains.SaturatedGates
