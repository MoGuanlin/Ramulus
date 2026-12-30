module

public import DelaunayChains.MaximalChain.WedgePairs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side

variable {n k : ℕ}

theorem walkCost_sub_eq_sum_of_fixed {v w : Edge n → ℝ}
    (p : (graph n).Path (.inl .source) (.inl .sink)) (F : Finset (Edge n))
    (hf : ∀ e ∈ pathEdges p.val, e ∉ F → v e = w e) :
    walkCost (cost v) p.val - walkCost (cost w) p.val =
      ∑ e ∈ F, if e ∈ pathEdges p.val then v e - w e else 0 := by
  rw [walkCost_eq_sum_pathEdges v _ p.property, walkCost_eq_sum_pathEdges w _ p.property,
    ← Finset.sum_sub_distrib, Finset.sum_ite_mem]
  exact (Finset.sum_subset Finset.inter_subset_right fun e he hn =>
    sub_eq_zero.mpr (hf e he fun h => hn (Finset.mem_inter.mpr ⟨h, he⟩))).symm

namespace wedgeVariation

variable {C : DiskChain (n + 1)} {j : Fin n}

theorem rung_pairing (p : (graph (n + 1)).Path (.inl .source) (.inl .sink))
    (hm : pathSide p j.castSucc.succ = upper) :
    (Sum.inr (.rung j.castSucc) ∈ p.val.support ↔ pathSide p j.castSucc.castSucc = lower) ∧
    (Sum.inr (.rung j.succ) ∈ p.val.support ↔ pathSide p j.succ.succ = lower) := by
  rw [path_rung_iff, path_rung_iff, Fin.castSucc_succ, hm]
  constructor
  · cases pathSide p j.castSucc.castSucc <;> simp
  · cases pathSide p j.succ.succ <;> simp

theorem walkCost_sub_eq_pairs {s : ℝ}
    (hu : ∀ i, (wedgeVariation C j s).rail i upper = C.rail i upper)
    (p : (graph (n + 1)).Path (.inl .source) (.inl .sink))
    (hm : pathSide p j.castSucc.succ = upper) :
    let δ := fun e => (wedgeVariation C j s).weight e - C.weight e
    walkCost (cost (wedgeVariation C j s).weight) p.val - walkCost (cost C.weight) p.val =
      (if pathSide p j.castSucc.castSucc = lower then
        δ (.rail j.castSucc.castSucc lower) + δ (.rung j.castSucc) else 0) +
      (if pathSide p j.succ.succ = lower then
        δ (.rail j.succ.succ lower) + δ (.rung j.succ) else 0) := by
  let F : Finset (Edge (n + 1)) := {.rail j.castSucc.castSucc lower, .rung j.castSucc,
    .rail j.succ.succ lower, .rung j.succ}
  have hf : ∀ e ∈ pathEdges p.val, e ∉ F → (wedgeVariation C j s).weight e = C.weight e := by
    intro e he hn
    cases e with
    | rung a =>
      simp [F] at hn
      exact weight_rung_eq C j s hn.1 hn.2
    | rail i b =>
      cases b with
      | upper => exact hu i
      | lower =>
        simp [F] at hn
        have hi : i ≠ j.castSucc.succ := by
          rintro rfl
          simp only [mem_pathEdges, path_rail_iff, hm] at he
          contradiction
        exact rail_eq C j s hn.1 hi hn.2 lower
  have hne := (j.castSucc.castSucc_lt_succ.trans j.succ.castSucc_lt_succ).ne
  obtain ⟨hl, hr⟩ := rung_pairing p hm
  dsimp only
  rw [walkCost_sub_eq_sum_of_fixed p F hf]
  unfold F
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp [j.castSucc_lt_succ.ne]),
    Finset.sum_insert (by simp), Finset.sum_singleton, ← add_assoc]
  simp only [mem_pathEdges, path_rail_iff, hl, hr, ite_add_ite, add_zero]

variable (h : UpperWedge C j)
include h

theorem eventually_upper_paths :
    ∀ᶠ s in 𝓝[>] 0, ∀ p : (graph (n + 1)).Path (.inl .source) (.inl .sink),
      pathSide p j.castSucc.succ = upper →
      if pathSide p j.castSucc.castSucc = upper ∧ pathSide p j.succ.succ = upper then
        walkCost (cost (wedgeVariation C j s).weight) p.val = walkCost (cost C.weight) p.val
      else walkCost (cost C.weight) p.val < walkCost (cost (wedgeVariation C j s).weight) p.val := by
  filter_upwards [eventually_upper_rail h, eventually_pair_increase h] with s hu hi p hm
  have hd := walkCost_sub_eq_pairs hu p hm
  cases hl : pathSide p j.castSucc.castSucc <;> cases hr : pathSide p j.succ.succ <;>
    simp [hl, hr, sub_add_sub_comm] at hd ⊢
  · exact sub_eq_zero.mp hd
  · rw [← sub_pos, hd]
    exact sub_pos.mpr hi.2
  · rw [← sub_pos, hd]
    exact sub_pos.mpr hi.1
  · rw [← sub_pos, hd]
    exact sub_pos.mpr (add_lt_add hi.1 hi.2)

theorem eventually_paths (hu : ¬ Critical C.weight (.rail j.castSucc.succ lower)) :
    ∀ᶠ s in 𝓝[>] 0, ∀ p : (graph (n + 1)).Path (.inl .source) (.inl .sink),
      C.P ≤ walkCost (cost (wedgeVariation C j s).weight) p.val ∧
      (pathSide p j.castSucc.castSucc = lower ∨ pathSide p j.succ.succ = lower →
        C.P < walkCost (cost (wedgeVariation C j s).weight) p.val) := by
  have gap := eventually_unused_gap C.weight_nonneg (tendstoVariation C j).tendsto_weight
    hu (B := fun _ => C.P) tendsto_const_nhds
  filter_upwards [eventually_upper_paths h, gap] with s ha hb p
  cases hm : pathSide p j.castSucc.succ with
  | lower =>
    have ht := hb p (mem_terminalPaths p) ((path_rail_iff ..).mpr hm)
    exact ⟨ht.le, fun _ => ht⟩
  | upper =>
    have hp : C.P ≤ walkCost (cost C.weight) p.val :=
      pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) p.val
    have hc := ha p hm
    split at hc
    · next hs =>
      refine ⟨hp.trans_eq hc.symm, ?_⟩
      simp only [hs.1, hs.2, reduceCtorEq, or_self, false_implies]
    · exact ⟨hp.trans hc.le, fun _ => hp.trans_lt hc⟩

theorem eventually_unused_neighbors (hm : UnusedLower k C j.castSucc.succ) :
    ∀ᶠ s in 𝓝[>] 0, ∃ D : DiskChain (n + 1),
      D.weight = (wedgeVariation C j s).weight ∧
      UnusedLower k D j.castSucc.castSucc ∧ UnusedLower k D j.succ.succ := by
  filter_upwards [eventually_competitor h hm.normalized, eventually_paths h hm.unused,
    eventually_lower_increase h] with s hc hs hi
  obtain ⟨D, hn, hw⟩ := hc
  rw [← hw] at hs
  have he : D.P = C.P := by
    apply le_antisymm
    · rw [hm.maximal]
      simpa only [hn.L_eq_one, mul_one] using P_le_R_mul_L D hm.count
    · obtain ⟨p, hp⟩ := Ladder.exists_shortest D.weight D.weight_nonneg
      exact (hs p).1.trans_eq hp
  have unused (i : Fin (n + 2)) (ha : i = j.castSucc.castSucc ∨ i = j.succ.succ)
      (hb : C.rail i lower < (wedgeVariation C j s).rail i lower) : UnusedLower k D i := by
    refine ⟨hn, hm.count, he.trans hm.maximal, ?_, ?_⟩
    · change 0 < D.weight (.rail i lower)
      rw [hw]
      exact (C.weight_nonneg (.rail i lower)).trans_lt hb
    · rw [critical_rail_iff]
      rintro ⟨p, hp, hl⟩
      apply (ne_of_lt ((hs p).2 ?_)) (hp.trans he).symm
      rcases ha with rfl | rfl
      · exact .inl hl
      · exact .inr hl
  exact ⟨D, hw, unused _ (.inl rfl) hi.1, unused _ (.inr rfl) hi.2⟩

end wedgeVariation

theorem critical_lower_of_pos {C : DiskChain n} (i : Fin (n + 1)) (hn : IsNormalized C)
    (hk : n + 1 ≤ k) (hmax : C.P = R_n k) (hp : 0 < C.rail i lower) :
    Critical C.weight (.rail i lower) := by
  by_contra hu
  have h : UnusedLower k C i := ⟨hn, hk, hmax, hp, hu⟩
  obtain ⟨m, D, j, hm, hw, hmin⟩ := h.exists_least
  obtain ⟨s, E, -, hl, -⟩ := (wedgeVariation.eventually_unused_neighbors hw hm).exists
  exact (Nat.lt_irrefl j.val) (hmin hl)

end DelaunayChains.MaximalChain
