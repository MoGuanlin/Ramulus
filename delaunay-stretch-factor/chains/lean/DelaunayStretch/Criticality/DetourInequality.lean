module

public import DelaunayStretch.Criticality.DetourReplacement

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder
open scoped Real

variable {n m : ℕ} {U : ℝ}

def ChainInequalityUpTo (n : ℕ) (U : ℝ) : Prop :=
  ∀ ⦃m : ℕ⦄ (A : DiskChain m), m + 1 ≤ n → A.P ≤ U * A.L

theorem DiskChain.ratio_mem_chainRatios (A : DiskChain m) (hm : m + 1 ≤ n) :
    A.P / A.L ∈ chainRatios n := ⟨m, A, hm, rfl⟩

theorem chainInequalityUpTo_iff : ChainInequalityUpTo n U ↔ U ∈ upperBounds (chainRatios n) := by
  constructor
  · rintro h _ ⟨i, A, hi, rfl⟩
    exact (div_le_iff₀ A.L_pos).mpr (h A hi)
  · intro h i A hi
    exact (div_le_iff₀ A.L_pos).mp (h (A.ratio_mem_chainRatios hi))

theorem pi_div_two_mem_chainRatios (hn : 1 ≤ n) : π / 2 ∈ chainRatios n :=
  ⟨0, DiskChain.unitDiameter, hn, by rw [DiskChain.unitDiameter_P, DiskChain.unitDiameter_L]⟩

theorem isGreatest_chainRatios_one : IsGreatest (chainRatios 1) (π / 2) := by
  refine ⟨pi_div_two_mem_chainRatios le_rfl, chainInequalityUpTo_iff.mp ?_⟩
  intro i A hi
  have : i = 0 := by omega
  subst i
  exact A.P_one_le

theorem R_n_one : R_n 1 = π / 2 := isGreatest_chainRatios_one.csSup_eq

theorem pi_div_two_le_R_n (hn : 1 ≤ n) (hb : BddAbove (chainRatios n)) : π / 2 ≤ R_n n :=
  le_csSup hb (pi_div_two_mem_chainRatios hn)

namespace DiskChain

variable {C : DiskChain n} {z : Fin (n + 2) → Pt} {k : Fin n} {s : Side}

theorem DetourBlock.cut_le_first_of_lt_last (B : C.DetourBlock z m)
    {i : Fin (n + 2)} (hi : C.IsDetourCut z i) (hlt : i < B.level (Fin.last (m + 1))) :
    i ≤ B.level 0 := by
  by_contra! hlo
  simp only [level, Fin.lt_def, Fin.val_last, Fin.val_zero] at hlo hlt
  let j : Fin m := ⟨i.val - B.offset - 1, by omega⟩
  have he : (B.gateIdx j).castSucc.succ = i := by
    apply Fin.ext
    simp only [gateIdx, Fin.val_succ, Fin.val_castSucc, j]
    omega
  apply B.noCut j
  apply (C.isDetourCut_gate_iff (B.gateIdx j)).mp
  rwa [he]

namespace IsDetourMinimizer

variable (h : C.IsDetourMinimizer k s z)

def BlockBound (U : ℝ) : Prop :=
  ∀ ⦃m : ℕ⦄ (B : C.DetourBlock z m) (hne : B.visit 0 ≠ B.visit (Fin.last (m + 1))),
    (B.chain h hne).P ≤ U * (B.chain h hne).L

theorem blockBound_of_chainInequalityUpTo (hU : ChainInequalityUpTo n U) : h.BlockBound U := by
  intro m B hne
  exact hU (B.chain h hne) (B.disk_count h.mem)

theorem exists_block_walk (hb : h.BlockBound U) (B : C.DetourBlock z m) :
    ∃ p : (graph n).Walk (.inl B.first_cut.cutTag) (.inl B.last_cut.cutTag),
      walkCost (cost C.weight) p ≤ U * dist (B.visit 0) (B.visit (Fin.last (m + 1))) := by
  by_cases he : B.visit 0 = B.visit (Fin.last (m + 1))
  · obtain ⟨p, hp⟩ := B.exists_zero_walk h he
    exact ⟨p, by rw [hp, he, dist_self, mul_zero]⟩
  obtain ⟨p, hp⟩ := B.exists_walk_le_P h he
  exact ⟨p, (hp.trans (hb B he)).trans_eq (congrArg (U * ·) (B.chain_L h he))⟩

theorem exists_walk_to_cut (hb : h.BlockBound U) {l : Fin (n + 2)} (hl : C.IsDetourCut z l) :
    ∃ p : (graph n).Walk (.inl .source) (.inl hl.cutTag),
      walkCost (cost C.weight) p ≤ U * visitPrefix z l ∧
      ∀ ⦃i⦄ (hi : C.IsDetourCut z i), i ≤ l → Sum.inl hi.cutTag ∈ p.support := by
  have hc := hl
  revert hl
  apply C.detourCut_induction h.mem.1 _ _ l hc
  · intro hl
    rw [IsDetourCut.cutTag_zero, visitPrefix_zero, mul_zero]
    refine ⟨.nil, le_rfl, ?_⟩
    intro i hi hi₀
    obtain rfl := Fin.le_zero_iff.mp hi₀
    exact SimpleGraph.Walk.start_mem_support _
  · intro m B ih hr
    obtain ⟨p, hp, hcuts⟩ := ih B.first_cut
    obtain ⟨q, hq⟩ := h.exists_block_walk hb B
    refine ⟨p.append q, ?_, ?_⟩
    · rw [walkCost_append]
      refine (add_le_add hp hq).trans_eq ?_
      rw [B.dist_eq_visitPrefix_sub h, mul_sub, add_comm, sub_add_cancel]
    · intro i hi hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact SimpleGraph.Walk.end_mem_support _
      · exact (SimpleGraph.Walk.mem_support_append_iff p q).mpr
          (Or.inl (hcuts hi (B.cut_le_first_of_lt_last hi hlt)))

theorem exists_walk (hb : h.BlockBound U) :
    ∃ p : (graph n).Walk (.inl .source) (.inl .sink),
      walkCost (cost C.weight) p ≤ U * brokenLength z ∧
      ∀ ⦃i⦄ (hi : C.IsDetourCut z i), Sum.inl hi.cutTag ∈ p.support := by
  have ht := h.exists_walk_to_cut hb (C.isDetourCut_last h.mem.1)
  rw [IsDetourCut.cutTag_last, visitPrefix_last] at ht
  obtain ⟨p, hp, hcuts⟩ := ht
  exact ⟨p, hp, fun i hi => hcuts hi (Fin.le_last i)⟩

end IsDetourMinimizer

variable (C)

theorem pos_gate_injective (k : Fin n) : Function.Injective fun t => C.pos (.gate k t) := by
  intro a b he
  have ht : tag k.castSucc.succ a = tag k.castSucc.succ b :=
    C.tag_eq_of_pos_eq (by rw [tag_gate, tag_gate]; exact he)
  rw [tag_gate, tag_gate] at ht
  exact (Tag.gate.inj ht).2

theorem exists_detour_walk_of_blocks (hU : 0 ≤ U) (hz : z ∈ C.gateVisits)
    (hk : z k.castSucc.succ = C.pos (.gate k s))
    (hb : ∀ ⦃w⦄ (h : C.IsDetourMinimizer k s w), h.BlockBound U) :
    ∃ p : (graph n).Walk (.inl .source) (.inl .sink),
      walkCost (cost C.weight) p ≤ U * brokenLength z ∧ Sum.inl (.gate k s) ∈ p.support := by
  obtain ⟨t, w, hz', hw, hle⟩ := C.exists_detourMinimizer_le hz
    (C.mem_endpointVisits.mpr ⟨s, hk⟩)
  have ht := C.pos_gate_injective k (hz'.2.symm.trans hk)
  subst t
  obtain ⟨p, hp, hcuts⟩ := hw.exists_walk (hb hw)
  refine ⟨p, hp.trans (mul_le_mul_of_nonneg_left hle hU), ?_⟩
  have hi := (C.isDetourCut_gate_iff k).mpr (C.fixed_mem_endpointVisits hw.mem)
  have he : w k.castSucc.succ = C.pos (tag k.castSucc.succ s) := by
    rw [tag_gate, hw.mem.2]
  have hmem := hcuts hi
  rwa [hi.cutTag_eq he, tag_gate] at hmem

theorem detour_inequality_of_bound (hU : 0 ≤ U) (hb : ChainInequalityUpTo n U)
    (hz : z ∈ C.gateVisits) (hcut : (C.endpointVisits z).Nonempty) :
    C.P ≤ U * brokenLength z := by
  obtain ⟨k, hk⟩ := hcut
  obtain ⟨s, hs⟩ := C.mem_endpointVisits.mp hk
  obtain ⟨p, hp, _⟩ := C.exists_detour_walk_of_blocks hU hz hs
    (fun _ h => h.blockBound_of_chainInequalityUpTo hb)
  exact (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) p).trans hp

end DiskChain
end DelaunayStretch
