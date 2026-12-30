module

public import DelaunayChains.MaximalChain.ContractGate

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain

variable {n : ℕ}

namespace IsWeakChain

variable {D : GateData n} {O : Fin (n + 1) → Disk} (h : IsWeakChain D O)
  (hc : StrictMono fun i => x (O i).center) (ht : StrictMono fun i => x (D.contact i))

def toDiskChain : DiskChain n where
  disk := O
  pos := D.pos
  contact := D.contact
  start := h.start
  finish := h.finish
  axis := h.axis
  source_on := h.source_on
  sink_on := h.sink_on
  crossing := h.crossing hc
  straddle := h.straddle
  contact_mem := h.contact_mem
  centers := hc
  contacts := ht
  ordered := h.ordered

theorem toDiskChain_isNormalized : IsNormalized (h.toDiskChain hc ht) := ⟨h.source, h.sink⟩

theorem toDiskChain_P : (h.toDiskChain hc ht).P = D.P O := by
  apply congrArg Ladder.P
  funext e
  cases e <;> rfl

include h

theorem exists_strictChain :
    ∃ (m : ℕ) (C : DiskChain m), m ≤ n ∧ IsNormalized C ∧ D.P O ≤ C.P := by
  obtain ⟨k, E, A, hk, hE, ha, he⟩ := h.exists_strictCenters
  obtain ⟨m, F, B, hm, hF, hb, hf, hp⟩ := hE.exists_strictContacts ha
  exact ⟨m, hF.toDiskChain hb hf, hm.trans hk, hF.toDiskChain_isNormalized hb hf,
    he.trans_eq (hp.trans (hF.toDiskChain_P hb hf).symm)⟩

theorem P_le_R : D.P O ≤ R_n (n + 1) := by
  obtain ⟨m, C, hm, hC, hp⟩ := h.exists_strictChain
  exact hp.trans (by simpa only [hC.L_eq_one, mul_one] using P_le_R_mul_L C (Nat.succ_le_succ hm))

theorem strict_of_gap (hgap : R_n n < D.P O) :
    StrictMono (fun i => x (O i).center) ∧ StrictMono (fun i => x (D.contact i)) := by
  cases n with
  | zero =>
    exact ⟨Fin.strictMono_iff_lt_succ.mpr (fun i => Fin.elim0 i),
      h.strictMono_contacts (fun i => Fin.elim0 i)⟩
  | succ n =>
    have hc' : StrictMono fun i => x (O i).center := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      apply (h.centers j.castSucc_lt_succ.le).lt_of_ne
      intro he
      have hd := h.disk_eq_of_centerX_eq j he
      exact hgap.not_ge ((h.P_le_merge_P j hd).trans (h.merge j hd).P_le_R)
    refine ⟨hc', h.strictMono_contacts (Fin.strictMono_iff_lt_succ.mpr ?_)⟩
    intro j
    apply (h.gateX_mono j.castSucc_lt_succ.le).lt_of_ne
    intro he
    exact hgap.not_ge ((h.P_eq_contract_P j hc' he).trans_le (h.contract j hc' he).P_le_R)

end IsWeakChain

theorem exists_normalized_maximizer_of_lt (hn : 1 ≤ n) (hlt : R_n n < R_n (n + 1)) :
    ∃ C : DiskChain n, IsNormalized C ∧ C.P = R_n (n + 1) := by
  obtain ⟨D, O, h, hp⟩ := exists_weakChain_at_cap hn hlt
  obtain ⟨hc, ht⟩ := h.strict_of_gap (hlt.trans_eq hp.symm)
  exact ⟨h.toDiskChain hc ht, h.toDiskChain_isNormalized hc ht, (h.toDiskChain_P hc ht).trans hp⟩

theorem exists_normalized_maximizer (N : ℕ) :
    ∃ (m : ℕ) (C : DiskChain m), m ≤ N ∧ IsNormalized C ∧ C.P = R_n (N + 1) := by
  induction N with
  | zero =>
    refine ⟨0, normalizedChain DiskChain.unitDiameter, le_rfl, normalizedChain_isNormalized _, ?_⟩
    rw [normalizedChain_P, DiskChain.unitDiameter_P, DiskChain.unitDiameter_L, R_one]
  | succ N ih =>
    rcases (R_mono_of_one_le (Nat.succ_pos N) (Nat.le_succ _)).eq_or_lt with he | hlt
    · obtain ⟨m, C, hm, hn, hp⟩ := ih
      exact ⟨m, C, hm.trans (Nat.le_succ _), hn, hp.trans he⟩
    · obtain ⟨C, hn, hp⟩ := exists_normalized_maximizer_of_lt (Nat.succ_pos N) hlt
      exact ⟨_, C, le_rfl, hn, hp⟩

theorem isGreatest_chainRatios (hn : 1 ≤ n) : IsGreatest (chainRatios n) (R_n n) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt (show 0 < n from hn))
  obtain ⟨m, C, hm, hC, hp⟩ := exists_normalized_maximizer N
  exact ⟨⟨m, C, Nat.succ_le_succ hm, by rw [hC.L_eq_one, div_one, hp]⟩,
    fun _ hr => le_csSup (chainRatios_bddAbove _) hr⟩

end DelaunayChains.MaximalChain
