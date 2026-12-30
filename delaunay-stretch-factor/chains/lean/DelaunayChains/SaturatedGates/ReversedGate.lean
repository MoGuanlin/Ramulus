import DelaunayChains.SaturatedGates.ReflectedGate
import DelaunayChains.SaturatedGates.Reversal

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side

variable {n : ℕ} (C : DiskChain n)

theorem reverseChain_maximal_iff (K : ℝ) :
    (reverseChain C).P = K * (reverseChain C).L ↔ C.P = K * C.L := by
  rw [reverseChain_P, reverseChain_L]

@[simp] theorem reverseChain_d_last :
    (reverseChain C).d (Fin.last (n + 1)) = C.d (Fin.last (n + 1)) := by
  rw [reverseChain_d, Fin.rev_last, C.d_zero, sub_zero]

theorem reverseChain_d_of_end_eq (he : C.d (Fin.last (n + 1)) = 0) (k : Fin (n + 2)) :
    (reverseChain C).d k = -C.d k.rev := by
  rw [reverseChain_d, he, zero_sub]

theorem Balanced.reverse {C : DiskChain n} (h : Balanced C) : Balanced (reverseChain C) := by
  refine ⟨(reverseChain_d_last C).trans h.end_eq, fun j => ?_⟩
  rw [reverseChain_d_of_end_eq C h.end_eq, abs_neg, reverseChain_g, rev_gate_column]
  exact h.gate_le j.rev

@[simp] theorem reverseChain_balanced_iff : Balanced (reverseChain C) ↔ Balanced C :=
  ⟨fun h => by simpa only [reverseChain_reverseChain] using h.reverse, Balanced.reverse⟩

theorem reverseChain_slack_iff (h : Balanced C) (k : Fin (n + 2)) :
    |(reverseChain C).d k| < (reverseChain C).g k ↔ |C.d k.rev| < C.g k.rev := by
  rw [reverseChain_d_of_end_eq C h.end_eq, abs_neg, reverseChain_g]

@[simp] theorem reverseChain_isSigned_iff : (reverseChain C).IsSigned ↔ C.IsSigned := by
  rw [DiskChain.IsSigned, reverseChain_d_last, DiskChain.IsSigned]
  refine and_congr_right fun he => ?_
  simp only [reverseChain_d_of_end_eq C he, abs_neg, reverseChain_g, rev_gate_column]
  symm
  exact Fin.rev_surjective.forall

@[simp] theorem reverseChain_wedge_iff (i : Fin (n + 1)) (s : Side) :
    Wedge (reverseChain C) i s ↔ Wedge C i.rev s := by
  rw [wedge_iff, wedge_iff, reverseChain_rail]

@[simp] theorem reverseChain_positivePair_iff (i : Fin (n + 1)) :
    PositivePair (reverseChain C) i ↔ PositivePair C i.rev := by
  simp only [PositivePair, reverseChain_rail]

theorem reverseChain_isCut_iff (h : Balanced C) (k : Fin (n + 2)) :
    IsCut (reverseChain C) k ↔ IsCut C k.rev := by
  simp only [IsCut, reverseChain_d_of_end_eq C h.end_eq, abs_neg, reverseChain_g,
    Fin.rev_eq_iff, Fin.rev_zero, Fin.rev_last]
  exact or_left_comm

theorem reverseChain_isBlock_iff (h : Balanced C) (p q : Fin (n + 2)) :
    IsBlock (reverseChain C) p q ↔ IsBlock C q.rev p.rev := by
  constructor
  · intro b
    refine ⟨(reverseChain_isCut_iff C h _).mp b.right, (reverseChain_isCut_iff C h _).mp b.left,
      Fin.rev_lt_rev.mpr b.lt, fun k hq hp hk => b.interior k.rev
        (Fin.lt_rev_iff.mpr hp) (Fin.rev_lt_iff.mpr hq) ?_⟩
    rwa [reverseChain_isCut_iff C h, Fin.rev_rev]
  · intro b
    exact ⟨(reverseChain_isCut_iff C h _).mpr b.right, (reverseChain_isCut_iff C h _).mpr b.left,
      Fin.rev_lt_rev.mp b.lt, fun k hp hq hk => b.interior k.rev
        (Fin.rev_lt_rev.mpr hq) (Fin.rev_lt_rev.mpr hp) ((reverseChain_isCut_iff C h _).mp hk)⟩

theorem BlockCondition.reverse {C : DiskChain n} (hb : BlockCondition C) (h : Balanced C) :
    BlockCondition (reverseChain C) := by
  intro p q b
  have move (i : Fin (n + 1))
      (hi : p ≤ i.castSucc ∧ i.succ ≤ q ∧ StrictBox (reverseChain C) i) :
      q.rev ≤ i.rev.castSucc ∧ i.rev.succ ≤ p.rev ∧ StrictBox C i.rev := by
    rw [← Fin.rev_succ, ← Fin.rev_castSucc, Fin.rev_le_rev, Fin.rev_le_rev]
    exact ⟨hi.2.1, hi.1, by simpa only [StrictBox, reverseChain_rail] using hi.2.2⟩
  intro i hi j hj
  exact Fin.rev_injective (hb _ _ ((reverseChain_isBlock_iff C h p q).mp b) (move i hi) (move j hj))

theorem reverseChain_blockCondition_iff (h : Balanced C) :
    BlockCondition (reverseChain C) ↔ BlockCondition C :=
  ⟨fun hb => by simpa only [reverseChain_reverseChain] using hb.reverse h.reverse,
    fun hb => hb.reverse h⟩

theorem reduce_slack_gate {K : ℝ} (j : Fin n) (hK : C.P = K * C.L) (h : Balanced C)
    (hs : |C.d j.castSucc.succ| < C.g j.castSucc.succ) (hb : BlockCondition C)
    (ha : 0 < C.rail j.castSucc upper + C.rail j.succ upper ∧
          0 < C.rail j.castSucc lower + C.rail j.succ lower) :
    ∃ (A : DiskChain n) (k : Fin n),
      (((A = C ∨ A = reflect C) ∧ k = j) ∨
       ((A = reverseChain C ∨ A = reverseChain (reflect C)) ∧ k = j.rev)) ∧
      A.P = K * A.L ∧ Balanced A ∧ |A.d k.castSucc.succ| < A.g k.castSucc.succ ∧
      ¬Critical A.weight (.rung k) ∧ Wedge A k.castSucc upper ∧
      (PositivePair A k.succ ∨ Wedge A k.succ lower) := by
  obtain ⟨A, hA, hm, hbal, hsl, hn, hw⟩ := orient_slack_gate C j hK h hs hb ha
  rcases hw with ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨A, j, .inl ⟨hA, rfl⟩, hm, hbal, hsl, hn, hl, .inl hr⟩
  · refine ⟨reverseChain A, j.rev,
      .inr ⟨hA.imp (congrArg reverseChain) (congrArg reverseChain), rfl⟩,
      (reverseChain_maximal_iff A K).mpr hm, hbal.reverse, ?_, ?_, ?_, .inl ?_⟩
    · rwa [reverseChain_slack_iff A hbal, rev_gate_column, Fin.rev_rev]
    · rwa [reverseChain_critical_iff, reverseEdge, Fin.rev_rev]
    · rwa [reverseChain_wedge_iff, Fin.rev_castSucc, Fin.rev_rev]
    · rwa [reverseChain_positivePair_iff, Fin.rev_succ, Fin.rev_rev]
  · exact ⟨A, j, .inl ⟨hA, rfl⟩, hm, hbal, hsl, hn, hl, .inr hr⟩

end DelaunayChains.SaturatedGates
