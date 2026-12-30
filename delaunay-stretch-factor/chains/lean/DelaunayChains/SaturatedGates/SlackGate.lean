module

public import DelaunayChains.SaturatedGates.Wedge
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Side

variable {n : ℕ} (C : DiskChain n)

def StrictBox (i : Fin (n + 1)) : Prop :=
  |(C.rail i upper - C.rail i lower) / 2| < (C.rail i upper + C.rail i lower) / 2

theorem strictBox_iff (i : Fin (n + 1)) : StrictBox C i ↔ PositivePair C i := by
  rw [StrictBox, abs_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ s
    cases s <;> linarith only [h₁, h₂]
  · intro h
    constructor <;> linarith only [h upper, h lower]

def IsCut (k : Fin (n + 2)) : Prop :=
  k = 0 ∨ k = Fin.last (n + 1) ∨ |C.d k| = C.g k

structure IsBlock (p q : Fin (n + 2)) : Prop where
  left : IsCut C p
  right : IsCut C q
  lt : p < q
  interior : ∀ k, p < k → k < q → ¬IsCut C k

def BlockCondition : Prop :=
  ∀ p q, IsBlock C p q →
    Set.Subsingleton {i : Fin (n + 1) | p ≤ i.castSucc ∧ i.succ ≤ q ∧ StrictBox C i}

theorem disk_in_block (i : Fin (n + 1)) :
    ∃ p q, IsBlock C p q ∧ p ≤ i.castSucc ∧ i.succ ≤ q := by
  let L := {p | IsCut C p ∧ p ≤ i.castSucc}
  let R := {q | IsCut C q ∧ i.succ ≤ q}
  obtain ⟨p, ⟨hpc, hp⟩, hmax⟩ :=
    Set.exists_max_image L id L.toFinite ⟨0, Or.inl rfl, Fin.zero_le _⟩
  obtain ⟨q, ⟨hqc, hq⟩, hmin⟩ :=
    Set.exists_min_image R id R.toFinite ⟨Fin.last (n + 1), Or.inr (.inl rfl), Fin.le_last _⟩
  refine ⟨p, q, ⟨hpc, hqc, (Fin.le_castSucc_iff.mp hp).trans_le hq, ?_⟩, hp, hq⟩
  intro k hpk hkq hc
  rcases le_or_gt k i.castSucc with hk | hk
  · exact hpk.not_ge (hmax k ⟨hc, hk⟩)
  · exact hkq.not_ge (hmin k ⟨hc, Fin.castSucc_lt_iff_succ_le.mp hk⟩)

theorem slack_in_block (j : Fin n) (hs : |C.d j.castSucc.succ| < C.g j.castSucc.succ) :
    ∃ p q, IsBlock C p q ∧ p < j.castSucc.succ ∧ j.castSucc.succ < q := by
  obtain ⟨p, q, hb, hp, hq⟩ := disk_in_block C j.castSucc
  refine ⟨p, q, hb, Fin.le_castSucc_iff.mp hp, hq.lt_of_ne ?_⟩
  rintro rfl
  rcases hb.right with he | he | he
  · exact (Fin.succ_pos _).ne' he
  · exact j.succ.castSucc_lt_last.ne he
  · exact hs.ne he

variable {C}

theorem BlockCondition.not_both_positive (hb : BlockCondition C) (j : Fin n)
    (hs : |C.d j.castSucc.succ| < C.g j.castSucc.succ) :
    ¬(PositivePair C j.castSucc ∧ PositivePair C j.succ) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := slack_in_block C j hs
  rintro ⟨hl, hr⟩
  apply j.castSucc_lt_succ.ne
  exact hb p q hpq
    ⟨Fin.le_castSucc_iff.mpr hp, hq.le, (strictBox_iff C _).mpr hl⟩
    ⟨hp.le, Fin.castSucc_lt_iff_succ_le.mp hq, (strictBox_iff C _).mpr hr⟩

def SingleWedge (C : DiskChain n) (j : Fin n) : Prop :=
  (∃ s, Wedge C j.castSucc s ∧ PositivePair C j.succ) ∨
  (∃ s, PositivePair C j.castSucc ∧ Wedge C j.succ s)

def OppositeWedges (C : DiskChain n) (j : Fin n) : Prop :=
  ∃ s, Wedge C j.castSucc s ∧ Wedge C j.succ (opposite s)

theorem slack_gate_cases (j : Fin n) (hs : |C.d j.castSucc.succ| < C.g j.castSucc.succ)
    (hb : BlockCondition C)
    (ha : 0 < C.rail j.castSucc upper + C.rail j.succ upper ∧
          0 < C.rail j.castSucc lower + C.rail j.succ lower) :
    SingleWedge C j ∨ OppositeWedges C j := by
  rcases positive_pair_or_wedge C j.castSucc with hl | ⟨s, hl⟩ <;>
    rcases positive_pair_or_wedge C j.succ with hr | ⟨t, hr⟩
  · exact (hb.not_both_positive j hs ⟨hl, hr⟩).elim
  · exact .inl (.inr ⟨t, hl, hr⟩)
  · exact .inl (.inl ⟨s, hl, hr⟩)
  · have hne : s ≠ t := by
      rintro rfl
      have hsum : 0 < C.rail j.castSucc s + C.rail j.succ s := by
        cases s
        · exact ha.1
        · exact ha.2
      rw [hl.zero, hr.zero, add_zero] at hsum
      exact lt_irrefl _ hsum
    have ht : t = opposite s := by
      cases s <;> cases t <;> first | rfl | exact (hne rfl).elim
    exact .inr ⟨s, hl, ht ▸ hr⟩

end DelaunayChains.SaturatedGates
