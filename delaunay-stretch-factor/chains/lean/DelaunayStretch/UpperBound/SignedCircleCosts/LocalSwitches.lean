module

public import DelaunayStretch.UpperBound.SignedCircleCosts.Outward
public import DelaunayStretch.UpperBound.SignedCircleCosts.TaggedDisk

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set Side

variable {n : ℕ} {A : DiskChain n} {i : Fin (n + 1)} {j : Fin (n + 2)}
  {O : Disk} {a φ b ψ : ℝ}

theorem levelWidth_nonneg (A : DiskChain n) (j : Fin (n + 2)) : 0 ≤ A.h j :=
  div_nonneg dist_nonneg zero_le_two

structure IsSwitch (A : DiskChain n) (i : Fin (n + 1)) : Prop where
  in_pos : 0 < A.h i.castSucc
  out_pos : 0 < A.h i.succ
  opposite : A.d i.castSucc * A.d i.succ < 0

theorem isSwitch_iff_levelSign :
    IsSwitch A i ↔ levelSign A i.castSucc * levelSign A i.succ < 0 := by
  have hn (k : Fin (n + 2)) : 0 ≤ 2 * A.h k :=
    mul_nonneg zero_le_two (levelWidth_nonneg A k)
  rw [levelSign, levelSign, div_mul_div_comm, div_neg_iff,
    or_iff_right (fun h => (mul_nonneg (hn _) (hn _)).not_gt h.2)]
  constructor
  · exact fun h => ⟨h.opposite, mul_pos (mul_pos zero_lt_two h.in_pos)
      (mul_pos zero_lt_two h.out_pos)⟩
  · rintro ⟨hd, hp⟩
    exact ⟨(mul_pos_iff_of_pos_left zero_lt_two).mp (pos_of_mul_pos_left hp (hn _)),
      (mul_pos_iff_of_pos_left zero_lt_two).mp (pos_of_mul_pos_right hp (hn _)), hd⟩

theorem GateAt.width_pos_iff (h : GateAt A j O a φ) :
    0 < A.h j ↔ a ∈ Ioo 0 π := by
  rw [← h.width_eq, halfWidth, mul_pos_iff_of_pos_left O.radius_pos]
  refine ⟨fun hp => ?_, sin_pos_of_mem_Ioo⟩
  rcases h.gate with ⟨ha, _⟩ | ⟨ha, _, _⟩
  · exact ha
  · rcases ha with rfl | rfl <;> simp at hp

def SaturatedGates (A : DiskChain n) (i : Fin (n + 1)) : Prop :=
  ∀ k : Fin n, k.castSucc.succ = i.castSucc ∨ k.castSucc.succ = i.succ →
    |A.d k.castSucc.succ| = A.g k.castSucc.succ

theorem saturatedGates_iff :
    SaturatedGates A i ↔
      (0 < A.h i.castSucc → |A.d i.castSucc| = A.g i.castSucc) ∧
      (0 < A.h i.succ → |A.d i.succ| = A.g i.succ) := by
  constructor
  · intro hs
    have h (j : Fin (n + 2)) (hj : j = i.castSucc ∨ j = i.succ) (hp : 0 < A.h j) :
        |A.d j| = A.g j := by
      cases j using Fin.cases with
      | zero => simp [DiskChain.h] at hp
      | succ k =>
        cases k using Fin.lastCases with
        | last => simp [DiskChain.h] at hp
        | cast k => exact hs k hj
    exact ⟨h _ (.inl rfl), h _ (.inr rfl)⟩
  · rintro ⟨hin, hout⟩ k hk
    have hp : 0 < A.h k.castSucc.succ := half_pos (A.g_pos k)
    rcases hk with hk | hk <;> rw [hk] at hp ⊢
    · exact hin hp
    · exact hout hp

theorem abs_levelSign_eq_one_iff (hp : 0 < A.h j) :
    |levelSign A j| = 1 ↔ |A.d j| = A.g j := by
  have hg := mul_pos zero_lt_two hp
  rw [levelSign, abs_div, abs_of_pos hg, div_eq_iff hg.ne', one_mul, DiskChain.h,
    mul_div_cancel₀ _ two_ne_zero]

namespace SaturatedGates

theorem of_isSigned (hs : A.IsSigned) (i : Fin (n + 1)) : SaturatedGates A i :=
  fun k _ => hs.2 k

variable (hs : SaturatedGates A i)
include hs

theorem abs_sign (hj : j = i.castSucc ∨ j = i.succ) (hp : 0 < A.h j) :
    |levelSign A j| = 1 := by
  apply (abs_levelSign_eq_one_iff hp).mpr
  rcases hj with rfl | rfl
  · exact (saturatedGates_iff.mp hs).1 hp
  · exact (saturatedGates_iff.mp hs).2 hp

theorem switch_iff (g : DiskGates A i a φ b ψ) :
    IsSwitch A i ↔ 0 < a ∧ b < π ∧ levelSign A i.succ = -levelSign A i.castSucc := by
  constructor
  · intro h
    refine ⟨(g.entrance.width_pos_iff.mp h.in_pos).1, (g.exit.width_pos_iff.mp h.out_pos).2, ?_⟩
    have he := hs.abs_sign (.inl rfl) h.in_pos
    have hf := hs.abs_sign (.inr rfl) h.out_pos
    rcases abs_eq_abs.mp (hf.trans he.symm) with heq | heq
    · have hn := isSwitch_iff_levelSign.mp h
      rw [heq, ← sq] at hn
      exact ((sq_nonneg _).not_gt hn).elim
    · exact heq
  · rintro ⟨ha, hb, he⟩
    have hp := g.entrance.width_pos_iff.mpr ⟨ha, g.lt.trans hb⟩
    rw [isSwitch_iff_levelSign, he, mul_neg, ← abs_mul_abs_self,
      hs.abs_sign (.inl rfl) hp, one_mul, neg_lt_zero]
    exact zero_lt_one

variable (hend : A.d (Fin.last (n + 1)) = 0)
include hend

theorem wedge_of_tied (g : DiskGates A i a φ b ψ)
    (ht : A.rail i upper = 0 ∨ A.rail i lower = 0) :
    Wedge a φ b ψ (levelSign A i.castSucc) (levelSign A i.succ) := by
  have hnt (hi : i = 0 ∨ i = Fin.last n) : False :=
    (not_or.mpr ⟨(g.rail_pos_of_terminal hi upper).ne', (g.rail_pos_of_terminal hi lower).ne'⟩) ht
  have ha : 0 < a := by
    cases i using Fin.cases with
    | zero => exact (hnt (.inl rfl)).elim
    | succ k =>
      have he := g.entrance
      rw [Fin.castSucc_succ] at he
      exact he.proper_angle.1
  have hb : b < π := by
    cases i using Fin.lastCases with
    | last => exact (hnt (.inr rfl)).elim
    | cast k => exact g.exit.proper_angle.2
  exact ⟨ha, g.lt, hb, hs.abs_sign (.inl rfl) (g.entrance.width_pos_iff.mpr ⟨ha, g.lt.trans hb⟩),
    hs.abs_sign (.inr rfl) (g.exit.width_pos_iff.mpr ⟨ha.trans g.lt, hb⟩),
    g.turn hend, g.tied_iff.mpr ht⟩

theorem switch_of_tied (g : DiskGates A i a φ b ψ)
    (ht : A.rail i upper = 0 ∨ A.rail i lower = 0) : IsSwitch A i := by
  have hw := hs.wedge_of_tied hend g ht
  exact (hs.switch_iff g).mpr ⟨hw.start_pos, hw.end_lt, hw.sign_change⟩

section

variable (g : DiskGates A i a φ b ψ) (h : IsSwitch A i)
include g h

theorem switch_turn_eq : ψ - φ = levelSign A i.castSucc * (sin a + sin b) := by
  rw [g.turn hend, ((hs.switch_iff g).mp h).2.2, neg_mul, sub_neg_eq_add, mul_add]

theorem switch_turn : |ψ - φ| = sin a + sin b := by
  rw [hs.switch_turn_eq hend g h, abs_mul, hs.abs_sign (.inl rfl) h.in_pos, one_mul,
    abs_of_pos (add_pos (sin_pos_of_mem_Ioo (g.entrance.width_pos_iff.mp h.in_pos))
      (sin_pos_of_mem_Ioo (g.exit.width_pos_iff.mp h.out_pos)))]

theorem switch_gap : sin a + sin b ≤ b - a :=
  (hs.switch_turn hend g h).symm.trans_le g.turn_bound

theorem nonacute_switch_ratio (hna : π / 2 ≤ a) :
    A.h i.succ / A.h i.castSucc < (π / 2 - 1) / 2 := by
  rw [← g.exit.width_eq, ← g.entrance.width_eq, halfWidth, halfWidth,
    mul_div_mul_left _ _ (A.disk i).radius_pos.ne']
  exact nonacute_switch_ratio_bound hna g.lt (g.exit.width_pos_iff.mp h.out_pos).2
    (hs.switch_gap hend g h)

end

end SaturatedGates

end DelaunayStretch.SignedCircleCosts
