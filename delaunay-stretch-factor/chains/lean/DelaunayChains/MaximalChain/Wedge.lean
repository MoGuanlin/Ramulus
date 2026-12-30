module

public import DelaunayChains.MaximalChain.PositiveRails
import Mathlib.Data.Nat.Find

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n k : ℕ} (C : DiskChain n)

theorem terminal_rails_pos (s : Side) :
    0 < C.rail 0 s ∧ 0 < C.rail (Fin.last n) s := by
  have pos (i : Fin (n + 1)) (hne : C.pos (tag i.castSucc s) ≠ C.pos (tag i.succ s)) :
      0 < C.rail i s :=
    lt_of_le_of_ne (C.weight_nonneg (.rail i s)) fun h => hne ((C.rail_eq_zero_iff i s).mp h.symm)
  cases n with
  | zero => exact ⟨pos _ (dist_pos.mp C.L_pos), pos _ (dist_pos.mp C.L_pos)⟩
  | succ n =>
    have off (j : Fin (n + 1)) : y (C.pos (.gate j s)) ≠ 0 := by
      cases s
      · exact (C.straddle j).1.ne'
      · exact (C.straddle j).2.ne
    constructor <;> apply pos
    · change C.pos .source ≠ C.pos (tag (0 : Fin (n + 1)).castSucc.succ s)
      rw [tag_gate]
      exact fun he => off 0 ((congrArg y he.symm).trans C.source_axis)
    · rw [Fin.succ_last, tag_last, ← Fin.succ_last, Fin.castSucc_succ, tag_gate]
      exact fun he => off _ ((congrArg y he).trans C.sink_axis)

theorem axisContact_tag (l : Fin (n + 2)) :
    axisContact (C.pos (tag l upper)) (C.pos (tag l lower)) = C.contact l := by
  cases l using Fin.cases with
  | zero => rw [tag_zero, tag_zero, axisContact, AffineMap.lineMap_same_apply, C.start]
  | succ l =>
    cases l using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last, tag_last, axisContact, AffineMap.lineMap_same_apply, C.finish]
    | cast j => rw [tag_gate, tag_gate, axisContact_eq_contact]

theorem not_both_rails_zero (i : Fin (n + 1)) :
    ¬ (C.rail i upper = 0 ∧ C.rail i lower = 0) := by
  rintro ⟨ha, hb⟩
  apply (C.contacts i.castSucc_lt_succ).ne
  apply congrArg x
  rw [← axisContact_tag C i.castSucc, ← axisContact_tag C i.succ,
    (C.rail_eq_zero_iff _ _).mp ha, (C.rail_eq_zero_iff _ _).mp hb]

def UpperWedge (D : DiskChain (n + 1)) (j : Fin n) : Prop :=
  D.pos (.gate j.castSucc upper) = D.pos (.gate j.succ upper)

theorem upperWedge_iff (D : DiskChain (n + 1)) (j : Fin n) :
    UpperWedge D j ↔ D.rail j.castSucc.succ upper = 0 := by
  rw [D.rail_eq_zero_iff, Fin.castSucc_succ, tag_gate, ← Fin.castSucc_succ j, tag_gate]
  rfl

theorem UpperWedge.lower_pos {D : DiskChain (n + 1)} {j : Fin n} (h : UpperWedge D j) :
    0 < D.rail j.castSucc.succ lower :=
  lt_of_le_of_ne (D.weight_nonneg (.rail _ lower)) fun he =>
    not_both_rails_zero D _ ⟨(upperWedge_iff D j).mp h, he.symm⟩

structure UnusedLower (k : ℕ) (D : DiskChain n) (i : Fin (n + 1)) : Prop where
  normalized : IsNormalized D
  count : n + 1 ≤ k
  maximal : D.P = R_n k
  positive : 0 < D.rail i lower
  unused : ¬ Critical D.weight (.rail i lower)

namespace UnusedLower

variable {C} {i : Fin (n + 1)} (h : UnusedLower k C i)
include h

theorem upper_zero : C.rail i upper = 0 := by
  by_contra he
  apply h.unused
  apply critical_of_both_pos i h.normalized h.count h.maximal _ lower
  rintro (_ | _)
  · exact lt_of_le_of_ne (C.weight_nonneg (.rail i upper)) (Ne.symm he)
  · exact h.positive

theorem exists_least :
    ∃ (m : ℕ) (D : DiskChain (m + 1)) (j : Fin m),
      UnusedLower k D j.castSucc.succ ∧ UpperWedge D j ∧
      ∀ {p : ℕ} {E : DiskChain p} {a : Fin (p + 1)},
        UnusedLower k E a → j.val + 1 ≤ a.val := by
  classical
  let atIndex := fun l : ℕ => ∃ (p : ℕ) (E : DiskChain p) (a : Fin (p + 1)),
    UnusedLower k E a ∧ a.val = l
  have hex : ∃ l, atIndex l := ⟨_, n, C, i, h, rfl⟩
  obtain ⟨p, E, a, hu, ha⟩ := Nat.find_spec hex
  have hz := hu.upper_zero
  cases a using Fin.cases with
  | zero => exact ((terminal_rails_pos E upper).1.ne' hz).elim
  | succ a =>
    cases p with
    | zero => exact Fin.elim0 a
    | succ m =>
      cases a using Fin.lastCases with
      | last =>
        rw [Fin.succ_last] at hz
        exact ((terminal_rails_pos E upper).2.ne' hz).elim
      | cast j =>
        refine ⟨m, E, j, hu, (upperWedge_iff E j).mpr hz, ?_⟩
        intro q F b hb
        exact ha.trans_le (Nat.find_min' hex ⟨q, F, b, hb, rfl⟩)

end UnusedLower
end DelaunayChains.MaximalChain
