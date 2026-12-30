import DelaunayChains.IntegerCoordinates.SwapSuccessors

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Equiv

variable {A : Type*} [DecidableEq A] {ι R : Perm A} {a b : A} (ha : ι a = b) (hb : ι b = a)

def remainingReversal : Perm (RemainingEnds a b) :=
  restrictFixedEnds (σ := ι * swap a b) (a := a) (b := b)
    (by rw [Perm.mul_apply, swap_apply_left, hb]) (by rw [Perm.mul_apply, swap_apply_right, ha])

@[simp] theorem remainingReversal_apply (x : RemainingEnds a b) :
    (remainingReversal ha hb x).val = ι x := by
  rw [remainingReversal, restrictFixedEnds_apply, Perm.mul_apply,
    swap_apply_of_ne_of_ne x.property.1 x.property.2]

theorem remainingReversal_involutive (hi : Function.Involutive ι) :
    Function.Involutive (remainingReversal ha hb) := by
  intro x
  exact Subtype.ext (by rw [remainingReversal_apply, remainingReversal_apply, hi])

theorem remainingReversal_ne (hi : ∀ x, ι x ≠ x) (x : RemainingEnds a b) :
    remainingReversal ha hb x ≠ x :=
  fun he => hi x ((remainingReversal_apply ha hb x).symm.trans (congrArg Subtype.val he))

theorem skipEnds_mul_remainingReversal (R : Perm A) :
    skipEnds R a b * remainingReversal ha hb = skipEnds (R * ι * swap a b) a b := by
  rw [remainingReversal, skipEnds_mul_restrictFixedEnds, mul_assoc]

include ha hb in
private theorem cancel_reversal_swaps (R : Perm A) :
    R * swap a b * ι * swap a b = R * ι := by
  rw [mul_assoc (R * swap a b), mul_swap_eq_swap_mul ι, ha, hb,
    swap_comm b a, ← mul_assoc, mul_swap_mul_self]

theorem skipEnds_swap_mul_remainingReversal (R : Perm A) :
    skipEnds (R * swap a b) a b * remainingReversal ha hb = skipEnds (R * ι) a b := by
  rw [skipEnds_mul_remainingReversal, cancel_reversal_swaps ha hb]

variable [Finite A]

theorem cycleCount_skipEnds_mul_remainingReversal
    (hs : ∀ x, ∃ y : RemainingEnds a b, R.SameCycle x y) :
    cycleCount (skipEnds R a b * remainingReversal ha hb) = cycleCount (R * ι * swap a b) := by
  rw [skipEnds_mul_remainingReversal]
  apply cycleCount_skipEnds
  rw [exists_remainingEnd_iff] at hs ⊢
  simpa only [Perm.mul_apply, swap_apply_left, swap_apply_right, ha, hb] using hs

theorem contraction_cycleCounts (h : ¬R.SameCycle a b)
    (hs : ∀ x, ∃ y : RemainingEnds a b, (R * swap a b).SameCycle x y) :
    cycleCount (skipEnds (R * swap a b) a b) + 1 = cycleCount R ∧
    cycleCount (skipEnds (R * swap a b) a b * remainingReversal ha hb) = cycleCount (R * ι) := by
  constructor
  · rw [cycleCount_skipEnds hs, cycleCount_mul_swap_of_not_sameCycle h]
  rw [cycleCount_skipEnds_mul_remainingReversal ha hb hs, cancel_reversal_swaps ha hb]

theorem deletion_cycleCounts (hab : a ≠ b)
    (hs : ∀ x, ∃ y : RemainingEnds a b, R.SameCycle x y) :
    cycleCount (skipEnds R a b) = cycleCount R ∧
    cycleCount (R * ι) ≤ cycleCount (skipEnds R a b * remainingReversal ha hb) + 1 := by
  refine ⟨cycleCount_skipEnds hs, ?_⟩
  rw [cycleCount_skipEnds_mul_remainingReversal ha hb hs]
  exact cycleCount_le_mul_swap_add_one _ hab

end DelaunayChains.IntegerCoordinates
