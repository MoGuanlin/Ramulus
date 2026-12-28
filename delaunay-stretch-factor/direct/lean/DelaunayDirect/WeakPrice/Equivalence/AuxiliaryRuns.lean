module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySeparator
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel

@[expose] public section

namespace DelaunayDirect.SaturatedPrice

open Set

variable {n : ℕ}

namespace BoundaryRun

variable (a b : Fin (n + 1))

def steps : ℕ := (b - a).val

theorem steps_le : steps a b ≤ n := Nat.le_of_lt_succ (b - a).isLt

@[simp] theorem steps_eq_zero_iff : steps a b = 0 ↔ a = b := by
  rw [steps, Fin.val_eq_zero_iff, sub_eq_zero, eq_comm]

theorem steps_skip_first {a b : Fin (n + 1)} (h : a ≠ b) :
    steps (a + 1) b + 1 = steps a b := by
  have hne := sub_ne_zero.mpr h.symm
  rw [steps, sub_add_eq_sub_sub, Fin.val_sub_one_of_ne_zero hne]
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hne))

theorem steps_complement : steps (a + 1) b + steps b a = n := by
  have h : b - (a + 1) = (a - b).rev := by
    rw [← Fin.last_sub, eq_neg_of_add_eq_zero_left (Fin.last_add_one n)]
    abel
  rw [steps, h, steps, Fin.rev_add_cast]

theorem steps_add_of_ne {a b : Fin (n + 1)} (h : a ≠ b) :
    steps a b + steps b a = n + 1 := by
  have := steps_complement a b
  rw [← steps_skip_first h]
  omega

open scoped Fin.NatCast

def forward (t : Fin (steps a b + 1)) : Fin (n + 1) := a + (t.val : Fin (n + 1))

def backward (t : Fin (steps b a + 1)) : Fin (n + 1) := a - (t.val : Fin (n + 1))

@[simp] theorem forward_zero : forward a b 0 = a := by simp [forward]

@[simp] theorem backward_zero : backward a b 0 = a := by simp [backward]

@[simp] theorem forward_last : forward a b (Fin.last _) = b := by
  simp [forward, steps]

@[simp] theorem backward_last : backward a b (Fin.last _) = b := by
  simp [backward, steps]

theorem forward_step (t : Fin (steps a b)) :
    forward a b t.succ = forward a b t.castSucc + 1 := by
  simp [forward, add_assoc]

theorem backward_step (t : Fin (steps b a)) :
    backward a b t.succ + 1 = backward a b t.castSucc := by
  simp [backward, sub_add_eq_sub_sub]

@[simp] theorem steps_forward (t : Fin (steps a b + 1)) :
    steps a (forward a b t) = t.val := by
  rw [steps, forward, add_sub_cancel_left]
  exact Fin.val_cast_of_lt (t.isLt.trans_le (Nat.succ_le_succ (steps_le a b)))

@[simp] theorem steps_backward (t : Fin (steps b a + 1)) :
    steps (backward a b t) a = t.val := by
  rw [steps, backward, sub_sub_cancel]
  exact Fin.val_cast_of_lt (t.isLt.trans_le (Nat.succ_le_succ (steps_le b a)))

theorem forward_injective : Function.Injective (forward a b) := by
  intro s t h
  exact Fin.ext (by simpa only [steps_forward] using congrArg (steps a) h)

theorem backward_injective : Function.Injective (backward a b) := by
  intro s t h
  exact Fin.ext (by simpa only [steps_backward] using congrArg (fun k => steps k a) h)

theorem mem_range_forward (k : Fin (n + 1)) :
    k ∈ range (forward a b) ↔ steps a k ≤ steps a b := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [steps_forward]
    exact Nat.le_of_lt_succ t.isLt
  · intro h
    exact ⟨⟨steps a k, Nat.lt_succ_of_le h⟩, by simp [forward, steps]⟩

theorem mem_range_backward (k : Fin (n + 1)) :
    k ∈ range (backward a b) ↔ steps k a ≤ steps b a := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [steps_backward]
    exact Nat.le_of_lt_succ t.isLt
  · intro h
    exact ⟨⟨steps k a, Nat.lt_succ_of_le h⟩, by simp [backward, steps]⟩

def forwardSide (t : Fin (steps a b)) : Fin (n + 1) := forward a b t.castSucc

def backwardSide (t : Fin (steps b a)) : Fin (n + 1) := backward a b t.succ

theorem mem_range_forwardSide (k : Fin (n + 1)) :
    k ∈ range (forwardSide a b) ↔ k ∈ range (forward a b) ∧ k ≠ b := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨t.castSucc, rfl⟩, ?_⟩
    exact fun h => t.castSucc_ne_last
      (forward_injective a b (h.trans (forward_last a b).symm))
  · rintro ⟨⟨s, rfl⟩, h⟩
    rcases Fin.eq_castSucc_or_eq_last s with ⟨t, rfl⟩ | rfl
    · exact ⟨t, rfl⟩
    · exact (h (forward_last a b)).elim

theorem mem_range_backwardSide (k : Fin (n + 1)) :
    k ∈ range (backwardSide a b) ↔ k ∈ range (backward a b) ∧ k ≠ a := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨t.succ, rfl⟩, ?_⟩
    exact fun h => t.succ_ne_zero
      (backward_injective a b (h.trans (backward_zero a b).symm))
  · rintro ⟨⟨s, rfl⟩, h⟩
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨t, rfl⟩
    · exact (h (backward_zero a b)).elim
    · exact ⟨t, rfl⟩

end BoundaryRun

namespace InternalRuns

open BoundaryRun

variable (i j : Fin (n + 1))

abbrev lowerSteps := steps (i + 1) j

abbrev upperSteps := steps (j + 1) i

abbrev lower := forward (i + 1) j

abbrev upper := backward i (j + 1)

abbrev lowerSide := forwardSide (i + 1) j

abbrev upperSide := backwardSide i (j + 1)

@[simp] theorem lower_zero : lower i j 0 = i + 1 := forward_zero _ _

@[simp] theorem lower_last : lower i j (Fin.last _) = j := forward_last _ _

@[simp] theorem upper_zero : upper i j 0 = i := backward_zero _ _

@[simp] theorem upper_last : upper i j (Fin.last _) = j + 1 := backward_last _ _

theorem lower_step (t : Fin (lowerSteps i j)) :
    lower i j t.castSucc = lowerSide i j t ∧ lower i j t.succ = lowerSide i j t + 1 :=
  ⟨rfl, forward_step _ _ t⟩

variable {i j}

theorem step_counts (hij : i ≠ j) :
    lowerSteps i j + 1 = (j - i).val ∧ upperSteps i j + 1 = (i - j).val :=
  ⟨steps_skip_first hij, steps_skip_first hij.symm⟩

theorem steps_total (hij : i ≠ j) : lowerSteps i j + upperSteps i j + 2 = n + 1 := by
  rw [show lowerSteps i j + upperSteps i j + 2 =
      (lowerSteps i j + 1) + (upperSteps i j + 1) by omega,
    (step_counts hij).1, (step_counts hij).2]
  exact steps_add_of_ne hij

variable (hij : i ≠ j)
include hij

theorem vertex_partition (k : Fin (n + 1)) :
    k ∈ range (upper i j) ↔ k ∉ range (lower i j) := by
  rw [upper, lower, mem_range_backward, mem_range_forward]
  have h := steps_total hij
  unfold lowerSteps upperSteps at h
  have := steps_complement i k
  omega

theorem side_partition (k : Fin (n + 1)) :
    k ∈ range (Sum.elim (lowerSide i j) (upperSide i j)) ↔ k ≠ i ∧ k ≠ j := by
  rw [Set.Sum.elim_range, mem_union, lowerSide, upperSide, mem_range_forwardSide,
    mem_range_backwardSide]
  have hi : i ∉ range (lower i j) := (vertex_partition hij i).mp ⟨0, upper_zero i j⟩
  have hj : j ∈ range (lower i j) := ⟨_, lower_last i j⟩
  constructor
  · rintro (⟨hl, hkj⟩ | ⟨hu, hki⟩)
    · exact ⟨fun h => hi (h ▸ hl), hkj⟩
    · exact ⟨hki, fun h => (vertex_partition hij k).mp hu (h.symm ▸ hj)⟩
  · rintro ⟨hki, hkj⟩
    by_cases h : k ∈ range (lower i j)
    · exact Or.inl ⟨h, hkj⟩
    · exact Or.inr ⟨(vertex_partition hij k).mpr h, hki⟩

end InternalRuns

namespace Separator.IsSide

open TerminalRefinement InternalRuns

variable {d e : Separator} {c : ℂ} {ρ : ℝ} {θ : Fin (n + 1) → ℝ} {i j : Fin (n + 1)}
  (hi : d.IsSide c ρ θ i) (hθ : Ordered θ) (hρ : 0 < ρ)
  (hj : e.IsSide c ρ θ j) (hlt : d.u < e.u)
include hi hθ hρ hj hlt

theorem run_endpoints :
    let v k := circleMap c ρ (θ k)
    (v (InternalRuns.lower i j 0) = d.L ∧ v (InternalRuns.lower i j (Fin.last _)) = e.L) ∧
    (v (InternalRuns.upper i j 0) = d.U ∧ v (InternalRuns.upper i j (Fin.last _)) = e.U) := by
  obtain ⟨_, ⟨hu, hl⟩, hl', hu'⟩ := hi.entry_exit_order hθ hρ hj hlt
  simp only [lower_zero, lower_last, upper_zero, upper_last]
  exact ⟨⟨hl, hl'⟩, hu, hu'⟩

end Separator.IsSide

end DelaunayDirect.SaturatedPrice
