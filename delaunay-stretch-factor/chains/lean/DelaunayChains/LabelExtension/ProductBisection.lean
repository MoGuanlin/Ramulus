module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Set.Image

@[expose] public section

namespace DelaunayChains.LabelExtension

open Set

structure ParamInterval where
  lo : ℚ
  hi : ℚ
  lo_nonneg : 0 ≤ lo
  ordered : lo ≤ hi
  hi_le_one : hi ≤ 1
  deriving DecidableEq

namespace ParamInterval

def unit : ParamInterval := ⟨0, 1, le_rfl, zero_le_one, le_rfl⟩

variable (I : ParamInterval)

def mid : ℚ := (I.lo + I.hi) / 2

theorem lo_le_mid : I.lo ≤ I.mid := by
  rw [mid, le_div_iff₀ zero_lt_two, mul_two]
  exact add_le_add le_rfl I.ordered

theorem mid_le_hi : I.mid ≤ I.hi := by
  rw [mid, div_le_iff₀ zero_lt_two, mul_two]
  exact add_le_add I.ordered le_rfl

def lower : ParamInterval :=
  ⟨I.lo, I.mid, I.lo_nonneg, I.lo_le_mid, I.mid_le_hi.trans I.hi_le_one⟩

def upper : ParamInterval :=
  ⟨I.mid, I.hi, I.lo_nonneg.trans I.lo_le_mid, I.mid_le_hi, I.hi_le_one⟩

def params : Set ℝ := Icc I.lo I.hi

@[simp] theorem params_unit : unit.params = Icc (0 : ℝ) 1 := by
  simp [params, unit]

theorem params_subset : I.params ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (Rat.cast_nonneg.mpr I.lo_nonneg) (by exact_mod_cast I.hi_le_one)

theorem cast_mid : (I.mid : ℝ) = (I.lo + (I.hi : ℝ)) / 2 := by
  simp [mid]

theorem mid_mem_both : (I.mid : ℝ) ∈ I.lower.params ∩ I.upper.params :=
  ⟨⟨Rat.cast_le.mpr I.lo_le_mid, le_rfl⟩, ⟨le_rfl, Rat.cast_le.mpr I.mid_le_hi⟩⟩

theorem union_halves : I.lower.params ∪ I.upper.params = I.params :=
  Icc_union_Icc_eq_Icc I.mid_mem_both.1.1 I.mid_mem_both.2.2

theorem image_halves {X : Type*} (z : ℝ → X) :
    z '' I.lower.params ∪ z '' I.upper.params = z '' I.params := by
  rw [← image_union, I.union_halves]

end ParamInterval

inductive ProductTree (α : Type*) : Bool → Type _ where
  | leaf {b : Bool} (test : α) : ProductTree α b
  | splitLeft {b : Bool} (lower upper : ProductTree α b) : ProductTree α b
  | splitRight (lower upper : ProductTree α true) : ProductTree α true

namespace ProductTree

variable {α : Type*}

def leaves {b : Bool} : ProductTree α b → ParamInterval → ParamInterval →
    List (α × ParamInterval × ParamInterval)
  | .leaf a, I, J => [(a, I, J)]
  | .splitLeft p q, I, J => p.leaves I.lower J ++ q.leaves I.upper J
  | .splitRight p q, I, J => p.leaves I J.lower ++ q.leaves I J.upper

def splits {b : Bool} : ProductTree α b → ℕ
  | .leaf _ => 0
  | .splitLeft p q | .splitRight p q => p.splits + q.splits + 1

def depth {b : Bool} : ProductTree α b → ℕ
  | .leaf _ => 0
  | .splitLeft p q | .splitRight p q => max p.depth q.depth + 1

variable {b : Bool}

theorem right_eq_of_fixed (t : ProductTree α b) (hb : b = false)
    {a : α} {I J U V : ParamInterval} (h : (a, U, V) ∈ t.leaves I J) : V = J := by
  induction t generalizing I with
  | leaf =>
    simp only [leaves, List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.2
  | splitLeft p q ihp ihq =>
    rw [leaves, List.mem_append] at h
    exact h.elim (ihp hb) (ihq hb)
  | splitRight => contradiction

theorem length_leaves (t : ProductTree α b) (I J : ParamInterval) :
    (t.leaves I J).length = t.splits + 1 := by
  induction t generalizing I J with
  | leaf => rfl
  | splitLeft p q ihp ihq | splitRight p q ihp ihq =>
    simp only [leaves, List.length_append, ihp, ihq, splits]
    omega

theorem forall_leaves_iff (t : ProductTree α b) (Q : ParamInterval → ParamInterval → Prop)
    (left : ∀ I J, Q I J ↔ Q I.lower J ∧ Q I.upper J)
    (right : b = true → ∀ I J, Q I J ↔ Q I J.lower ∧ Q I J.upper)
    (I J : ParamInterval) :
    (∀ a U V, (a, U, V) ∈ t.leaves I J → Q U V) ↔ Q I J := by
  induction t generalizing I J with
  | leaf => simp [leaves]
  | splitLeft p q ihp ihq =>
    simp only [leaves, List.mem_append, or_imp, forall_and]
    rw [ihp right, ihq right, ← left]
  | splitRight p q ihp ihq =>
    simp only [leaves, List.mem_append, or_imp, forall_and]
    rw [ihp right, ihq right, ← right rfl]

theorem mem_iff_leaf (t : ProductTree α b) (I J : ParamInterval) (s u : ℝ) :
    s ∈ I.params ∧ u ∈ J.params ↔
      ∃ a U V, (a, U, V) ∈ t.leaves I J ∧ s ∈ U.params ∧ u ∈ V.params := by
  rw [← not_iff_not]
  simp only [not_exists, not_and]
  refine (t.forall_leaves_iff (fun U V => s ∈ U.params → u ∉ V.params) ?_ ?_ I J).symm
  · intro U V
    rw [← U.union_halves, mem_union, or_imp]
  · intro _ U V
    rw [← V.union_halves, mem_union, not_or, forall_and]

end ProductTree
end DelaunayChains.LabelExtension
