module

public import DelaunayDirect.DelaunayCompletion.AnnihilatingPolynomials
public import Mathlib.Topology.Instances.Rat
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Filter Polynomial Set Topology

variable {p : ℚ[X]} {x : ℝ}

namespace RootSeparation

open Annihilator

def removePowers (p : ℚ[X]) : ℚ[X] := reciprocal (reciprocal p)

theorem natDegree_removePowers (p : ℚ[X]) :
    (removePowers p).natDegree = p.natDegree - p.natTrailingDegree := by
  rw [removePowers, reciprocal_eq_reverse, reciprocal_eq_reverse, reverse_natDegree,
    natTrailingDegree_reverse, Nat.sub_zero, reverse_natDegree]

theorem coeff_removePowers (p : ℚ[X]) (i : ℕ) :
    (removePowers p).coeff i = p.coeff (i + p.natTrailingDegree) := by
  have hd := p.natDegree_eq_reverse_natDegree_add_natTrailingDegree
  rw [← reciprocal_eq_reverse] at hd
  rcases le_or_gt i (reciprocal p).natDegree with hi | hi
  · rw [removePowers, coeff_reciprocal _ hi, coeff_reciprocal p (by omega)]
    congr 1
    omega
  · have hlow : (removePowers p).natDegree < i := by
      rwa [natDegree_removePowers, ← natDegree_reciprocal]
    rw [coeff_eq_zero_of_natDegree_lt hlow, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem removePowers_mul_X_pow (p : ℚ[X]) :
    removePowers p * X ^ p.natTrailingDegree = p := by
  ext i
  rw [coeff_mul_X_pow']
  split
  · rename_i hi
    rw [coeff_removePowers, Nat.sub_add_cancel hi]
  · rename_i hi
    exact (coeff_eq_zero_of_lt_natTrailingDegree (lt_of_not_ge hi)).symm

theorem constant_ne_zero (hp : p ≠ 0) : (removePowers p).coeff 0 ≠ 0 := by
  rw [coeff_removePowers, zero_add, coeff_natTrailingDegree_ne_zero]
  exact hp

theorem aeval_removePowers_eq_zero_iff (hp : p ≠ 0) (x : ℝ) :
    aeval x (removePowers p) = 0 ↔ x ≠ 0 ∧ aeval x p = 0 := by
  rw [removePowers, aeval_reciprocal_eq_zero_iff (reciprocal_ne_zero hp),
    aeval_reciprocal_eq_zero_iff hp, inv_inv]
  simp

def tailBound (p : ℚ[X]) (r : ℚ) : ℚ :=
  ∑ k ∈ Finset.range p.natDegree, |p.coeff (k + 1)| * r ^ (k + 1)

theorem abs_aeval_sub_le (p : ℚ[X]) {r : ℚ} (hx : |x| ≤ (r : ℝ)) :
    |aeval x p - (p.coeff 0 : ℝ)| ≤ (tailBound p r : ℝ) := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ', pow_zero, Rat.smul_def,
    mul_one, add_sub_cancel_right, tailBound, Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Rat.smul_def, abs_mul, abs_pow, Rat.cast_mul, Rat.cast_abs, Rat.cast_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (abs_nonneg _)

theorem aeval_ne_zero_of_bound {r : ℚ} (hb : tailBound p r < |p.coeff 0|)
    (hx : |x| ≤ (r : ℝ)) : aeval x p ≠ 0 := by
  have h := (abs_aeval_sub_le p hx).trans_lt (Rat.cast_lt.mpr hb)
  intro hz
  rw [hz, zero_sub, abs_neg, Rat.cast_abs] at h
  exact lt_irrefl _ h

def dyadic (n : ℕ) : ℚ := (1 / 2 : ℚ) ^ (n + 1)

theorem dyadic_pos (n : ℕ) : 0 < dyadic n := by
  unfold dyadic
  positivity

theorem dyadic_lt_one (n : ℕ) : dyadic n < 1 :=
  pow_lt_one₀ (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num) (Nat.succ_ne_zero n)

theorem tendsto_dyadic : Tendsto dyadic atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℚ) ≤ 1 / 2)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)

theorem tendsto_tailBound (p : ℚ[X]) :
    Tendsto (fun n => tailBound p (dyadic n)) atTop (𝓝 0) := by
  have h (k : ℕ) : Tendsto (fun n => |p.coeff (k + 1)| * dyadic n ^ (k + 1))
      atTop (𝓝 0) := by
    simpa using (tendsto_dyadic.pow (k + 1)).const_mul |p.coeff (k + 1)|
  simpa only [tailBound, Finset.sum_const_zero] using
    tendsto_finsetSum (a := fun _ => (0 : ℚ)) (Finset.range p.natDegree) fun k _ => h k

theorem eventually_bound (hc : p.coeff 0 ≠ 0) :
    ∀ᶠ n in atTop, tailBound p (dyadic n) < |p.coeff 0| :=
  (tendsto_tailBound p).eventually_lt_const (abs_pos.mpr hc)

def firstIndex (p : ℚ[X]) (hc : p.coeff 0 ≠ 0) : ℕ :=
  Nat.find (eventually_bound hc).exists

theorem firstIndex_spec (hc : p.coeff 0 ≠ 0) :
    tailBound p (dyadic (firstIndex p hc)) < |p.coeff 0| :=
  Nat.find_spec (eventually_bound hc).exists

theorem firstIndex_le (hc : p.coeff 0 ≠ 0) {n : ℕ}
    (hn : tailBound p (dyadic n) < |p.coeff 0|) : firstIndex p hc ≤ n :=
  Nat.find_min' (eventually_bound hc).exists hn

def radius (p : ℚ[X]) (hp : p ≠ 0) : ℚ :=
  dyadic (firstIndex (removePowers p) (constant_ne_zero hp))

theorem radius_pos (hp : p ≠ 0) : 0 < radius p hp := dyadic_pos _

theorem radius_lt_one (hp : p ≠ 0) : radius p hp < 1 := dyadic_lt_one _

theorem radius_bound (hp : p ≠ 0) :
    tailBound (removePowers p) (radius p hp) < |(removePowers p).coeff 0| :=
  firstIndex_spec (constant_ne_zero hp)

theorem radius_C_mul_X_pow (c : ℚ) (m : ℕ) (hp : C c * X ^ m ≠ (0 : ℚ[X])) :
    radius (C c * X ^ m) hp = 1 / 2 := by
  have he : removePowers (C c * X ^ m) = C c := by
    rw [removePowers, reciprocal_eq_reverse, reciprocal_eq_reverse, reverse_mul_X_pow,
      reverse_C, reverse_C]
  have hc := constant_ne_zero hp
  have h0 : firstIndex _ hc = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply firstIndex_le
    rw [tailBound, he, natDegree_C, Finset.range_zero, Finset.sum_empty, abs_pos]
    rwa [he] at hc
  rw [radius, h0, dyadic, pow_one]

def interval (p : ℚ[X]) (hp : p ≠ 0) : RatInterval :=
  ⟨-radius p hp, radius p hp⟩

theorem mem_interval_iff (hp : p ≠ 0) :
    x ∈ (interval p hp).carrier ↔ |x| ≤ (radius p hp : ℝ) := by
  rw [interval, RatInterval.carrier, mem_Icc, abs_le, Rat.cast_neg]

theorem no_nonzero_root (hp : p ≠ 0) (hx : x ∈ (interval p hp).carrier)
    (hne : x ≠ 0) : aeval x p ≠ 0 := by
  intro hroot
  exact aeval_ne_zero_of_bound (radius_bound hp) ((mem_interval_iff hp).mp hx)
    ((aeval_removePowers_eq_zero_iff hp x).mpr ⟨hne, hroot⟩)

end RootSeparation

open RootSeparation

theorem Annihilates.mem_interval_iff (h : Annihilates p x) :
    x ∈ (interval p h.ne_zero).carrier ↔ x = 0 := by
  refine ⟨fun hx => by_contra fun hne => no_nonzero_root h.ne_zero hx hne h.root, ?_⟩
  rintro rfl
  rw [RootSeparation.mem_interval_iff, abs_zero]
  exact (Rat.cast_pos.mpr (radius_pos h.ne_zero)).le

end DelaunayDirect.DelaunayCompletion
