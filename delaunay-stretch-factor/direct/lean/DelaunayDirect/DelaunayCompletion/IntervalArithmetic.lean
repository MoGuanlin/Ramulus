module

public import DelaunayDirect.DelaunayCompletion.RootBisection
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Filter Set Topology

namespace RatInterval

structure Encloses (J : ℕ → RatInterval) (x : ℝ) : Prop where
  mem : ∀ n, x ∈ (J n).carrier
  tendsto_lo : Tendsto (fun n => ((J n).lo : ℝ)) atTop (𝓝 x)
  tendsto_hi : Tendsto (fun n => ((J n).hi : ℝ)) atTop (𝓝 x)

variable {I J : RatInterval} {x y : ℝ}

def add (I J : RatInterval) : RatInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi⟩

def sub (I J : RatInterval) : RatInterval :=
  ⟨I.lo - J.hi, I.hi - J.lo⟩

def mul (I J : RatInterval) : RatInterval :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
   max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩

theorem mem_add (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) : x + y ∈ (I.add J).carrier := by
  simp only [carrier, add, Rat.cast_add, mem_Icc]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem mem_sub (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) : x - y ∈ (I.sub J).carrier := by
  simp only [carrier, sub, Rat.cast_sub, mem_Icc]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private theorem mul_between {a b : ℝ} (hx : x ∈ Icc a b) (y : ℝ) :
    x * y ∈ uIcc (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact mem_uIcc_of_le (mul_le_mul_of_nonneg_right hx.1 hy) (mul_le_mul_of_nonneg_right hx.2 hy)
  · exact mem_uIcc_of_ge (mul_le_mul_of_nonpos_right hx.2 hy) (mul_le_mul_of_nonpos_right hx.1 hy)

theorem mem_mul (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) : x * y ∈ (I.mul J).carrier := by
  have h (c : ℝ) : c * y ∈ uIcc (c * J.lo) (c * J.hi) := by
    simpa only [mul_comm _ c] using mul_between hy c
  simp only [carrier, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact uIcc_subset_Icc
    (Icc_subset_Icc (min_le_left ..) (le_max_left ..) (h I.lo))
    (Icc_subset_Icc (min_le_right ..) (le_max_right ..) (h I.hi)) (mul_between hx y)

def ExcludesZero (I : RatInterval) : Prop := I.hi < 0 ∨ 0 < I.lo

instance (I : RatInterval) : Decidable I.ExcludesZero :=
  inferInstanceAs (Decidable (I.hi < 0 ∨ 0 < I.lo))

theorem excludesZero_iff : I.ExcludesZero ↔ (0 : ℝ) ∉ I.carrier := by
  rw [carrier, mem_Icc, not_and_or, not_le, not_le, or_comm]
  simp only [ExcludesZero, Rat.cast_pos, Rat.cast_lt_zero]

def inv (I : RatInterval) (_h : I.ExcludesZero) : RatInterval := ⟨I.hi⁻¹, I.lo⁻¹⟩

theorem mem_inv (hx : x ∈ I.carrier) (h : I.ExcludesZero) : x⁻¹ ∈ (I.inv h).carrier := by
  simp only [carrier, inv, Rat.cast_inv, mem_Icc]
  rcases h with hn | hp
  · have hh : (I.hi : ℝ) < 0 := Rat.cast_lt_zero.mpr hn
    have hx' := hx.2.trans_lt hh
    exact ⟨(inv_le_inv_of_neg hh hx').mpr hx.2,
      (inv_le_inv_of_neg hx' (hx.1.trans_lt hx')).mpr hx.1⟩
  · have hl : (0 : ℝ) < I.lo := Rat.cast_pos.mpr hp
    exact ⟨inv_anti₀ (hl.trans_le hx.1) hx.2, inv_anti₀ hl hx.1⟩

end RatInterval

theorem AlgebraicInput.Represents.encloses {a : AlgebraicInput} {x : ℝ} (h : a.Represents x) :
    RatInterval.Encloses a.enclosure x :=
  ⟨h.mem_enclosure, h.tendsto_endpoints.1, h.tendsto_endpoints.2⟩

namespace RatInterval

variable {J K : ℕ → RatInterval} {x y : ℝ}

theorem Encloses.tendsto_of_mem (hx : Encloses J x) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ (J n).carrier) : Tendsto u atTop (𝓝 x) :=
  hx.tendsto_lo.squeeze hx.tendsto_hi (fun n => (hu n).1) (fun n => (hu n).2)

theorem Encloses.tendsto_width (hx : Encloses J x) :
    Tendsto (fun n => ((J n).width : ℝ)) atTop (𝓝 0) := by
  simpa only [width, Rat.cast_sub, sub_self] using hx.tendsto_hi.sub hx.tendsto_lo

theorem Encloses.add (hx : Encloses J x) (hy : Encloses K y) :
    Encloses (fun n => (J n).add (K n)) (x + y) := by
  refine ⟨fun n => mem_add (hx.mem n) (hy.mem n), ?_, ?_⟩
  · simpa only [RatInterval.add, Rat.cast_add] using hx.tendsto_lo.add hy.tendsto_lo
  · simpa only [RatInterval.add, Rat.cast_add] using hx.tendsto_hi.add hy.tendsto_hi

theorem Encloses.sub (hx : Encloses J x) (hy : Encloses K y) :
    Encloses (fun n => (J n).sub (K n)) (x - y) := by
  refine ⟨fun n => mem_sub (hx.mem n) (hy.mem n), ?_, ?_⟩
  · simpa only [RatInterval.sub, Rat.cast_sub] using hx.tendsto_lo.sub hy.tendsto_hi
  · simpa only [RatInterval.sub, Rat.cast_sub] using hx.tendsto_hi.sub hy.tendsto_lo

theorem Encloses.mul (hx : Encloses J x) (hy : Encloses K y) :
    Encloses (fun n => (J n).mul (K n)) (x * y) := by
  have hll := hx.tendsto_lo.mul hy.tendsto_lo
  have hlh := hx.tendsto_lo.mul hy.tendsto_hi
  have hhl := hx.tendsto_hi.mul hy.tendsto_lo
  have hhh := hx.tendsto_hi.mul hy.tendsto_hi
  refine ⟨fun n => mem_mul (hx.mem n) (hy.mem n), ?_, ?_⟩
  · simpa only [RatInterval.mul, Rat.cast_min, Rat.cast_mul, min_self] using
      (hll.min hlh).min (hhl.min hhh)
  · simpa only [RatInterval.mul, Rat.cast_max, Rat.cast_mul, max_self] using
      (hll.max hlh).max (hhl.max hhh)

theorem Encloses.eventually_excludesZero (hx : Encloses J x) (hne : x ≠ 0) :
    ∀ᶠ n in atTop, (J n).ExcludesZero := by
  rcases hne.lt_or_gt with hn | hp
  · exact (hx.tendsto_hi.eventually_lt_const hn).mono fun _ h => .inl (Rat.cast_lt_zero.mp h)
  · exact (hx.tendsto_lo.eventually_const_lt hp).mono fun _ h => .inr (Rat.cast_pos.mp h)

theorem Encloses.exists_excludesZero_iff (hx : Encloses J x) :
    (∃ n, (J n).ExcludesZero) ↔ x ≠ 0 := by
  refine ⟨?_, fun hne => (hx.eventually_excludesZero hne).exists⟩
  rintro ⟨n, hn⟩ rfl
  exact excludesZero_iff.mp hn (hx.mem n)

theorem exists_excluding_offset (hJ : ∀ᶠ n in atTop, (J n).ExcludesZero) (n : ℕ) :
    ∃ k, (J (k + n)).ExcludesZero :=
  ((tendsto_add_atTop_nat n).eventually hJ).exists

def firstExcludingZero (J : ℕ → RatInterval) (hJ : ∀ᶠ n in atTop, (J n).ExcludesZero)
    (n : ℕ) : ℕ :=
  Nat.find (exists_excluding_offset hJ n) + n

section Search

variable (hJ : ∀ᶠ n in atTop, (J n).ExcludesZero)

theorem le_firstExcludingZero (n : ℕ) : n ≤ firstExcludingZero J hJ n :=
  Nat.le_add_left ..

theorem firstExcludingZero_spec (n : ℕ) : (J (firstExcludingZero J hJ n)).ExcludesZero :=
  Nat.find_spec (exists_excluding_offset hJ n)

theorem firstExcludingZero_le {n m : ℕ} (hnm : n ≤ m) (hm : (J m).ExcludesZero) :
    firstExcludingZero J hJ n ≤ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hnm
  exact Nat.add_le_add_right (Nat.find_min' (exists_excluding_offset hJ n) hm) n

theorem firstExcludingZero_eq_self_iff (n : ℕ) :
    firstExcludingZero J hJ n = n ↔ (J n).ExcludesZero := by
  refine ⟨fun he => ?_, fun hn =>
    le_antisymm (firstExcludingZero_le hJ le_rfl hn) (le_firstExcludingZero hJ n)⟩
  simpa only [he] using firstExcludingZero_spec hJ n

theorem firstExcludingZero_eq (n : ℕ) :
    firstExcludingZero J hJ n =
      if (J n).ExcludesZero then n else firstExcludingZero J hJ (n + 1) := by
  split
  · exact (firstExcludingZero_eq_self_iff hJ n).mpr (by assumption)
  · rename_i hn
    have hlt := lt_of_le_of_ne (le_firstExcludingZero hJ n)
      (Ne.symm (mt (firstExcludingZero_eq_self_iff hJ n).mp hn))
    exact le_antisymm
      (firstExcludingZero_le hJ ((Nat.le_succ n).trans (le_firstExcludingZero hJ _))
        (firstExcludingZero_spec hJ _))
      (firstExcludingZero_le hJ hlt (firstExcludingZero_spec hJ n))

theorem firstExcludingZero_eventually_eq : firstExcludingZero J hJ =ᶠ[atTop] id :=
  hJ.mono fun n hn => (firstExcludingZero_eq_self_iff hJ n).mpr hn

end Search

def reciprocal (J : ℕ → RatInterval) (hJ : ∀ᶠ n in atTop, (J n).ExcludesZero)
    (n : ℕ) : RatInterval :=
  (J (firstExcludingZero J hJ n)).inv (firstExcludingZero_spec hJ n)

theorem Encloses.reciprocal (hx : Encloses J x) (hne : x ≠ 0) :
    Encloses (reciprocal J (hx.eventually_excludesZero hne)) x⁻¹ := by
  have hJ := hx.eventually_excludesZero hne
  have ht : Tendsto (firstExcludingZero J hJ) atTop atTop :=
    tendsto_id.congr' (firstExcludingZero_eventually_eq hJ).symm
  refine ⟨fun n => mem_inv (hx.mem _) (firstExcludingZero_spec hJ n), ?_, ?_⟩
  · simpa only [RatInterval.reciprocal, inv, Rat.cast_inv, Function.comp_def] using
      (hx.tendsto_hi.comp ht).inv₀ hne
  · simpa only [RatInterval.reciprocal, inv, Rat.cast_inv, Function.comp_def] using
      (hx.tendsto_lo.comp ht).inv₀ hne

theorem Encloses.div (hx : Encloses J x) (hy : Encloses K y) (hne : y ≠ 0) :
    Encloses (fun n => (J n).mul (RatInterval.reciprocal K (hy.eventually_excludesZero hne) n))
      (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.reciprocal hne)

end RatInterval
end DelaunayDirect.DelaunayCompletion
