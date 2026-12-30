import DelaunayChains.IntegerCoordinates.CopyLabels

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Filter Topology

def residueRound (P a : ℕ) (z : ℝ) : ℤ :=
  a + (P : ℤ) * ⌈(z - a) / P - 1 / 2⌉

theorem residueRound_mod (P a : ℕ) (z : ℝ) :
    (residueRound P a z : ZMod P) = a := by
  simp [residueRound]

theorem residueRound_bounds {P : ℕ} (hP : 0 < P) (a : ℕ) (z : ℝ) :
    -(P : ℝ) / 2 ≤ (residueRound P a z : ℝ) - z ∧
      (residueRound P a z : ℝ) - z < P / 2 := by
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  let s := (z - a) / P - 1 / 2
  have hs : (P : ℝ) * s = z - a - P / 2 := by
    unfold s
    rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one_div]
  have lo := mul_le_mul_of_nonneg_left (Int.le_ceil s) hp.le
  have hi := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one s) hp
  rw [hs] at lo
  rw [mul_add, hs, mul_one] at hi
  simp only [residueRound, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  constructor <;> linarith only [lo, hi]

theorem residueRound_nearest {P : ℕ} (hP : 0 < P) (a : ℕ) (z : ℝ) {u : ℤ}
    (hu : (u : ZMod P) = a) :
    |(residueRound P a z : ℝ) - z| ≤ |(u : ℝ) - z| ∧
      (|(residueRound P a z : ℝ) - z| = |(u : ℝ) - z| → residueRound P a z ≤ u) := by
  have gap {i j : ℤ} (h : i < j) (he : (i : ZMod P) = j) : (P : ℝ) ≤ (j : ℝ) - i := by
    exact_mod_cast Int.le_of_dvd (sub_pos.mpr h)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub i j P).mp he)
  obtain ⟨lo, hi⟩ := residueRound_bounds hP a z
  have hr := (residueRound_mod P a z).trans hu.symm
  set r := residueRound P a z
  have hb : |(r : ℝ) - z| ≤ P / 2 := abs_le.mpr ⟨by rwa [← neg_div], hi.le⟩
  rcases lt_trichotomy r u with h | h | h
  · have hu' : (P : ℝ) / 2 ≤ u - z := by linarith only [lo, gap h hr]
    exact ⟨hb.trans (hu'.trans (le_abs_self _)), fun _ => h.le⟩
  · simp [h]
  have hu' : (P : ℝ) / 2 < -(u - z) := by linarith only [hi, gap h hr.symm]
  have hlt := hb.trans_lt (hu'.trans_le (neg_le_abs _))
  exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩

theorem residueRound_tie {P : ℕ} (hP : 0 < P) (a : ℕ) (n : ℤ) :
    residueRound P a (a + (P : ℝ) * (n + 1 / 2)) = a + (P : ℤ) * n := by
  rw [residueRound, add_sub_cancel_left, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hP).ne',
    add_sub_cancel_right, Int.ceil_intCast]

theorem residueRound_div_bound {P M : ℕ} (hP : 0 < P) (hM : 0 < M) (a : ℕ) (z : ℝ) :
    |(residueRound P a (M * z) : ℝ) / M - z| ≤ (P : ℝ) / (2 * M) := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  obtain ⟨lo, hi⟩ := residueRound_bounds hP a (M * z)
  rw [div_sub' hm.ne', abs_div, abs_of_pos hm, ← div_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by rwa [← neg_div], hi.le⟩) hm.le

variable {S : Finset Pt} (D : DelaunayTriangulation S)

def copyIndex (l : copyLabels D) : ℕ := ((copyLabels D).equivFin l).val + 1

theorem copyIndex_pos (l : copyLabels D) : 0 < copyIndex D l := Nat.succ_pos _

theorem copyIndex_le (l : copyLabels D) : copyIndex D l ≤ (copyLabels D).card :=
  ((copyLabels D).equivFin l).isLt

theorem copyIndex_injective : Function.Injective (copyIndex D) := by
  intro l r h
  exact (copyLabels D).equivFin.injective (Fin.ext (Nat.succ.inj h))

theorem range_copyIndex : Set.range (copyIndex D) = Set.Icc 1 (copyLabels D).card := by
  ext i
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨copyIndex_pos D l, copyIndex_le D l⟩
  rintro ⟨hi, hm⟩
  let j : Fin (copyLabels D).card := ⟨i - 1, by omega⟩
  refine ⟨(copyLabels D).equivFin.symm j, ?_⟩
  rw [copyIndex, Equiv.apply_symm_apply]
  exact Nat.sub_add_cancel hi

def copyPrime : ℕ := Nat.minFac ((4 * (copyLabels D).card).factorial + 1)

theorem copyPrime_prime : (copyPrime D).Prime :=
  Nat.minFac_prime (ne_of_gt (Nat.succ_lt_succ (Nat.factorial_pos _)))

theorem lt_copyPrime : 4 * (copyLabels D).card < copyPrime D := by
  by_contra! h
  have hd := Nat.dvd_factorial (copyPrime_prime D).pos h
  exact (copyPrime_prime D).not_dvd_one ((Nat.dvd_add_iff_right hd).mpr (Nat.minFac_dvd _))

theorem copyIndex_lt_copyPrime (l : copyLabels D) : copyIndex D l < copyPrime D :=
  (copyIndex_le D l).trans_lt (lt_of_le_of_lt (by omega) (lt_copyPrime D))

theorem copyIndex_mod_injective :
    Function.Injective (fun l : copyLabels D => (copyIndex D l : ZMod (copyPrime D))) := by
  intro l r h
  apply copyIndex_injective D
  simpa only [ZMod.val_natCast_of_lt (copyIndex_lt_copyPrime D _)] using congrArg ZMod.val h

def copyTime (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

theorem copyTime_pos (k : ℕ) : 0 < copyTime k := pow_pos one_half_pos _

theorem tendsto_copyTime : Tendsto copyTime atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one

def copyDenom (k : ℕ) : ℕ := copyPrime D * 2 ^ (2 * k)

theorem copyDenom_pos (k : ℕ) : 0 < copyDenom D k :=
  Nat.mul_pos (copyPrime_prime D).pos (pow_pos (by decide) _)

theorem copyPrime_div_copyDenom (k : ℕ) :
    (copyPrime D : ℝ) / copyDenom D k = copyTime k ^ 2 := by
  have hp : (0 : ℝ) < copyPrime D := Nat.cast_pos.mpr (copyPrime_prime D).pos
  rw [copyDenom, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel_left₀ hp.ne',
    copyTime, ← pow_mul, mul_comm 2 k, one_div, inv_pow]

end DelaunayChains.IntegerCoordinates
