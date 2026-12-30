module

public import DelaunayDirect.DelaunayCompletion.IntervalArithmetic
public import DelaunayDirect.DelaunayCompletion.RootSeparation
public import Mathlib.Basic.Sign.Defs

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.AlgebraicSign

open Filter Polynomial RatInterval RootSeparation Set

variable {p : ℚ[X]} {x : ℝ} {B I : RatInterval} {J : ℕ → RatInterval}

def test (B I : RatInterval) : Option SignType :=
  if I.hi < 0 then some (-1)
  else if 0 < I.lo then some 1
  else if B.lo ≤ I.lo ∧ I.hi ≤ B.hi then some 0
  else none

theorem test_isSome_iff :
    (test B I).isSome ↔ I.ExcludesZero ∨ B.lo ≤ I.lo ∧ I.hi ≤ B.hi := by
  unfold test ExcludesZero
  split_ifs <;> simp_all

theorem test_isSome_iff_endpoints (hx : x ∈ I.carrier) :
    (test B I).isSome ↔ (0 : ℝ) ∉ I.carrier ∨
      (I.lo : ℝ) ∈ B.carrier ∧ (I.hi : ℝ) ∈ B.carrier := by
  rw [test_isSome_iff, excludesZero_iff]
  refine or_congr_right ⟨fun ⟨hl, hr⟩ => ?_, fun ⟨hl, hr⟩ =>
    ⟨Rat.cast_le.mp hl.1, Rat.cast_le.mp hr.2⟩⟩
  have hle := hx.1.trans hx.2
  exact ⟨⟨Rat.cast_le.mpr hl, hle.trans (Rat.cast_le.mpr hr)⟩,
    ⟨(Rat.cast_le.mpr hl).trans hle, Rat.cast_le.mpr hr⟩⟩

theorem test_eq_zero_iff :
    test B I = some 0 ↔ (0 : ℝ) ∈ I.carrier ∧ B.lo ≤ I.lo ∧ I.hi ≤ B.hi := by
  rw [show (0 : ℝ) ∈ I.carrier ↔ ¬I.ExcludesZero by rw [excludesZero_iff, not_not]]
  unfold test ExcludesZero
  split_ifs <;> simp_all

theorem test_singleton (hB : (0 : ℝ) ∈ B.carrier) (q : ℚ) :
    test B ⟨q, q⟩ = some (SignType.sign q) := by
  rcases lt_trichotomy q 0 with hn | rfl | hp
  · simp [test, hn]
  · rw [sign_zero, test_eq_zero_iff]
    simpa [carrier] using hB
  · simp [test, hp, hp.not_gt]

theorem test_eq_some_sign (hp : Annihilates p x) (hx : x ∈ I.carrier)
    (hs : (test (interval p hp.ne_zero) I).isSome) :
    test (interval p hp.ne_zero) I = some (SignType.sign x) := by
  rw [test_isSome_iff] at hs
  unfold test
  split
  · rename_i hn
    rw [sign_neg (hx.2.trans_lt (Rat.cast_lt_zero.mpr hn))]
  · rename_i hn
    split
    · rename_i hpos
      rw [sign_pos ((Rat.cast_pos.mpr hpos).trans_le hx.1)]
    · rename_i hpos
      have hb := hs.resolve_left (not_or.mpr ⟨hn, hpos⟩)
      have hz := hp.mem_interval_iff.mp
        (Icc_subset_Icc (Rat.cast_le.mpr hb.1) (Rat.cast_le.mpr hb.2) hx)
      rw [ite_eq_left hb, sign_eq_zero_iff.mpr hz]

theorem eventually_inside (hp : p ≠ 0) (hJ : Encloses J 0) :
    ∀ᶠ n in atTop, (interval p hp).lo ≤ (J n).lo ∧ (J n).hi ≤ (interval p hp).hi := by
  have hr : (0 : ℝ) < radius p hp := Rat.cast_pos.mpr (radius_pos hp)
  have hl : ((interval p hp).lo : ℝ) < 0 := Rat.cast_lt_zero.mpr (neg_neg_of_pos (radius_pos hp))
  filter_upwards [hJ.tendsto_lo.eventually_const_lt hl, hJ.tendsto_hi.eventually_lt_const hr]
    with n h₁ h₂
  exact ⟨Rat.cast_le.mp h₁.le, Rat.cast_le.mp h₂.le⟩

theorem eventually_isSome (hp : p ≠ 0) (hJ : Encloses J x) :
    ∀ᶠ n in atTop, (test (interval p hp) (J n)).isSome := by
  by_cases hz : x = 0
  · subst x
    exact (eventually_inside hp hJ).mono fun _ hn => test_isSome_iff.mpr (.inr hn)
  · exact (hJ.eventually_excludesZero hz).mono fun _ hn => test_isSome_iff.mpr (.inl hn)

theorem eventually_test (hp : Annihilates p x) (hJ : Encloses J x) :
    ∀ᶠ n in atTop, test (interval p hp.ne_zero) (J n) = some (SignType.sign x) :=
  (eventually_isSome hp.ne_zero hJ).mono fun n hn => test_eq_some_sign hp (hJ.mem n) hn

theorem terminates (hp : Annihilates p x) (hJ : Encloses J x) :
    ∃ n, (test (interval p hp.ne_zero) (J n)).isSome :=
  (eventually_isSome hp.ne_zero hJ).exists

section Search

variable (h : ∃ n, (test B (J n)).isSome)

def firstIndex (B : RatInterval) (J : ℕ → RatInterval)
    (h : ∃ n, (test B (J n)).isSome) : ℕ := Nat.find h

theorem firstIndex_spec : (test B (J (firstIndex B J h))).isSome :=
  Nat.find_spec h

theorem firstIndex_eq_iff (n : ℕ) :
    firstIndex B J h = n ↔ (test B (J n)).isSome ∧ ∀ m < n, test B (J m) = none := by
  simp only [firstIndex, Nat.find_eq_iff, Option.not_isSome_iff_eq_none]

theorem firstIndex_le {n : ℕ} (hn : (test B (J n)).isSome) : firstIndex B J h ≤ n :=
  Nat.find_min' h hn

theorem firstIndex_le_of_singleton (hB : (0 : ℝ) ∈ B.carrier) {n : ℕ}
    (hn : (J n).lo = (J n).hi) : firstIndex B J h ≤ n := by
  apply firstIndex_le
  have he : J n = ⟨(J n).hi, (J n).hi⟩ := congrArg (fun q => mk q (J n).hi) hn
  rw [he, test_singleton hB]
  rfl

end Search

theorem isLeast_firstIndex (hp : Annihilates p x) (hJ : Encloses J x) :
    let B := interval p hp.ne_zero
    IsLeast {n : ℕ | (J n).ExcludesZero ∨
      ((J n).lo : ℝ) ∈ B.carrier ∧ ((J n).hi : ℝ) ∈ B.carrier}
      (firstIndex B J (terminates hp hJ)) := by
  intro B
  have iff_test (n : ℕ) := test_isSome_iff_endpoints (B := B) (hJ.mem n)
  simp only [← excludesZero_iff] at iff_test
  exact ⟨(iff_test _).mp (firstIndex_spec _),
    fun n hn => firstIndex_le _ ((iff_test n).mpr hn)⟩

def compute (p : ℚ[X]) (J : ℕ → RatInterval) (hp : p ≠ 0)
    (h : ∃ n, (test (interval p hp) (J n)).isSome) : SignType :=
  let B := interval p hp
  (test B (J (firstIndex B J h))).get (firstIndex_spec h)

theorem compute_eq_sign (hp : Annihilates p x) (hJ : Encloses J x) :
    compute p J hp.ne_zero (terminates hp hJ) = SignType.sign x := by
  apply Option.some.inj
  rw [compute, Option.some_get]
  exact test_eq_some_sign hp (hJ.mem _) (firstIndex_spec (terminates hp hJ))

theorem compute_sub {q : ℚ[X]} {K : ℕ → RatInterval} {y : ℝ}
    (hp : Annihilates p x) (hJ : Encloses J x) (hq : Annihilates q y) (hK : Encloses K y) :
    let s := compute _ _ (hp.binary hq .sub).ne_zero (terminates (hp.binary hq .sub) (hJ.sub hK))
    (s = -1 ↔ x < y) ∧ (s = 0 ↔ x = y) ∧ (s = 1 ↔ y < x) := by
  dsimp only
  rw [compute_eq_sign (hp.binary hq .sub) (hJ.sub hK)]
  simp only [ReducedPowers.Op.apply, sign_eq_neg_one_iff, sign_eq_zero_iff, sign_eq_one_iff,
    sub_neg, sub_eq_zero, sub_pos, and_self]

end DelaunayDirect.DelaunayCompletion.AlgebraicSign
