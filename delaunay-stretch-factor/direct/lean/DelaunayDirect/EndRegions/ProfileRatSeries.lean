import DelaunayDirect.EndRegions.ProfileRatMesh

noncomputable section
namespace DelaunayDirect.EndRegions

open NonemptyInterval Set
open scoped Pointwise

namespace ProfileRatInterval

variable {X Y : ProfileRatInterval} {S T : Set ℝ}

lemma real_zero : (0 : ProfileRatInterval).real = 0 := by
  ext <;> simp [real]

def roundOut (bits : ℕ) (X : ProfileRatInterval) : ProfileRatInterval :=
  outward bits X.fst X.snd

lemma le_roundOut (bits : ℕ) (X : ProfileRatInterval) : X ≤ roundOut bits X :=
  outward_bounds bits X.fst X.snd

lemma quot_subset (hs : S ⊆ (X.real : Set ℝ)) (ht : T ⊆ (Y.real : Set ℝ))
    (hy : 0 < Y.fst) : S / T ⊆ ((mul X (recip Y)).real : Set ℝ) := by
  rw [real_mul, real_recip]
  exact ProfileInterval.quot_subset hs ht (Rat.cast_pos.mpr hy)

end ProfileRatInterval

abbrev ProfileRatSeries := ℕ → ProfileRatInterval

namespace ProfileRatSeries

open ProfileRatInterval

variable {a b q : ProfileRatSeries} {A B Q : ℕ → Set ℝ} {k m n : ℕ}

def Encloses (a : ProfileRatSeries) (A : ℕ → Set ℝ) (n : ℕ) : Prop :=
  ∀ i ≤ n, A i ⊆ ((a i).real : Set ℝ)

lemma Encloses.restrict (ha : Encloses a A n) (hk : k ≤ n) : Encloses a A k :=
  fun i hi => ha i (hi.trans hk)

lemma Encloses.widen (ha : Encloses a A n) (h : ∀ i ≤ n, a i ≤ b i) : Encloses b A n :=
  fun i hi => (ha i hi).trans (coe_subset_coe.mpr (real_mono (h i hi)))

lemma Encloses.roundOut (ha : Encloses a A n) (bits : ℕ) :
    Encloses (fun i => ProfileRatInterval.roundOut bits (a i)) A n :=
  ha.widen fun _ _ => le_roundOut _ _

def constant (x : ℚ) (k : ℕ) : ProfileRatInterval := if k = 0 then pure x else 0

lemma Encloses.constant (x : ℚ) (n : ℕ) :
    Encloses (ProfileRatSeries.constant x) (profileSeriesConst x) n := by
  intro i _
  rw [ProfileRatSeries.constant, profileSeriesConst]
  split
  · rw [real_pure, coe_pure]
  · rw [real_zero, coe_zero]
    exact Subset.rfl

def pad (a : ProfileRatSeries) (k i : ℕ) : ProfileRatInterval :=
  if i ≤ k then a i else 0

@[simp] lemma pad_zero (a : ProfileRatSeries) (k : ℕ) : pad a k 0 = a 0 := by
  simp [pad]

@[simp] lemma pad_succ (a : ProfileRatSeries) (k : ℕ) : pad a k (k + 1) = 0 := by
  simp [pad]

lemma Encloses.pad (ha : Encloses a A k) (n : ℕ) :
    Encloses (ProfileRatSeries.pad a k) (profileSeriesPrefix A k) n := by
  intro i _
  rw [ProfileRatSeries.pad, profileSeriesPrefix]
  split
  · exact ha i ‹i ≤ k›
  · rw [real_zero, coe_zero]
    exact Subset.rfl

lemma Encloses.add (ha : Encloses a A n) (hb : Encloses b B n) :
    Encloses (a + b) (A + B) n := by
  intro i hi
  rw [Pi.add_apply, Pi.add_apply, real_add]
  exact ProfileInterval.add_subset (ha i hi) (hb i hi)

lemma Encloses.sub (ha : Encloses a A n) (hb : Encloses b B n) :
    Encloses (a - b) (A - B) n := by
  intro i hi
  rw [Pi.sub_apply, Pi.sub_apply, real_sub]
  exact ProfileInterval.sub_subset (ha i hi) (hb i hi)

lemma Encloses.half (ha : Encloses a A n) :
    Encloses (fun i => ProfileRatInterval.half (a i)) (fun i => A i / {2}) n := by
  intro i hi
  rw [real_half]
  exact ProfileInterval.half_subset (ha i hi)

lemma Encloses.scale (ha : Encloses a A n) (c : ℚ) :
    Encloses (fun i => ProfileRatInterval.mul (pure c) (a i)) (fun i => {(c : ℝ)} * A i) n := by
  intro i hi
  rw [real_mul, real_pure]
  exact ProfileInterval.mul_subset (singleton_subset_iff.mpr (mem_pure_self _)) (ha i hi)

private def atIndex (b : ProfileRatSeries) : ℕ → ProfileRatInterval
  | 0 => b 0
  | i + 1 => b (i + 1)

@[simp] private lemma atIndex_eq (b : ProfileRatSeries) (i : ℕ) : atIndex b i = b i := by
  cases i <;> rfl

def convolution (a b : ProfileRatSeries) (k : ℕ) : ℕ → ProfileRatInterval
  | 0 => 0
  | m + 1 => convolution a b k m + ProfileRatInterval.mul (a m) (atIndex b (k - m))

theorem convolution_subset (ha : ∀ i < m, A i ⊆ ((a i).real : Set ℝ))
    (hb : Encloses b B k) :
    (∑ i ∈ Finset.range m, A i * B (k - i)) ⊆ ((convolution a b k m).real : Set ℝ) := by
  induction m with
  | zero => rw [Finset.sum_range_zero, convolution, real_zero, coe_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, convolution, atIndex_eq, real_add, real_mul]
    exact ProfileInterval.add_subset (ih fun i hi => ha i (Nat.lt_succ_of_lt hi))
      (ProfileInterval.mul_subset (ha m (Nat.lt_succ_self _)) (hb _ (Nat.sub_le k m)))

def mul (a b : ProfileRatSeries) (k : ℕ) : ProfileRatInterval :=
  convolution a b k (k + 1)

@[simp] lemma mul_zero (a b : ProfileRatSeries) :
    mul a b 0 = ProfileRatInterval.mul (a 0) (b 0) := by
  simp [mul, convolution]

theorem Encloses.mul (ha : Encloses a A n) (hb : Encloses b B n) :
    Encloses (ProfileRatSeries.mul a b) (profileSeriesMul A B) n := by
  intro k hk
  exact convolution_subset (fun i hi => ha i ((Nat.le_of_lt_succ hi).trans hk)) (hb.restrict hk)

def divStep (a b q : ProfileRatSeries) (k : ℕ) : ProfileRatInterval :=
  ProfileRatInterval.mul (a k - convolution q b k k) (recip (b 0))

@[simp] lemma divStep_zero (a b q : ProfileRatSeries) :
    divStep a b q 0 = ProfileRatInterval.mul (a 0) (recip (b 0)) := by
  simp [divStep, convolution]

theorem divStep_subset (ha : A k ⊆ ((a k).real : Set ℝ)) (hb : Encloses b B k)
    (h₀ : 0 < (b 0).fst) (hq : ∀ i < k, Q i ⊆ ((q i).real : Set ℝ)) :
    profileSeriesDivStep A B Q k ⊆ ((divStep a b q k).real : Set ℝ) := by
  refine quot_subset ?_ (hb 0 (Nat.zero_le _)) h₀
  rw [real_sub]
  exact ProfileInterval.sub_subset ha (convolution_subset hq hb)

theorem Encloses.div_of_steps (ha : Encloses a A n) (hb : Encloses b B n)
    (h₀ : 0 < (b 0).fst) (steps : ∀ k ≤ n, divStep a b q k ≤ q k) :
    Encloses q (profileSeriesDiv A B) n := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [profileSeriesDiv_eq]
    refine Subset.trans ?_ (coe_subset_coe.mpr (real_mono (steps k hk)))
    exact divStep_subset (ha k hk) (hb.restrict hk) h₀ fun i hi => ih i hi (hi.le.trans hk)

def divTable (bits : ℕ) (a b : ProfileRatSeries) : ℕ → ProfileRatSeries
  | 0 => 0
  | k + 1 =>
    let q := divTable bits a b k
    Function.update q k (roundOut bits (divStep a b q k))

def div (bits : ℕ) (a b : ProfileRatSeries) (k : ℕ) : ProfileRatInterval :=
  divTable bits a b (k + 1) k

lemma divTable_get (bits : ℕ) (a b : ProfileRatSeries) (hk : k < m) :
    divTable bits a b m k = div bits a b k := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ m ih =>
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | h
    · rfl
    · rw [divTable, Function.update_of_ne h.ne]
      exact ih h

lemma divStep_congr {q' : ProfileRatSeries} (a b : ProfileRatSeries)
    (h : ∀ i < k, q i = q' i) : divStep a b q k = divStep a b q' k := by
  have he (m : ℕ) (hm : m ≤ k) : convolution q b k m = convolution q' b k m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [convolution, convolution, ih (Nat.le_of_succ_le hm), h m hm]
  rw [divStep, divStep, he k le_rfl]

theorem div_eq (bits : ℕ) (a b : ProfileRatSeries) (k : ℕ) :
    div bits a b k = roundOut bits (divStep a b (div bits a b) k) := by
  unfold div
  rw [divTable, Function.update_self]
  exact congrArg (roundOut bits) (divStep_congr a b fun _ hi => divTable_get bits a b hi)

@[simp] lemma div_zero (bits : ℕ) (a b : ProfileRatSeries) :
    div bits a b 0 = roundOut bits (ProfileRatInterval.mul (a 0) (recip (b 0))) := by
  rw [div_eq, divStep_zero]

theorem Encloses.div (ha : Encloses a A n) (hb : Encloses b B n)
    (h₀ : 0 < (b 0).fst) (bits : ℕ) :
    Encloses (ProfileRatSeries.div bits a b) (profileSeriesDiv A B) n := by
  refine ha.div_of_steps hb h₀ fun k _ => ?_
  rw [div_eq bits a b k]
  exact le_roundOut _ _

end ProfileRatSeries
end DelaunayDirect.EndRegions
