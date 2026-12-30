import DelaunayDirect.EndRegions.ProfileRatSeries

noncomputable section
namespace DelaunayDirect.EndRegions

open NonemptyInterval Real Set
open scoped Pointwise

namespace ProfileRatInterval

variable {X Y : ProfileRatInterval} {S T : Set ℝ}

lemma neg_subset (hs : S ⊆ (X.real : Set ℝ)) : -S ⊆ ((-X).real : Set ℝ) := by
  rw [real_negate]
  intro x hx
  change x ∈ -X.real
  simpa only [neg_neg] using NonemptyInterval.neg_mem_neg X.real (-x) (hs (Set.mem_neg.mp hx))

lemma round_subset (hs : S ⊆ (X.real : Set ℝ)) (bits : ℕ) :
    S ⊆ ((roundOut bits X).real : Set ℝ) :=
  hs.trans (coe_subset_coe.mpr (real_mono (le_roundOut _ _)))

def roundedQuot (bits : ℕ) (X Y : ProfileRatInterval) :=
  roundOut bits (mul X (recip Y))

lemma roundedQuot_subset (hs : S ⊆ (X.real : Set ℝ)) (ht : T ⊆ (Y.real : Set ℝ))
    (hy : 0 < Y.fst) (bits : ℕ) : S / T ⊆ ((roundedQuot bits X Y).real : Set ℝ) :=
  round_subset (quot_subset hs ht hy) bits

def divOrder (bits : ℕ) (X : ProfileRatInterval) (k : ℕ) :=
  roundedQuot bits X (pure (k + 1 : ℚ))

lemma divOrder_subset (hs : S ⊆ (X.real : Set ℝ)) (bits k : ℕ) :
    S / {(k + 1 : ℝ)} ⊆ ((divOrder bits X k).real : Set ℝ) := by
  refine roundedQuot_subset hs ?_ ?_ bits
  · rw [real_pure, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, coe_pure]
  · rw [pure_fst]
    positivity

def refProduct (bits : ℕ) (X : ProfileRatInterval) :=
  roundOut bits (mul ProfileRoot.cs X)

lemma refProduct_subset (hs : S ⊆ (X.real : Set ℝ)) (bits : ℕ) :
    {profileRef} * S ⊆ ((refProduct bits X).real : Set ℝ) := by
  apply round_subset
  rw [real_mul]
  exact ProfileInterval.mul_subset (singleton_subset_iff.mpr ProfileRoot.ref_mem) hs

end ProfileRatInterval

namespace ProfileRatSeries

open ProfileRatInterval

variable {J W Q : Set ℝ} {co si v b p : ProfileRatInterval} {bits : ℕ}

def sinCos (bits : ℕ) (co si : ProfileRatInterval) : ℕ → ProfileRatInterval × ProfileRatInterval
  | 0 => (si, co)
  | k + 1 =>
    let z := sinCos bits co si k
    (divOrder bits z.2 k, divOrder bits (-z.1) k)

theorem sinCos_subset (hc : cos '' J ⊆ (co.real : Set ℝ)) (hs : sin '' J ⊆ (si.real : Set ℝ))
    (bits k : ℕ) :
    (profileSeriesSinCos J k).1 ⊆ ((sinCos bits co si k).1.real : Set ℝ) ∧
    (profileSeriesSinCos J k).2 ⊆ ((sinCos bits co si k).2.real : Set ℝ) := by
  induction k with
  | zero => exact ⟨hs, hc⟩
  | succ k ih =>
    exact ⟨divOrder_subset ih.2 bits k, divOrder_subset (neg_subset ih.1) bits k⟩

def trigA (bits : ℕ) (co si : ProfileRatInterval) (k : ℕ) :=
  refProduct bits (sinCos bits co si k).2

def trigB (bits : ℕ) (co si : ProfileRatInterval) (k : ℕ) :=
  refProduct bits (sinCos bits co si k).1

theorem trig (hc : cos '' J ⊆ (co.real : Set ℝ)) (hs : sin '' J ⊆ (si.real : Set ℝ))
    (bits n : ℕ) :
    Encloses (trigA bits co si) (profileSeriesA profileRef J) n ∧
    Encloses (trigB bits co si) (profileSeriesB profileRef J) n :=
  ⟨fun i _ => refProduct_subset (sinCos_subset hc hs bits i).2 bits,
    fun i _ => refProduct_subset (sinCos_subset hc hs bits i).1 bits⟩

def divisor (bits : ℕ) (v b p : ProfileRatInterval) :=
  roundOut bits (hpp v b p)

abbrev Guard (bits : ℕ) (v b p : ProfileRatInterval) : Prop :=
  0 < p.fst ∧ p.snd < 1 ∧ 0 < (divisor bits v b p).fst

theorem Guard.test (h : Guard bits v b p) (hv : W ⊆ (v.real : Set ℝ))
    (hb : profileSeriesB profileRef J 0 ⊆ (b.real : Set ℝ)) (hp : Q ⊆ (p.real : Set ℝ)) :
    IsProfileTaylorTest profileRef J W Q (divisor bits v b p).real := by
  have hl : 0 < p.real.fst := Rat.cast_pos.mpr h.1
  have hu : p.real.snd < 1 := by
    change (p.snd : ℝ) < 1
    exact_mod_cast h.2.1
  refine ⟨hp.trans (Icc_subset_Ioo hl hu), ?_, fun _ hx => (Rat.cast_pos.mpr h.2.2).trans_le hx.1⟩
  apply round_subset
  rw [real_hpp]
  refine Subset.trans ?_ (ProfileInterval.hpp_subset hl hu)
  have hq := Set.mul_subset_mul hp hp
  have hd := Set.sub_subset_sub_left (s := {(1 : ℝ)}) hq
  refine Set.add_subset_add (Set.div_subset_div hv (Set.mul_subset_mul hq hp))
    (Set.div_subset_div (Set.mul_subset_mul_left ?_)
      (Set.mul_subset_mul (Set.mul_subset_mul hd hd) hd))
  exact Set.sub_subset_sub (Set.mul_subset_mul hb
    (Set.add_subset_add_left (Set.mul_subset_mul_left hq)))
    (Set.mul_subset_mul hp (Set.add_subset_add_left hq))

end ProfileRatSeries
end DelaunayDirect.EndRegions
