import DelaunayDirect.SignChanges.Machin
import DelaunayDirect.SignChanges.SmallSC
import DelaunayDirect.NumericInterface

namespace DelaunayDirect.SignChanges

open DirectModel Real ExitInterval
open scoped Nat

noncomputable section

namespace CosineRoot

def lower : ℝ := 73908513321516064165531208767387340401341175890075 / 10 ^ 50
def upper : ℝ := lower + 1 / 10 ^ 50

private def polynomial (x : ℝ) :=
  ∑ m ∈ Finset.range 20, TrigPoint.SmallSC.term x 0 m

private def error (x : ℝ) := x ^ (2 * 20) / (2 * 20)!

private theorem estimate {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    polynomial x - error x ≤ cos x ∧ cos x ≤ polynomial x + error x := by
  have h := abs_cos_sub_sum_range_le ((abs_of_nonneg hx.1).le.trans hx.2) 20
  rw [abs_of_nonneg hx.1] at h
  change |cos x - polynomial x| ≤ error x at h
  rw [abs_le] at h
  constructor <;> linarith

theorem endpoint_signs : lower < cos lower ∧ cos upper < upper := by
  constructor
  · refine lt_of_lt_of_le ?_ (estimate (x := lower) (by norm_num [lower])).1
    norm_num [polynomial, TrigPoint.SmallSC.term, error, lower, Finset.sum_range_succ]
  · refine lt_of_le_of_lt (estimate (x := upper) (by norm_num [upper, lower])).2 ?_
    norm_num [polynomial, TrigPoint.SmallSC.term, error, upper, lower, Finset.sum_range_succ]

theorem bracket {a : ℝ} (ha : IsCosineRoot a) : lower < a ∧ a < upper := by
  obtain ⟨hl, hu, he⟩ := ha
  constructor
  · apply lt_of_not_ge
    intro h
    have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ a)
      ((show lower ≤ 2 by norm_num [lower]).trans two_le_pi) h
    exact endpoint_signs.1.not_ge (hc.trans (he.le.trans h))
  · apply lt_of_not_ge
    intro h
    have hc := cos_le_cos_of_nonneg_of_le_pi (by norm_num [upper, lower] : 0 ≤ upper)
      ((show a ≤ 2 by linarith).trans two_le_pi) h
    exact endpoint_signs.2.not_ge (h.trans (he.ge.trans hc))

def decimal : ℝ := 7390851332151606 / 10 ^ 16

theorem truncated {a : ℝ} (ha : IsCosineRoot a) :
    decimal < a ∧ a < decimal + 1 / 10 ^ 16 := by
  obtain ⟨hl, hu⟩ := bracket ha
  exact ⟨lt_trans (by norm_num [decimal, lower]) hl,
    hu.trans (by norm_num [decimal, upper, lower])⟩

end CosineRoot

def pBox := piBox.half
def aBox := (rat 7390851332151606 (10 ^ 16)).add (raw 0 1)
def tBox := pBox.sub aBox
def fBox := piBox.sub tBox
def cBox := (rat 1593498601845181 (10 ^ 15)).hull (rat 1593498601847181 (10 ^ 15))
def rBox := (rat 18740123 (10 ^ 7)).hull (rat 187401231 (10 ^ 8))

theorem mem_pBox : P_pi2 ∈ pBox.carrier := mem_half mem_piBox

open CosineRoot in
theorem mem_aBox {a : ℝ} (ha : IsCosineRoot a) : a ∈ aBox.carrier := by
  obtain ⟨hl, hu⟩ := truncated ha
  have hd : decimal ∈ (rat 7390851332151606 (10 ^ 16)).carrier := by
    have h := mem_rat 7390851332151606 (10 ^ 16)
    rw [Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have he : a - decimal ∈ (raw 0 1).carrier :=
    ⟨by simpa [raw, grid] using sub_nonneg.mpr hl.le,
      (sub_lt_iff_lt_add'.mpr hu).le.trans (by norm_num [raw, grid])⟩
  simpa only [aBox, add_sub_cancel] using mem_add hd he

theorem mem_tBox {a : ℝ} (ha : IsCosineRoot a) : r0_of a ∈ tBox.carrier :=
  mem_sub mem_pBox (mem_aBox ha)

theorem mem_fBox {a : ℝ} (ha : IsCosineRoot a) : π - r0_of a ∈ fBox.carrier :=
  mem_sub mem_piBox (mem_tBox ha)

theorem mem_cBox (M : MatchingRootBounds) : M.C_circ ∈ cBox.carrier := by
  apply hull_covers (mem_rat _ _) (mem_rat _ _)
  simpa only [C_lo15, C_hi15, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using
    Set.mem_uIcc_of_le M.hC_lo.le M.hC_hi.le

theorem mem_rBox {M : MatchingRootBounds} (P : ProfileBounds M) : P.R_zero ∈ rBox.carrier := by
  apply hull_covers (mem_rat _ _) (mem_rat _ _)
  simpa only [Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using
    Set.mem_uIcc_of_le P.hR_bounds.1.le P.hR_bounds.2.le

theorem ExitInterval.add_raw (l h a b : ℤ) :
    (raw l h).add (raw a b) = raw (l + a) (h + b) := by
  simp only [raw, add, grid_add]

theorem ExitInterval.sub_raw (l h a b : ℤ) :
    (raw l h).sub (raw a b) = raw (l - b) (h - a) := by
  simp only [raw, sub, grid_sub]

theorem pBox_raw : pBox = raw 27633741218861 27633741218862 := by
  rw [pBox, piBox_raw, half_raw]
  rfl

theorem aBox_raw : aBox = raw 13002123166183 13002123166185 := by
  rw [aBox, rat_raw _ (by decide), add_raw]
  rfl

theorem tBox_raw : tBox = raw 14631618052676 14631618052679 := by
  rw [tBox, pBox_raw, aBox_raw, sub_raw]
  rfl

theorem fBox_raw : fBox = raw 40635864385043 40635864385048 := by
  rw [fBox, piBox_raw, tBox_raw, sub_raw]
  rfl

theorem cBox_raw : cBox = raw 28033123865177 28033123865213 := by
  rw [cBox, rat_raw _ (by decide), rat_raw _ (by decide)]
  norm_num [hull, raw, grid]

theorem rBox_raw : rBox = raw 32967973031123 32967973207046 := by
  rw [rBox, rat_raw _ (by decide), rat_raw _ (by decide)]
  norm_num [hull, raw, grid]

end

end DelaunayDirect.SignChanges
