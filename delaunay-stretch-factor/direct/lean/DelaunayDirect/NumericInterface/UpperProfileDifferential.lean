module

public import DelaunayDirect.NumericInterface.UpperProfilePolynomial
public import DelaunayDirect.NumericInterface.UpperTraceSupport
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set AffineMap

namespace ODERootData

variable (R : ODERootData) {a t : ℝ}

def profileY (t : ℝ) : ℝ := √(R.U_star ^ 2 - R.profilePolySlope t ^ 2)

def profileF (a t : ℝ) : ℝ :=
  cos a * R.profilePoly t + cos a * (cos a - t) * R.profilePolySlope t - 1 +
    sin a * (1 - cos a * t) * R.profileY t

def profileFT (a t : ℝ) : ℝ :=
  (cos a * (cos a - t) - sin a * (1 - cos a * t) * R.profilePolySlope t / R.profileY t) *
    R.profilePolySecond t - sin a * cos a * R.profileY t

def profileFA (a t : ℝ) : ℝ :=
  -sin a * R.profilePoly t - sin a * (2 * cos a - t) * R.profilePolySlope t +
    (cos a * (1 - cos a * t) + sin a ^ 2 * t) * R.profileY t

theorem profileY_radicand_pos (ht : t ∈ Icc 0 R.profileD) :
    0 < R.U_star ^ 2 - R.profilePolySlope t ^ 2 := by
  rw [sub_pos, sq_lt_sq, abs_of_pos R.price_pos]
  exact R.abs_profilePolySlope_lt_price ht

theorem hasDerivAt_profileY (ht : t ∈ Icc 0 R.profileD) :
    HasDerivAt R.profileY (-R.profilePolySlope t * R.profilePolySecond t / R.profileY t) t := by
  have h := ((R.hasDerivAt_profilePolySlope t).fun_pow 2).const_sub (R.U_star ^ 2)
  refine (h.sqrt (R.profileY_radicand_pos ht).ne').congr_deriv ?_
  simp only [profileY, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem hasDerivAt_profileF_path {A T : ℝ → ℝ} {u v r : ℝ}
    (ha : HasDerivAt A u r) (ht : HasDerivAt T v r) (h : T r ∈ Icc 0 R.profileD) :
    HasDerivAt (fun s => R.profileF (A s) (T s))
      (R.profileFA (A r) (T r) * u + R.profileFT (A r) (T r) * v) r := by
  have hq := (R.hasDerivAt_profilePoly (T r)).comp r ht
  have hp := (R.hasDerivAt_profilePolySlope (T r)).comp r ht
  have hy := (R.hasDerivAt_profileY h).comp r ht
  have hc := ha.cos
  have h₁ := (hc.fun_mul hq).fun_add ((hc.fun_mul (hc.fun_sub ht)).fun_mul hp)
  have h₂ := (ha.sin.fun_mul ((hc.fun_mul ht).const_sub 1)).fun_mul hy
  refine ((h₁.sub_const 1).fun_add h₂).congr_deriv ?_
  simp only [Function.comp_apply, profileFA, profileFT]
  ring

theorem hasDerivAt_profileF_t (a : ℝ) (ht : t ∈ Icc 0 R.profileD) :
    HasDerivAt (R.profileF a) (R.profileFT a t) t := by
  simpa using R.hasDerivAt_profileF_path (hasDerivAt_const t a) (hasDerivAt_id' t) ht

variable {t₀ r : ℝ}

theorem hasDerivAt_profileF_lineMap (a₀ a : ℝ) (h₀ : t₀ ∈ Icc 0 R.profileD)
    (ht : t ∈ Icc 0 R.profileD) (hr : r ∈ Icc 0 1) :
    HasDerivAt (fun s => R.profileF (lineMap a₀ a s) (lineMap t₀ t s))
      (R.profileFA (lineMap a₀ a r) (lineMap t₀ t r) * (a - a₀) +
        R.profileFT (lineMap a₀ a r) (lineMap t₀ t r) * (t - t₀)) r :=
  R.hasDerivAt_profileF_path hasDerivAt_lineMap hasDerivAt_lineMap
    ((convex_Icc _ _).lineMap_mem h₀ ht hr)

theorem exists_profileF_eq (a₀ a : ℝ) (h₀ : t₀ ∈ Icc 0 R.profileD)
    (ht : t ∈ Icc 0 R.profileD) :
    ∃ z ∈ openSegment ℝ (a₀, t₀) (a, t), R.profileF a t - R.profileF a₀ t₀ =
      R.profileFA z.1 z.2 * (a - a₀) + R.profileFT z.1 z.2 * (t - t₀) := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 1) := R.hasDerivAt_profileF_lineMap a₀ a h₀ ht hs
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope
    (fun u => R.profileF (lineMap a₀ a u) (lineMap t₀ t u)) _ zero_lt_one
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
  refine ⟨(lineMap a₀ a s, lineMap t₀ t s), lineMap_mem_openSegment ℝ (a₀, t₀) (a, t) hs, ?_⟩
  simpa only [lineMap_apply_zero, lineMap_apply_one, sub_zero, div_one] using he.symm

theorem profileY_d : R.profileY R.profileD = R.U_star * R.D := by
  rw [profileY, R.profilePolySlope_d, profileH, mul_pow, ← mul_one_sub, ← cos_sq',
    ← mul_pow, R.cos_D, Real.sqrt_sq (mul_pos R.price_pos R.D_mem.1).le]

theorem combinedRho_mul_price_cos {z : ℝ} (hz : z ∈ Icc (-R.D) R.D) :
    R.combinedRho z * (R.U_star * cos z) = R.combinedFSlope z :=
  div_mul_cancel₀ _ (zero_lt_one.trans (R.one_lt_price_cos_combined hz)).ne'

private theorem profileAngle_mem (ha : a ∈ Ico 0 (π / 2)) : a ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le ha.1, ha.2⟩

theorem cos_mul_combinedW {z : ℝ} (ha : a ∈ Ico 0 (π / 2)) (hz : z ∈ Icc (-R.D) R.D) :
    cos a * R.combinedW z (sin a) =
      cos a * R.combinedF z - cos a ^ 2 * R.U_star * sin z - 1 +
        sin a * (1 - cos a * R.combinedRho z) * (R.U_star * cos z) := by
  have hc := cos_pos_of_mem_Ioo (profileAngle_mem ha)
  have he : ODE.c (sin a) = cos a :=
    (cos_eq_sqrt_one_sub_sin_sq (profileAngle_mem ha).1.le ha.2.le).symm
  rw [combinedW, ODE.F, he, mul_sub, mul_add, mul_div_cancel₀ _ hc.ne',
    ← R.combinedRho_mul_price_cos hz]
  ring

theorem profileF_d_eq_support (ha : a ∈ Ico 0 (π / 2)) :
    R.profileF a R.profileD = cos a * R.combinedW (-R.D) (sin a) := by
  rw [R.cos_mul_combinedW ha (R.trace_subset_combined (left_mem_Icc.mpr R.p_mem.1)),
    profileF, R.profilePoly_d, R.profilePolySlope_d, R.profileY_d, R.profileLine_eq_initial,
    R.profileD_eq_combinedRho, profileH, sin_neg, cos_neg, R.cos_D]
  ring

theorem profileF_pi_div_two (t : ℝ) : R.profileF (π / 2) t = R.profileY t - 1 := by
  simp [profileF, sub_eq_add_neg, add_comm]

theorem profileF_pi_div_two_d : R.profileF (π / 2) R.profileD = R.U_star * R.D - 1 := by
  rw [R.profileF_pi_div_two, R.profileY_d]

theorem profileF_pi_div_two_d_pos : 0 < R.profileF (π / 2) R.profileD := by
  rw [R.profileF_pi_div_two_d, sub_pos, ← R.cos_D]
  exact R.one_lt_price_cos_D

end ODERootData

namespace UpperTraceCert

open ODERootData

variable {R : ODERootData} (T : UpperTraceCert R) {a : ℝ}

private theorem profileSin_mem (ha : a ∈ Ico 0 (π / 2)) : sin a ∈ Ico 0 1 :=
  ⟨sin_nonneg_of_nonneg_of_le_pi ha.1 (ha.2.le.trans (half_le_self pi_pos.le)),
    (sin_lt_sin_of_lt_of_le_pi_div_two (profileAngle_mem ha).1.le le_rfl ha.2).trans_eq
      sin_pi_div_two⟩

include T

theorem profileF_d_nonneg (ha : a ∈ Icc 0 (π / 2)) : 0 ≤ R.profileF a R.profileD := by
  rcases ha.2.eq_or_lt with rfl | h
  · exact R.profileF_pi_div_two_d_pos.le
  have ha' : a ∈ Ico 0 (π / 2) := ⟨ha.1, h⟩
  rw [R.profileF_d_eq_support ha']
  exact mul_nonneg (cos_pos_of_mem_Ioo (profileAngle_mem ha')).le
    (T.combinedW_nonneg_trace (left_mem_Icc.mpr R.p_mem.1) (profileSin_mem ha'))

end UpperTraceCert

end DelaunayDirect
