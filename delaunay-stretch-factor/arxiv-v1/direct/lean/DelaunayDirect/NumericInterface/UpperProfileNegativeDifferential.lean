module

public import DelaunayDirect.NumericInterface.UpperProfileDifferential
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set AffineMap

namespace ProfileNegative

def value (a t m : ℝ) : ℝ := -t - sin a ^ 5 * m

def angleSlope (a m : ℝ) : ℝ := -5 * sin a ^ 4 * cos a * m

def positionSlope (a p : ℝ) : ℝ := 1 + sin a ^ 5 * (p - 1)

theorem hasDerivAt_value_angle (a t m : ℝ) :
    HasDerivAt (fun b => value b t m) (angleSlope a m) a := by
  refine ((((hasDerivAt_sin a).fun_pow 5).mul_const m).const_sub (-t)).congr_deriv ?_
  norm_num [angleSlope]

theorem hasDerivWithinAt_value_position (a : ℝ) {Q : ℝ → ℝ} {t p : ℝ} {s : Set ℝ}
    (hp : HasDerivWithinAt Q p s t) :
    HasDerivWithinAt (fun r => value a (-r) (Q (-r) - (-r))) (positionSlope a p)
      ((fun r => -r) ⁻¹' s) (-t) := by
  have hi := (hasDerivAt_id' t).hasDerivWithinAt (s := s)
  have hv := hi.neg.fun_sub ((hp.fun_sub hi).const_mul (sin a ^ 5))
  refine (hv.comp_of_eq (-t) (hasDerivAt_id' (-t)).fun_neg.hasDerivWithinAt
    (fun _ h => h) (neg_neg t).symm).congr_deriv ?_
  unfold positionSlope
  ring

variable {a p : ℝ}

theorem sin_nonneg (ha : a ∈ Icc 0 (π / 2)) : 0 ≤ sin a :=
  sin_nonneg_of_nonneg_of_le_pi ha.1 (ha.2.trans (half_le_self pi_pos.le))

theorem cos_nonneg (ha : a ∈ Icc 0 (π / 2)) : 0 ≤ cos a :=
  cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans ha.1, ha.2⟩

theorem positionSlope_mem (ha : a ∈ Icc 0 (π / 2)) (hp : p ∈ Icc (-1.074) 1.238) :
    positionSlope a p ∈ Icc (-1.074) 1.238 := by
  rw [positionSlope, add_comm, ← lineMap_apply_ring']
  exact (convex_Icc _ _).lineMap_mem (by norm_num) hp
    ⟨pow_nonneg (sin_nonneg ha) _, pow_le_one₀ (sin_nonneg ha) (sin_le_one a)⟩

theorem positionSlope_affine (a p q : ℝ) {u v : ℝ} (h : u + v = 1) :
    positionSlope a (u * p + v * q) = u * positionSlope a p + v * positionSlope a q := by
  rw [eq_sub_of_add_eq h]
  unfold positionSlope
  ring

def knot : ℝ := 1 / 1.074

theorem knot_eq : 2.074 * (1 - knot) = 0.074 * (1 + knot) := by norm_num [knot]

theorem left_le_right_iff (t : ℝ) :
    0.074 * (1 + t) ≤ 2.074 * (1 - t) ↔ t ≤ knot := by
  unfold knot
  constructor <;> intro h <;> linarith

end ProfileNegative

open ProfileNegative

namespace ODERootData

variable (R : ODERootData) {a t p m : ℝ}

def profileDifferential (a r w wa wr : ℝ) : ℝ :=
  sin a * wa + cos a * w + cos a * (cos a - r) * wr - 1 +
    sin a * (1 - cos a * r) * √(R.U_star ^ 2 - wr ^ 2)

theorem profileDifferential_poly (a t : ℝ) :
    R.profileDifferential a t (R.profilePoly t) 0 (R.profilePolySlope t) = R.profileF a t := by
  simp [profileDifferential, profileF, profileY]

def profileNegD (a t p m : ℝ) : ℝ :=
  R.profileDifferential a (-t) (value a t m) (angleSlope a m) (positionSlope a p)

def profileNegY (a p : ℝ) : ℝ := √(R.U_star ^ 2 - positionSlope a p ^ 2)

def profileNegF (a t p m : ℝ) : ℝ :=
  -sin a + (1 + cos a * t) * R.profileNegY a p +
    cos a * sin a ^ 4 * ((cos a + t) * (p - 1) - 6 * m)

theorem profileNegD_eq (a t p m : ℝ) :
    R.profileNegD a t p m = sin a * R.profileNegF a t p m := by
  unfold profileNegD profileDifferential value angleSlope profileNegF profileNegY positionSlope
  linarith only [sin_sq_add_cos_sq a]

theorem abs_positionSlope_lt_price (ha : a ∈ Icc 0 (π / 2)) (hp : p ∈ Icc (-1.074) 1.238) :
    |positionSlope a p| < R.U_star := by
  obtain ⟨hl, hu⟩ := positionSlope_mem ha hp
  rw [abs_lt]
  constructor <;> linarith [R.price_bracket.1]

theorem profileNegY_radicand_pos (ha : a ∈ Icc 0 (π / 2)) (hp : p ∈ Icc (-1.074) 1.238) :
    0 < R.U_star ^ 2 - positionSlope a p ^ 2 := by
  rw [sub_pos, sq_lt_sq, abs_of_pos R.price_pos]
  exact R.abs_positionSlope_lt_price ha hp

theorem concaveOn_profileNegY (ha : a ∈ Icc 0 (π / 2)) :
    ConcaveOn ℝ (Icc (-1.074) 1.238) (R.profileNegY a) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro p hp q hq u v hu hv huv
  have hj := Real.strictConcaveOn_sqrt.concaveOn.2
    (mem_Ici.mpr (R.profileNegY_radicand_pos ha hp).le)
    (mem_Ici.mpr (R.profileNegY_radicand_pos ha hq).le) hu hv huv
  refine hj.trans (sqrt_le_sqrt ?_)
  have hs := even_two.convexOn_pow.2 (mem_univ (positionSlope a p))
    (mem_univ (positionSlope a q)) hu hv huv
  simp only [smul_eq_mul] at hs ⊢
  rw [positionSlope_affine a p q huv]
  linarith only [hs, congrArg (fun x => x * R.U_star ^ 2) huv]

theorem concaveOn_profileNegF (ha : a ∈ Icc 0 (π / 2)) (ht : 0 ≤ t) (m : ℝ) :
    ConcaveOn ℝ (Icc (-1.074) 1.238) (fun p => R.profileNegF a t p m) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro p hp q hq u v hu hv huv
  have hc := add_nonneg zero_le_one (mul_nonneg (cos_nonneg ha) ht)
  have h := mul_le_mul_of_nonneg_left ((R.concaveOn_profileNegY ha).2 hp hq hu hv huv) hc
  simp only [profileNegF, smul_eq_mul, eq_sub_of_add_eq huv] at h ⊢
  linarith only [h]

theorem antitone_profileNegF (ha : a ∈ Icc 0 (π / 2)) (t p : ℝ) :
    Antitone (R.profileNegF a t p) := by
  intro m n hm
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (cos_nonneg ha) (pow_nonneg (sin_nonneg ha) 4))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hm (by norm_num)) _

variable {B l h : ℝ}

theorem profileNegF_gt_of_slopes (ha : a ∈ Icc 0 (π / 2)) (ht : 0 ≤ t)
    (hl : l ∈ Icc (-1.074) 1.238) (hh : h ∈ Icc (-1.074) 1.238) (hp : p ∈ Icc l h)
    (he : ∀ s, s = l ∨ s = h → B < R.profileNegF a t s m) :
    B < R.profileNegF a t p m :=
  (lt_min (he l (.inl rfl)) (he h (.inr rfl))).trans_le
    ((R.concaveOn_profileNegF ha ht m).min_le_of_mem_Icc hl hh hp)

theorem profileNegF_lineMap (a p l h m₀ m₁ z : ℝ) :
    R.profileNegF a (lineMap l h z) p (lineMap m₀ m₁ z) =
      lineMap (R.profileNegF a l p m₀) (R.profileNegF a h p m₁) z := by
  simp only [profileNegF, lineMap_apply_ring]
  ring

theorem profileNegF_gt_of_affine (M : ℝ → ℝ) (ht : t ∈ Icc l h)
    (hM : ∀ z : ℝ, M (lineMap l h z) = lineMap (M l) (M h) z)
    (hl : B < R.profileNegF a l p (M l)) (hh : B < R.profileNegF a h p (M h)) :
    B < R.profileNegF a t p (M t) := by
  rw [← segment_eq_Icc (ht.1.trans ht.2), segment_eq_image_lineMap] at ht
  obtain ⟨z, hz, rfl⟩ := ht
  rw [hM, R.profileNegF_lineMap]
  exact (convex_Ioi B).lineMap_mem hl hh hz

theorem profileNegD_sign (ha : a ∈ Icc 0 (π / 2)) (hf : 0 < R.profileNegF a t p m) :
    0 ≤ R.profileNegD a t p m ∧ (R.profileNegD a t p m = 0 ↔ a = 0) := by
  rw [profileNegD_eq, mul_eq_zero, or_iff_left hf.ne']
  exact ⟨mul_nonneg (sin_nonneg ha) hf.le, sin_eq_zero_iff_of_lt_of_lt
    ((neg_lt_zero.mpr pi_pos).trans_le ha.1) (ha.2.trans_lt (half_lt_self pi_pos))⟩

end ODERootData

structure UpperProfileNegativeDifferentialCert (R : ODERootData) : Prop where
  low : ∀ a ∈ Icc 0 (π / 2), ∀ p : ℝ, p = 1.07 ∨ p = 1.238 →
    0.0009 < R.profileNegF a 0 p 0 ∧
    0.0009 < R.profileNegF a 0.637 p (0.238 * 0.637)
  high : ∀ a ∈ Icc 0 (π / 2), ∀ p : ℝ, p = -1.074 ∨ p = 1.074 →
    0.010 < R.profileNegF a 0.636 p (0.074 * 1.636) ∧
    0.010 < R.profileNegF a knot p (0.074 * (1 + knot)) ∧
    0.010 < R.profileNegF a 1 p 0

namespace UpperProfileNegativeDifferentialCert

variable {R : ODERootData} (C : UpperProfileNegativeDifferentialCert R) {a t p m q : ℝ}
include C

theorem profileNegF_low (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 0.637)
    (hp : p ∈ Icc 1.07 1.238) (hm : m ≤ 0.238 * t) :
    0.0009 < R.profileNegF a t p m := by
  refine lt_of_lt_of_le ?_ (R.antitone_profileNegF ha t p hm)
  refine R.profileNegF_gt_of_slopes ha ht.1 (by norm_num) (by norm_num) hp ?_
  intro s hs
  obtain ⟨hl, hh⟩ := C.low a ha s hs
  refine R.profileNegF_gt_of_affine (fun x => 0.238 * x) ht ?_ ?_ hh
  · intro z
    simp only [lineMap_apply_ring]
    ring
  · simpa only [mul_zero] using hl

theorem profileNegF_high (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0.636 1)
    (hp : p ∈ Icc (-1.074) 1.074)
    (hm : m ≤ min (0.074 * (1 + t)) (2.074 * (1 - t))) :
    0.010 < R.profileNegF a t p m := by
  refine lt_of_lt_of_le ?_ (R.antitone_profileNegF ha t p hm)
  have ht₀ : 0 ≤ t := le_trans (by norm_num) ht.1
  refine R.profileNegF_gt_of_slopes ha ht₀ (by norm_num) (by norm_num) hp ?_
  intro s hs
  obtain ⟨hl, hk, hh⟩ := C.high a ha s hs
  by_cases h : t ≤ knot
  · rw [min_eq_left ((left_le_right_iff t).mpr h)]
    refine R.profileNegF_gt_of_affine (fun x => 0.074 * (1 + x))
      (show t ∈ Icc 0.636 knot from ⟨ht.1, h⟩) ?_ ?_ hk
    · intro z
      simp only [lineMap_apply_ring]
      ring
    · norm_num at hl ⊢
      exact hl
  · rw [min_eq_right (le_of_not_ge (mt (left_le_right_iff t).mp h))]
    refine R.profileNegF_gt_of_affine (fun x => 2.074 * (1 - x))
      (show t ∈ Icc knot 1 from ⟨(lt_of_not_ge h).le, ht.2⟩) ?_ ?_ ?_
    · intro z
      simp only [lineMap_apply_ring]
      ring
    · rw [knot_eq]
      exact hk
    · simpa only [sub_self, mul_zero] using hh

theorem profileNegF_poly (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 R.profileD) :
    0.0009 < R.profileNegF a t (R.profilePolySlope t) (R.profilePoly t - t) := by
  refine C.profileNegF_low ha ⟨ht.1, ht.2.trans R.upperProfilePolynomialCert.d_bounds.2.le⟩
    (Ioo_subset_Icc_self (R.profilePolySlope_bounds ht)) ?_
  linarith only [(R.profilePoly_bounds ht).2.1]

theorem profileNegF_of_high_bounds (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc R.profileD 1)
    (hp : |p| ≤ R.profileH) (hl : q ≤ R.profileLine t) (he : q - 1 ≤ R.profileH * (1 - t)) :
    0.010 < R.profileNegF a t p (q - t) := by
  have hH := R.upperProfilePolynomialCert.H_bounds.2.le
  have ht₀ := R.profileD_pos.le.trans ht.1
  refine C.profileNegF_high ha ⟨R.upperProfilePolynomialCert.d_bounds.1.le.trans ht.1, ht.2⟩
    (abs_le.mp (hp.trans hH)) (le_min ?_ ?_)
  · rw [ODERootData.profileLine] at hl
    linarith only [hl, mul_le_mul_of_nonneg_right hH (add_nonneg zero_le_one ht₀)]
  · linarith only [he, mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr ht.2)]

theorem profileNegD_poly (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 R.profileD) :
    0 ≤ R.profileNegD a t (R.profilePolySlope t) (R.profilePoly t - t) ∧
    (R.profileNegD a t (R.profilePolySlope t) (R.profilePoly t - t) = 0 ↔ a = 0) :=
  R.profileNegD_sign ha (lt_trans (by norm_num) (C.profileNegF_poly ha ht))

end UpperProfileNegativeDifferentialCert

end DelaunayDirect
