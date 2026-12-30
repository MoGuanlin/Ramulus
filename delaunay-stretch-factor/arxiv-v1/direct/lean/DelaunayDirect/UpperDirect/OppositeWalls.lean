module

public import DelaunayDirect.UpperDirect.OrderedComparisons
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace DelaunayDirect

open Real Set

namespace ProfileMatch

open scoped ComplexConjugate

private theorem projection_le_norm (t : ℝ) (Z : ℂ) :
    sin t * Z.re - cos t * Z.im ≤ ‖Z‖ := by
  have h := Complex.im_le_norm (Complex.exp (t * Complex.I) * conj Z)
  rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj,
    Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.conj_im, Complex.conj_re, mul_neg, neg_add_eq_sub] at h

theorem cornerDistance_projection (a b u v t : ℝ) :
    sin b * (1 - v) * sin t - sin a * (1 + u) * sin (t - (b - a)) ≤
      cornerDistance a b u v := by
  unfold cornerDistance
  refine le_trans (le_of_eq ?_) (projection_le_norm t _)
  rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, sin_sub]
  ring

theorem cornerDistance_phase (b u v z : ℝ) :
    sin b * (1 - v) * sin (L b + z) - sin (e b) * (1 + u) * sin z ≤
      cornerDistance (e b) b u v := by
  simpa only [L, add_sub_cancel_left] using cornerDistance_projection (e b) b u v (L b + z)

theorem cornerDistance_wall (a b u v θ : ℝ) :
    sin a * (1 + u) * sin (θ + (b - a)) - sin b * (1 - v) * sin θ ≤
      cornerDistance a b u v := by
  have h := cornerDistance_projection a b u v (-θ)
  rwa [← neg_add' θ (b - a), sin_neg, sin_neg, mul_neg, mul_neg, neg_sub_neg] at h

end ProfileMatch

namespace ODERootData

theorem sin_D_le_of_mem (R : ODERootData) {x : ℝ} (hx : x ∈ Icc R.D (π - R.D)) :
    sin R.D ≤ sin x := by
  have hl := (neg_nonpos.mpr pi_div_two_pos.le).trans R.D_mem.1.le
  rcases le_total x (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two hl h hx.1
  rw [← sin_pi_sub x]
  exact sin_le_sin_of_le_of_le_pi_div_two hl (by linarith only [h]) (le_sub_comm.mp hx.2)

end ODERootData

namespace DirectUpperNumericCert

open ODERootData ProfileMatch

variable {R : ODERootData} (C : DirectUpperNumericCert R) {a b u v z θ : ℝ}
  {W : ℝ → ℝ → ℝ}
include C

theorem one_add_h_le (hu : u ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-R.D) R.D) :
    1 + R.h u ≤ R.combinedG z - (1 + u) * R.U_star * sin z :=
  (add_le_add_right (C.h_le_phaseCost hu hz) 1).trans_eq (R.one_add_phaseCost_eq_g u z)

theorem profileCorner_gap (hb : b ∈ Ioo 0 π) (hu : u ∈ Icc (-1 : ℝ) 1)
    (hw : W (e b) u ≤ R.h u) (hz : z ∈ Icc (-R.D) R.D) :
    sin b * (R.profileCornerLHS b v z - (1 - W b v)) ≤
      R.U_star * cornerDistance (e b) b u v - cornerValue W (e b) b u v := by
  have h₁ := mul_le_mul_of_nonneg_left
    ((add_le_add_right hw 1).trans (C.one_add_h_le hu hz)) (sin_b_pos (e_mem_Ioo hb)).le
  have h₂ := mul_le_mul_of_nonneg_left (cornerDistance_phase b u v z) R.price_pos.le
  rw [profileCornerLHS, cornerValue, mul_sub, mul_sub, ← mul_assoc (sin b) (k b),
    mul_comm (sin b) (k b), k_mul_sin hb]
  linarith only [h₁, h₂]

theorem profileCorner_of_phase (hb : b ∈ Ioo 0 π) (hu : u ∈ Icc (-1 : ℝ) 1)
    (hw : W (e b) u ≤ R.h u) (hz : z ∈ Icc (-R.D) R.D)
    (h : 1 - W b v ≤ R.profileCornerLHS b v z) :
    cornerValue W (e b) b u v ≤ R.U_star * cornerDistance (e b) b u v :=
  sub_nonneg.mp ((mul_nonneg (sin_b_pos hb).le (sub_nonneg.mpr h)).trans
    (C.profileCorner_gap hb hu hw hz))

theorem one_add_h_le_sin (hu : u ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc R.D (π - R.D)) :
    1 + R.h u ≤ (1 + u) * R.U_star * sin z := by
  have h := C.one_add_h_le hu (left_mem_Icc.mpr (neg_le_self R.D_mem.1.le))
  rw [R.combinedG_initial, sin_neg, mul_neg, sub_neg_eq_add, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (R.sin_D_le_of_mem hz)
    (mul_nonneg (neg_le_iff_add_nonneg'.mp hu.1) R.price_pos.le))

theorem oppositeWall_bracket (ha : 0 < a) (hab : a < b) (hb : b ≤ 1.1)
    (hm : a + sin a = b - sin b) (hu : u ∈ Icc (-1 : ℝ) 1) (hθ : θ ∈ Icc (-R.D) R.D) :
    sin a * (1 + R.h u - (1 + u) * R.U_star * sin (θ + (b - a))) ≤
      sin b * R.combinedJ θ := by
  have hbπ : b < π := by linarith only [hb, pi_gt_three]
  have hs := sin_b_pos ⟨ha, hab.trans hbπ⟩
  have ht := sin_b_pos ⟨ha.trans hab, hbπ⟩
  rcases le_total (θ + (b - a)) R.D with h | h
  · have hw : θ ∈ Icc (-R.D) (R.D - (b - a)) := ⟨hθ.1, le_sub_iff_add_le.mpr h⟩
    have hz : -θ - (b - a) ∈ Icc (-R.D) R.D :=
      R.span_subset_combined (sub_pos.mpr hab) (R.mapsTo_neg_sub_span _ hw)
    have hg := C.one_add_h_le hu hz
    rw [← neg_add' θ (b - a), sin_neg, mul_neg, sub_neg_eq_add] at hg
    refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hg) hs.le).trans ?_
    rw [neg_add', ← div_le_iff₀' ht, mul_div_right_comm]
    exact C.wall_comparison ha hab hb hm.symm hw
  · have hz : θ + (b - a) ∈ Icc R.D (π - R.D) :=
      ⟨h, by linarith only [hθ.2, hb, ha, R.D_bracket.2, pi_gt_three]⟩
    exact (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr (C.one_add_h_le_sin hu hz))).trans
      (mul_nonneg ht.le (C.combinedJ_nonneg hθ))

theorem oppositeWalls (ha : 0 < a) (hab : a < b) (hb : b ≤ 1.1)
    (hm : a + sin a = b - sin b) (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    sin a * (1 + R.h u) + sin b * (1 - R.h v) ≤
      R.U_star * cornerDistance a b u v := by
  have h₁ := C.oppositeWall_bracket ha hab hb hm hu (C.hPhase_mem hv)
  have h₂ := mul_le_mul_of_nonneg_left (cornerDistance_wall a b u v (R.hPhase v)) R.price_pos.le
  rw [show R.h v = R.phaseCost v (R.hPhase v) from rfl, R.phaseCost_eq_j]
  linarith only [h₁, h₂]

theorem profileCorner_of_oppositeWalls (ha : 0 < a) (hab : a < b) (hb : b ≤ 1.1)
    (hm : a + sin a = b - sin b) (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1)
    (hw : W a u ≤ R.h u) (he : W b v = R.h v) :
    cornerValue W a b u v ≤ R.U_star * cornerDistance a b u v := by
  have hs := sin_b_pos ⟨ha, hab.trans (show b < π by linarith only [hb, pi_gt_three])⟩
  rw [cornerValue, he]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right hw 1) hs.le) _).trans
    (C.oppositeWalls ha hab hb hm hu hv)

theorem profileCorner_high_left (hb : b ∈ Ioc 0 1.1)
    (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc R.profileD 1)
    (hw : W (e b) u ≤ R.h u) (he : W b v = R.h v) :
    cornerValue W (e b) b u v ≤ R.U_star * cornerDistance (e b) b u v := by
  have hbπ : b ∈ Ioo 0 π := ⟨hb.1, by linarith only [hb.2, pi_gt_three]⟩
  exact C.profileCorner_of_oppositeWalls (e_mem_Ioo hbπ).1 (e_lt hbπ) hb.2
    (match_eq (Ioo_subset_Icc_self hbπ)) hu (R.profileD_subset_positions hv) hw he

end DirectUpperNumericCert

end DelaunayDirect
