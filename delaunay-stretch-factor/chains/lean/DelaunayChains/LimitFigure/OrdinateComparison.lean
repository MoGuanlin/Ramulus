import DelaunayChains.LimitFigure.PeriodicOrdinate

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

def ordinateMajorant (y : ℝ) : ℝ :=
  4206 / 100000 - 3824 / 10000 * y + 204 / 1000 * y ^ 2 - 483 / 1000 * y ^ 3

namespace ordinateMajorant

def slope (y : ℝ) : ℝ := -(3824 / 10000) + 408 / 1000 * y - 1449 / 1000 * y ^ 2

theorem hasDerivAt_sub (j x : ℝ) :
    HasDerivAt (fun u => ordinateMajorant (u - j)) (slope (x - j)) x := by
  have hd := (hasDerivAt_id' x).sub_const j
  have hs := ((hd.const_mul (3824 / 10000)).const_sub (4206 / 100000)).add
    ((hd.pow 2).const_mul (204 / 1000))
  refine (hs.sub ((hd.pow 3).const_mul (483 / 1000))).congr_deriv ?_
  unfold slope
  ring

theorem nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1151 / 10000)) : 0 ≤ ordinateMajorant y := by
  unfold ordinateMajorant
  linarith only [hy.2, sq_nonneg (y - 1151 / 10000), pow_le_pow_left₀ hy.1 hy.2 3]

private def ceiling (y : ℝ) : ℝ := 638 / 1000 - 66 / 100 * y
private def lowerCos (s : ℝ) : ℝ :=
  8 / 10 - 75 / 100 * (s - 6 / 10) - 103 / 100 * (s - 6 / 10) ^ 2
private def upperX (z : ℝ) : ℝ := 1 - z ^ 2 / 2 + z ^ 4 / 24
private def upperY (z : ℝ) : ℝ := z - z ^ 3 / 6 + z ^ 5 / 120

private theorem lowerCos_bounds {s t : ℝ} (hs : s ∈ Icc (56 / 100 : ℝ) (64 / 100))
    (ht : 0 < t) (hst : t ≤ s) : 0 < lowerCos s ∧ lowerCos s ≤ ell t := by
  have hz : (s - 6 / 10) ^ 2 ≤ (4 / 100) ^ 2 :=
    sq_le_sq' (by linarith only [hs.1]) (by linarith only [hs.2])
  have hp : 0 ≤ 855 / 10000 - 1545 / 1000 * (s - 6 / 10) -
      10609 / 10000 * (s - 6 / 10) ^ 2 := by linarith only [hz, hs.2]
  unfold lowerCos
  refine ⟨by linarith only [hz, hs.2], le_sqrt_of_sq_le ?_⟩
  linarith only [mul_nonneg (sq_nonneg (s - 6 / 10)) hp, pow_le_pow_left₀ ht.le hst 2]

private theorem margin {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1151 / 10000)) :
    let s := ceiling y
    let c := lowerCos s
    s ^ 2 * (upperX (3989 / 10000 - y) * c + upperY (399 / 1000 - y) * s) ≤
      (ordinateMajorant y - s * slope y) * c * (1 + c) := by
  have h₄ : y ^ 4 ≤ y ^ 3 * (1151 / 10000) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hy.2 (pow_nonneg hy.1 3)
  have hl (n : ℕ) := pow_nonneg hy.1 n
  have hu (n : ℕ) := pow_le_pow_left₀ hy.1 hy.2 n
  dsimp only [ceiling, lowerCos, upperX, upperY, ordinateMajorant, slope]
  ring_nf
  linarith only [hy.1, hu 2, hl 3, h₄, hl 5, hl 6, hu 7, hl 8]

private theorem projection {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t / (ell t + ell t ^ 2) * cos (x + arcsin t) =
      t / (1 + ell t) * (cos (-x) + sin (-x) * (t / ell t)) := by
  rw [cos_add, cos_arcsin, sin_arcsin (neg_one_lt_zero.trans ht.1).le ht.2.le, cos_neg, sin_neg]
  have hc := ell_pos ht
  change t / (ell t + ell t ^ 2) * (cos x * ell t - sin x * t) = _
  field_simp
  ring

private theorem of_margin {s c a b B d : ℝ} (hs : 0 < s) (hc : 0 < c)
    (h : s ^ 2 * (a * c + b * s) ≤ (B - s * d) * c * (1 + c)) :
    s / (1 + c) * (a + b * (s / c)) ≤ B / s - d := by
  field_simp
  linarith only [h]

theorem velocity_le {x y t : ℝ} (hy : y ∈ Icc (0 : ℝ) (1151 / 10000))
    (hx : -x ∈ Icc (3989 / 10000 - y) (399 / 1000 - y))
    (ht : t ∈ Ioo (0 : ℝ) 1) (hu : t ≤ 638 / 1000 - 66 / 100 * y) :
    t / (ell t + ell t ^ 2) * cos (x + arcsin t) ≤ ordinateMajorant y / t - slope y := by
  have h₀ : 0 ≤ 3989 / 10000 - y := by linarith only [hy.2]
  have hπ : 399 / 1000 - y ≤ π / 2 := le_trans (by linarith only [hy.1]) one_le_pi_div_two
  have ha := h₀.trans hx.1
  have hb := hx.2.trans hπ
  have hc := (cos_le_cos_of_nonneg_of_le_pi h₀ (hb.trans (half_le_self pi_pos.le)) hx.1).trans
    (cos_le_one_sub_sq_div_two_add_pow_four _)
  have hs := (sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans ha) hπ hx.2).trans
    (sin_le_sub_cube_add_pow_five (ha.trans hx.2))
  have hcos := cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans ha, hb⟩
  have hsin := sin_nonneg_of_nonneg_of_le_pi ha (hb.trans (half_le_self pi_pos.le))
  let s := ceiling y
  let c := lowerCos s
  have ht' : t ≤ s := hu
  have hsp := ht.1.trans_le ht'
  have hsc : s ∈ Icc (56 / 100 : ℝ) (64 / 100) := by
    unfold s ceiling
    exact ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  obtain ⟨hcp, hct⟩ := lowerCos_bounds hsc ht.1 ht'
  rw [projection ht]
  calc
    _ ≤ s / (1 + c) * (upperX (3989 / 10000 - y) + upperY (399 / 1000 - y) * (s / c)) := by
      have hdiv := div_le_div₀ hsp.le ht' hcp hct
      have hp := (div_pos ht.1 (ell_pos ht)).le
      exact mul_le_mul (div_le_div₀ hsp.le ht' (add_pos one_pos hcp) (add_le_add_right hct _))
        (add_le_add hc (mul_le_mul hs hdiv hp (hsin.trans hs)))
        (add_nonneg hcos (mul_nonneg hsin hp)) (div_pos hsp (add_pos one_pos hcp)).le
    _ ≤ ordinateMajorant y / s - slope y := of_margin hsp hcp (margin hy)
    _ ≤ _ := sub_le_sub (div_le_div_of_nonneg_left (nonneg hy) ht.1 ht') le_rfl

end ordinateMajorant

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem AU_im_gain_le_of_velocity
    (hv : ∀ x ∈ Icc p.j p.g, p.U.v x / p.U.h x * cos (p.U.alpha x) ≤
      ordinateMajorant (x - p.j) / p.U.t x - ordinateMajorant.slope (x - p.j))
    {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    (p.AU x).im - p.Df.im ≤
      sin p.w * (4206 / 100000) - p.U.h x * ordinateMajorant (x - p.j) := by
  have hd (u) (hu : u ∈ Icc p.j p.g) :=
    ((p.isRun_U.height hu).mul (ordinateMajorant.hasDerivAt_sub p.j u).hasDerivWithinAt).neg
  have hle (u) (hu : u ∈ Icc p.j p.g) :
      p.U.v u * cos (p.U.alpha u) ≤ -(-p.U.radius u * ordinateMajorant (u - p.j) +
        p.U.h u * ordinateMajorant.slope (u - p.j)) := by
    have h := hv u hu
    rw [div_mul_eq_mul_div, div_le_iff₀ (p.isRun_U.positive u hu)] at h
    refine h.trans_eq ?_
    unfold PlanarRun.radius
    ring
  have h := increment_le_of_deriv_le (fun _ hu => p.AU_im_deriv hu) hd hle hx
  have hz : ordinateMajorant 0 = 4206 / 100000 := by norm_num [ordinateMajorant]
  simpa only [Pi.neg_apply, Pi.mul_apply, sub_self, hz, neg_sub_neg, p.U_initial.1,
    p.U_initial.2.1] using h

end RunTemplates

end

end DelaunayChains.LimitFigure
