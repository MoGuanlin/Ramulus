import DelaunayChains.ODEModel
import DelaunayChains.LimitFigure.ScalarCalculus

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped Topology

noncomputable section

def k (x s C : ℝ) : ℝ :=
  (1 / ell s - 1) * (1 - C * sin (x + arcsin s))

def k_s (x s C : ℝ) : ℝ :=
  (s - A_coef C x) / ell s ^ 3 + A_coef C x - B_coef C x * (s / ell s)

def k_ss (x s C : ℝ) : ℝ := Q_poly C x s / ell s ^ 5

variable {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)

include hs

theorem ell_pos : 0 < ell s := sqrt_pos.2 (one_sub_sq_pos hs)

theorem ell_sq : ell s ^ 2 = 1 - s ^ 2 := sq_sqrt (one_sub_sq_pos hs).le

theorem hasDerivAt_ell : HasDerivAt ell (-s / ell s) s := by
  convert ((hasDerivAt_pow 2 s).const_sub 1).sqrt (one_sub_sq_pos hs).ne' using 1
  · rfl
  unfold ell
  norm_num
  ring

theorem k_expand (x C : ℝ) :
    k x s C = 1 / ell s - 1 - A_coef C x * (s / ell s - s) - B_coef C x +
      B_coef C x * ell s := by
  rw [k, sin_add, sin_arcsin (by linarith [hs.1]) hs.2.le, cos_arcsin]
  change (1 / ell s - 1) * (1 - C * (sin x * ell s + cos x * s)) = _
  unfold A_coef B_coef
  field_simp [(ell_pos hs).ne']
  ring

private theorem hasDerivAt_div_ell :
    HasDerivAt (fun u => u / ell u) (1 / ell s ^ 3) s := by
  convert (hasDerivAt_id' s).fun_div (hasDerivAt_ell hs) (ell_pos hs).ne' using 1
  field_simp [(ell_pos hs).ne']
  linarith [ell_sq hs]

theorem hasDerivAt_k (x C : ℝ) : HasDerivAt (fun u => k x u C) (k_s x s C) s := by
  have h := (hasDerivAt_const s (1 : ℝ)).fun_div (hasDerivAt_ell hs) (ell_pos hs).ne'
  have ha := ((hasDerivAt_div_ell hs).sub (hasDerivAt_id' s)).const_mul (A_coef C x)
  have hd := (((h.sub_const 1).sub ha).sub_const (B_coef C x)).add
    ((hasDerivAt_ell hs).const_mul (B_coef C x))
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun u =>
    1 / ell u - 1 - A_coef C x * (u / ell u - u) - B_coef C x + B_coef C x * ell u) ?_
  · convert hd using 1
    unfold k_s
    field_simp [(ell_pos hs).ne']
    ring
  · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu using k_expand hu x C

theorem hasDerivAt_k_s (x C : ℝ) : HasDerivAt (fun u => k_s x u C) (k_ss x s C) s := by
  have he := (ell_pos hs).ne'
  have hd := ((hasDerivAt_id' s).sub_const (A_coef C x)).fun_div
    ((hasDerivAt_ell hs).fun_pow 3) (pow_ne_zero 3 he)
  convert (hd.add_const (A_coef C x)).sub ((hasDerivAt_div_ell hs).const_mul (B_coef C x))
    using 1
  · rfl
  unfold k_ss Q_poly
  norm_num
  field_simp
  linear_combination (B_coef C x - 1) * ell_sq hs

theorem Z_eq_k_sub (x C : ℝ) :
    V0_fun C x s - 1 - B_coef C x = k x s C - s * k_s x s C := by
  rw [k_expand hs]
  unfold V0_fun k_s
  field_simp [(ell_pos hs).ne']
  linear_combination (A_coef C x * s - 1 - B_coef C x * ell s ^ 2) * ell_sq hs

theorem hasDerivAt_Z_control (x C : ℝ) :
    HasDerivAt (fun u => V0_fun C x u - 1 - B_coef C x) (-s * k_ss x s C) s := by
  have hd := (hasDerivAt_k hs x C).sub ((hasDerivAt_id' s).mul (hasDerivAt_k_s hs x C))
  rw [show -s * k_ss x s C = k_s x s C - (1 * k_s x s C + s * k_ss x s C) by ring]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu using Z_eq_k_sub hu x C

theorem hasDerivAt_W_control (x C : ℝ) :
    HasDerivAt (fun u => V0_fun C x u + 1 + B_coef C x) (-s * k_ss x s C) s := by
  apply ((hasDerivAt_Z_control hs x C).add_const (2 + 2 * B_coef C x)).congr_of_eventuallyEq
  filter_upwards with u
  ring

omit hs

theorem convexOn_Q {C : ℝ} (hC : C ∈ boxI) (x : ℝ) :
    ConvexOn ℝ (Ioo 0 1) (Q_poly C x) := by
  have hc : 0 < C ∧ C < 2 := by
    unfold boxI c0_center at hC
    constructor <;> linarith [hC.1, hC.2]
  have hb : 0 < 2 + B_coef C x := by
    unfold B_coef
    linarith [mul_le_mul_of_nonneg_left (neg_one_le_sin x) hc.1.le]
  refine ⟨convex_Ioo _ _, ?_⟩
  intro u _ v _ a b ha hb' hab
  have h := mul_nonneg (mul_nonneg (mul_nonneg hb.le ha) hb') (sq_nonneg (u - v))
  simp only [smul_eq_mul, Q_poly]
  rw [show a = 1 - b by linarith] at h ⊢
  linarith only [h]

theorem strictMonoOn_W_control {C : ℝ} (hC : C ∈ boxI) (x : ℝ) :
    StrictMonoOn (fun t => V0_fun C x t + 1 + B_coef C x)
      {t ∈ Ioo (0 : ℝ) 1 | Q_poly C x t < 0} := by
  refine strictMonoOn_of_deriv_pos ((convexOn_Q hC x).convex_lt 0)
    (fun t ht => (hasDerivAt_W_control ht.1 x C).continuousAt.continuousWithinAt) ?_
  intro t ht
  have h := interior_subset ht
  rw [(hasDerivAt_W_control h.1 x C).deriv, k_ss]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.1.1)
    (div_neg_of_neg_of_pos h.2 (pow_pos (ell_pos h.1) _))

end

end DelaunayChains.LimitFigure
