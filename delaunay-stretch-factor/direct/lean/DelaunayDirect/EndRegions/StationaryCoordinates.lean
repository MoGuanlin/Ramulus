import DelaunayDirect.EndRegions.TrialAngle

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

def d₀ (s : ℝ) := j (-1) s
def returnWidth (s : ℝ) := s - d₀ s
def returnY (x s : ℝ) := π - x - returnWidth s
def p₀ (s : ℝ) := sin (d₀ s) / sin s

variable {s x : ℝ}

lemma d₀_eq (s : ℝ) : d₀ s = e (s - sin s) := by
  rw [d₀, j, neg_one_mul, sub_eq_add_neg]

lemma d₀_add_sin (s : ℝ) : d₀ s + sin (d₀ s) = s - sin s := by
  rw [d₀_eq, e_add_sin]

lemma d₀_zero : d₀ 0 = 0 := by simp [d₀_eq, e_zero]

lemma p₀_zero : p₀ 0 = 0 := by simp [p₀]

lemma d₀_bounds (hs : s ∈ Ioc 0 bCap) : 0 < d₀ s ∧ d₀ s < s :=
  ⟨(j_bounds (left_mem_Icc.mpr (by norm_num)) hs).1,
    (j_strictMono hs (by norm_num : (-1 : ℝ) < 1)).trans_eq (j_one s)⟩

lemma returnWidth_mem (hs : s ∈ Ioc 0 bCap) : returnWidth s ∈ Ioo 0 1 := by
  have h := d₀_bounds hs
  exact ⟨sub_pos.mpr h.2, (sub_lt_self s h.1).trans (hs.2.trans_lt (by unfold bCap; norm_num))⟩

lemma returnY_eq_r (x s : ℝ) : returnY x s = r (π - x) (-1) s := by
  rw [returnY, returnWidth, d₀, r]
  ring

lemma returnWidth_eq (x s : ℝ) : π - x - returnY x s = returnWidth s :=
  sub_sub_cancel _ _

lemma returnWidth_sin (s : ℝ) : returnWidth s = sin s + sin (d₀ s) := by
  unfold returnWidth
  linarith [d₀_add_sin s]

lemma returnY_eq (x s : ℝ) : returnY x s = π - (x + sin s) - sin (d₀ s) := by
  rw [returnY, returnWidth_sin]
  ring

lemma returnWidth_half_angle (s : ℝ) :
    returnWidth s = 2 * sin (d₀ s + returnWidth s / 2) * cos (returnWidth s / 2) := by
  calc
    _ = sin s + sin (d₀ s) := returnWidth_sin s
    _ = _ := by
      rw [sin_add_sin, returnWidth, show (s + d₀ s) / 2 = d₀ s + (s - d₀ s) / 2 by ring]

lemma return_angle_mem (hs : s ∈ Ioc 0 bCap) :
    d₀ s + returnWidth s / 2 ∈ Ioo 0 (π / 2) := by
  unfold returnWidth
  constructor <;> linarith [d₀_bounds hs, hs.2, bCap_lt_half_pi]

lemma return_cos_pos (hs : s ∈ Ioc 0 bCap) : 0 < cos (returnWidth s / 2) := by
  apply cos_pos_of_mem_Ioo
  constructor <;> linarith [(returnWidth_mem hs).1, (returnWidth_mem hs).2, pi_gt_three]

lemma return_arcsin_arg (hs : s ∈ Ioc 0 bCap) :
    returnWidth s / (2 * cos (returnWidth s / 2)) = sin (d₀ s + returnWidth s / 2) := by
  rw [div_eq_iff (mul_pos (by norm_num) (return_cos_pos hs)).ne']
  linarith [returnWidth_half_angle s]

lemma R_b_returnWidth (hs : s ∈ Ioc 0 bCap) : R_b (returnWidth s) = d₀ s := by
  have h := return_angle_mem hs
  rw [R_b, return_arcsin_arg hs, arcsin_sin ((neg_nonpos.mpr pi_div_two_pos.le).trans h.1.le)
    h.2.le, add_sub_cancel_right]

lemma T_b_returnWidth (hs : s ∈ Ioc 0 bCap) : T_b (returnWidth s) = s := by
  rw [T_b, R_b_returnWidth hs, returnWidth, sub_add_cancel]

lemma d_ratio_returnWidth (hs : s ∈ Ioc 0 bCap) : d_ratio (returnWidth s) = p₀ s := by
  rw [d_ratio, R_b_returnWidth hs, T_b_returnWidth hs, p₀]

def d₀' (s : ℝ) := (1 - cos s) / (1 + cos (d₀ s))

lemma d₀_hasDerivAt (hs : s ∈ Ioc 0 bCap) : HasDerivAt d₀ (d₀' s) s := by
  have hq := j_input_mem (left_mem_Icc.mpr (by norm_num)) hs
  have hd := (hasDerivAt_id' s).fun_add ((hasDerivAt_sin s).const_mul (-1))
  rw [neg_one_mul, ← sub_eq_add_neg] at hd
  rw [d₀', div_eq_inv_mul, ← one_div]
  exact (e_hasDerivAt hq).comp_of_eq s hd rfl

lemma d₀'_lt_one (hs : s ∈ Ioc 0 bCap) : d₀' s < 1 := by
  have h := d₀_bounds hs
  have hc := cos_pos_on_cap ⟨h.1.le, h.2.le.trans hs.2⟩
  exact (div_lt_one (by positivity : 0 < 1 + cos (d₀ s))).2
    (by linarith [cos_pos_on_cap (Ioc_subset_Icc_self hs)])

lemma returnY_hasDerivAt_s (x : ℝ) (hs : s ∈ Ioc 0 bCap) :
    HasDerivAt (returnY x) (d₀' s - 1) s := by
  rw [← neg_sub]
  exact ((hasDerivAt_id' s).fun_sub (d₀_hasDerivAt hs)).const_sub (π - x)

lemma returnY_deriv_neg (x : ℝ) (hs : s ∈ Ioc 0 bCap) : deriv (returnY x) s < 0 := by
  rw [(returnY_hasDerivAt_s x hs).deriv]
  exact sub_neg.mpr (d₀'_lt_one hs)

lemma returnY_hasDerivAt_x (x s : ℝ) : HasDerivAt (fun u => returnY u s) (-1) x :=
  ((hasDerivAt_id' x).const_sub π).sub_const (returnWidth s)

lemma p₀_hasDerivAt (hs : s ∈ Ioc 0 bCap) :
    HasDerivAt p₀ ((d₀' s * cos (d₀ s) - p₀ s * cos s) / sin s) s := by
  have h := (sin_pos_on_cap hs).ne'
  have hd := (d₀_hasDerivAt hs).sin.div (hasDerivAt_sin s) h
  convert hd using 1
  · rfl
  unfold p₀
  field_simp

def stripG (a c : ℝ) (U : ℝ → ℝ) (x : ℝ) :=
  if x < r0_of a then 0 else G_of c U x

def stripGap (a c : ℝ) (U : ℝ → ℝ) (x s : ℝ) :=
  stripG a c U x - 1 + c * cos x - p₀ s * stripG a c U (returnY x s)

lemma stripGap_eq_M_of {a c : ℝ} {U V : ℝ → ℝ}
    (hUV : EqOn U V (Icc (r0_of a) (135 / 100)))
    (hx : x ∈ Icc (r0_of a) (135 / 100)) (hs : s ∈ Ioc 0 bCap)
    (hy : returnY x s ∈ Icc (r0_of a) (135 / 100)) :
    stripGap a c U x s = M_of c V x (returnY x s) := by
  rw [stripGap, stripG, ite_eq_right hx.1.not_gt, stripG, ite_eq_right hy.1.not_gt,
    M_of, returnWidth_eq, d_ratio_returnWidth hs]
  simp only [G_of, hUV hx, hUV hy]
  ring

end DelaunayDirect.EndRegions
