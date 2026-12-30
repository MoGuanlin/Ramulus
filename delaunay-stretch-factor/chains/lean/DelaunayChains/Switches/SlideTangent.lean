import DelaunayChains.Switches.SwitchProfile

namespace DelaunayChains.Switches

open ODEModel Real Set

noncomputable section

variable {x y : ℝ}

theorem ell_sq (hx : x ∈ Icc (0 : ℝ) 1) : ell x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff₀ hx.1).mpr hx.2))

theorem ell_pos (hy : y ∈ Ico (0 : ℝ) 1) : 0 < ell y :=
  Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff₀ hy.1).mpr hy.2))

theorem ell_deriv (hy : y ∈ Ico (0 : ℝ) 1) : HasDerivAt ell (-y / ell y) y := by
  have hsq := sub_pos.mpr ((sq_lt_one_iff₀ hy.1).mpr hy.2)
  refine ((((hasDerivAt_id' y).fun_pow 2).const_sub 1).sqrt hsq.ne').congr_deriv ?_
  simp only [ell, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

def slideF (c g y : ℝ) : ℝ := (1 - A_coef c g * y) / ell y + B_coef c g * ell y

def slideFy (c g y : ℝ) : ℝ :=
  (y - A_coef c g) / ell y ^ 3 - B_coef c g * y / ell y

variable (c g : ℝ)

theorem slideF_deriv (hy : y ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (slideF c g) (slideFy c g y) y := by
  have hl := ell_pos hy
  have he := ell_deriv hy
  have hn := ((hasDerivAt_id' y).const_mul (A_coef c g)).const_sub 1
  refine ((hn.fun_div he hl.ne').fun_add (he.const_mul (B_coef c g))).congr_deriv ?_
  unfold slideFy
  field_simp
  rw [ell_sq (Ico_subset_Icc_self hy)]
  ring

theorem slideFy_deriv (hy : y ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (slideFy c g) (Q_poly c g y / ell y ^ 5) y := by
  have hl := ell_pos hy
  have he := ell_deriv hy
  have hi := hasDerivAt_id' y
  refine (((hi.sub_const (A_coef c g)).fun_div (he.fun_pow 3) (pow_ne_zero 3 hl.ne')).fun_sub
    ((hi.const_mul (B_coef c g)).fun_div he hl.ne')).congr_deriv ?_
  unfold Q_poly
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  rw [ell_sq (Ico_subset_Icc_self hy)]
  ring

theorem slideFy_eq_neg_P0 (y : ℝ) : slideFy c g y = -P0_fun c g y := by
  unfold slideFy P0_fun
  ring

theorem slideF_intercept (hy : y ∈ Ico (0 : ℝ) 1) :
    slideF c g y + y * P0_fun c g y = V0_fun c g y := by
  have hl := ell_pos hy
  unfold slideF P0_fun V0_fun
  field_simp
  rw [ell_sq (Ico_subset_Icc_self hy)]
  ring

variable (S : ShootingBounds) {g : ℝ}

theorem Q_sign_change (hg : g ∈ J_shoot) :
    ∃ r ∈ Ioo 0 (S.T g), Q_poly S.C g r = 0 ∧
      (∀ y ∈ Ico 0 r, 0 < Q_poly S.C g y) ∧
      (∀ y ∈ Ioc r 1, Q_poly S.C g y < 0) := by
  obtain ⟨ht, ht1, hQ, _⟩ := S.hroot.2.1 g hg
  have h0 : 0 < Q_poly S.C g 0 := by
    simpa [Q_poly] using sub_pos.mpr (S.hshape_B_lt_one g hg)
  have h1 : Q_poly S.C g 1 < 0 := by
    rw [show Q_poly S.C g 1 = 3 * (1 - A_coef S.C g) by unfold Q_poly; ring]
    exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (S.hshape_A_gt_one g hg))
  have hc : ContinuousOn (Q_poly S.C g) (Icc 0 (S.T g)) := by unfold Q_poly; fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Ioo' ht.le hc ⟨hQ, h0⟩
  have hr1 := hr.2.trans ht1
  let L (y : ℝ) := (2 + B_coef S.C g) * (y + r) - 3 * A_coef S.C g
  have factor (y : ℝ) : Q_poly S.C g y = (y - r) * L y := by
    unfold Q_poly at he ⊢
    unfold L
    linear_combination he
  rw [factor] at h0 h1
  have hL0 := neg_of_mul_pos_right h0 (sub_nonpos.mpr hr.1.le)
  have hL1 := neg_of_mul_neg_right h1 (sub_nonneg.mpr hr1.le)
  have hL (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : L y < 0 := by
    rcases hy.1.eq_or_lt with rfl | hy0
    · exact hL0
    rw [show L y = (1 - y) * L 0 + y * L 1 by unfold L; ring]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2) hL0.le)
      (mul_neg_of_pos_of_neg hy0 hL1)
  refine ⟨r, hr, he, fun y hy => ?_, fun y hy => ?_⟩
  · rw [factor]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hy.2) (hL y ⟨hy.1, (hy.2.trans hr1).le⟩)
  · rw [factor]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hy.1) (hL y ⟨(hr.1.trans hy.1).le, hy.2⟩)

def slideObjective (g y : ℝ) : ℝ := slideF S.C g y + y * P0_fun S.C g (S.T g)

theorem slideObjective_deriv (g : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (slideObjective S g) (slideFy S.C g y + P0_fun S.C g (S.T g)) y := by
  refine ((slideF_deriv S.C g hy).fun_add
    ((hasDerivAt_id' y).mul_const (P0_fun S.C g (S.T g)))).congr_deriv ?_
  rw [one_mul]

theorem slideObjective_stationary (hg : g ∈ J_shoot) :
    HasDerivAt (slideObjective S g) 0 (S.T g) ∧
    slideObjective S g (S.T g) = V0_fun S.C g (S.T g) := by
  obtain ⟨ht, ht1, _⟩ := S.hroot.2.1 g hg
  have ht' : S.T g ∈ Ico (0 : ℝ) 1 := ⟨ht.le, ht1⟩
  refine ⟨(slideObjective_deriv S g ht').congr_deriv ?_, slideF_intercept S.C g ht'⟩
  rw [slideFy_eq_neg_P0, neg_add_cancel]

theorem slideObjective_shape (hg : g ∈ J_shoot) :
    ∃ r ∈ Ioo 0 (S.T g), ConvexOn ℝ (Icc 0 r) (slideObjective S g) ∧
      ConcaveOn ℝ (Ico r 1) (slideObjective S g) := by
  obtain ⟨r, hr, _, hpos, hneg⟩ := Q_sign_change S hg
  have hr1 := hr.2.trans (S.hroot.2.1 g hg).2.1
  have hl : Icc 0 r ⊆ Ico (0 : ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.trans_lt hr1⟩
  have hu : Ico r 1 ⊆ Ico (0 : ℝ) 1 := fun _ hx => ⟨hr.1.le.trans hx.1, hx.2⟩
  let G' (y : ℝ) := slideFy S.C g y + P0_fun S.C g (S.T g)
  let G'' (y : ℝ) := Q_poly S.C g y / ell y ^ 5
  have hd (y) (hy : y ∈ Ico (0 : ℝ) 1) : HasDerivAt G' (G'' y) y :=
    (slideFy_deriv S.C g hy).add_const _
  refine ⟨r, hr, ?_, ?_⟩
  · refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := G') (f'' := G'')
      (fun _ hx => (slideObjective_deriv S g (hl hx)).continuousAt.continuousWithinAt)
      (fun _ hx => (slideObjective_deriv S g (hl (interior_subset hx))).hasDerivWithinAt)
      (fun _ hx => (hd _ (hl (interior_subset hx))).hasDerivWithinAt) ?_
    intro y hy
    have he := ell_pos (hl (interior_subset hy))
    rw [interior_Icc] at hy
    exact div_nonneg (hpos y ⟨hy.1.le, hy.2⟩).le (pow_nonneg he.le _)
  · refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ico _ _) (f' := G') (f'' := G'')
      (fun _ hx => (slideObjective_deriv S g (hu hx)).continuousAt.continuousWithinAt)
      (fun _ hx => (slideObjective_deriv S g (hu (interior_subset hx))).hasDerivWithinAt)
      (fun _ hx => (hd _ (hu (interior_subset hx))).hasDerivWithinAt) ?_
    intro y hy
    have he := ell_pos (hu (interior_subset hy))
    rw [interior_Ico] at hy
    exact (div_neg_of_neg_of_pos (hneg y ⟨hy.1, hy.2.le⟩) (pow_pos he _)).le

theorem slideF_support (hg : g ∈ J_shoot) (hy : y ∈ Ico (0 : ℝ) 1) :
    slideF S.C g y + y * P0_fun S.C g (S.T g) ≤ V0_fun S.C g (S.T g) := by
  obtain ⟨r, hr, hconv, hconc⟩ := slideObjective_shape S hg
  obtain ⟨hd, hv⟩ := slideObjective_stationary S hg
  have ht : S.T g ∈ Ico r 1 := ⟨hr.2.le, (S.hroot.2.1 g hg).2.1⟩
  have hmax (x) (hx : x ∈ Ico r 1) : slideObjective S g x ≤ V0_fun S.C g (S.T g) := by
    rw [← hv]
    rcases lt_trichotomy x (S.T g) with h | rfl | h
    · exact (slope_nonneg_iff_of_le h.le).mp (hconc.le_slope_of_hasDerivAt hx ht h hd)
    · exact le_rfl
    · exact (slope_nonpos_iff_of_le h.le).mp (hconc.slope_le_of_hasDerivAt ht hx h hd)
  rcases le_total r y with h | h
  · exact hmax y ⟨h, hy.2⟩
  have h0 : slideObjective S g 0 < V0_fun S.C g (S.T g) := by
    simp [slideObjective, slideF, ell]
    linarith only [S.hshape_Z0_pos g hg]
  exact (hconv.le_max_of_mem_Icc (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le)
    ⟨hy.1, h⟩).trans (max_le h0.le (hmax r ⟨le_rfl, hr.2.trans ht.2⟩))

end

end DelaunayChains.Switches
