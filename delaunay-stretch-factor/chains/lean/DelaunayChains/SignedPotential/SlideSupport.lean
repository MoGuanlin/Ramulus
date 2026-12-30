import DelaunayChains.SignedPotential.ProfileAlgebra
import Mathlib.Analysis.Convex.Deriv

namespace DelaunayChains.SignedPotential

open ODEModel Set

noncomputable section

variable (S : ShootingBounds) {g y : ℝ}

theorem Q_poly_sign_change (hg : g ∈ J_shoot) :
    ∃ r ∈ Ioo 0 (S.T g), Q_poly S.C g r = 0 ∧
      (∀ y ∈ Ico 0 r, 0 < Q_poly S.C g y) ∧
      (∀ y ∈ Ioc r 1, Q_poly S.C g y < 0) := by
  obtain ⟨ht, ht₁, hQ, _⟩ := S.hroot.2.1 g hg
  have h₀ : 0 < Q_poly S.C g 0 := by
    simpa [Q_poly] using sub_pos.mpr (S.hshape_B_lt_one g hg)
  have h₁ : Q_poly S.C g 1 < 0 := by
    unfold Q_poly
    linarith only [S.hshape_A_gt_one g hg]
  have hc : Continuous (Q_poly S.C g) := by unfold Q_poly; fun_prop
  obtain ⟨r, hr, hz⟩ := intermediate_value_Ioo' ht.le hc.continuousOn ⟨hQ, h₀⟩
  have hr₁ := hr.2.trans ht₁
  let d (y : ℝ) := (2 + B_coef S.C g) * (y + r) - 3 * A_coef S.C g
  have factor (y : ℝ) : Q_poly S.C g y = (y - r) * d y := by
    calc
      _ = Q_poly S.C g y - Q_poly S.C g r := by rw [hz, sub_zero]
      _ = _ := by unfold Q_poly d; ring
  rw [factor] at h₀ h₁
  have hd₀ := neg_of_mul_pos_right h₀ (sub_nonpos.mpr hr.1.le)
  have hd₁ := neg_of_mul_neg_right h₁ (sub_nonneg.mpr hr₁.le)
  have hd (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : d y < 0 := by
    rcases hy.2.eq_or_lt with rfl | h
    · exact hd₁
    calc
      _ = (1 - y) * d 0 + y * d 1 := by unfold d; ring
      _ < 0 := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr h) hd₀)
        (mul_nonpos_of_nonneg_of_nonpos hy.1 hd₁.le)
  refine ⟨r, hr, hz, ?_, ?_⟩
  · intro y hy
    rw [factor]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hy.2) (hd y ⟨hy.1, hy.2.le.trans hr₁.le⟩)
  intro y hy
  rw [factor]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hy.1) (hd y ⟨hr.1.le.trans hy.1.le, hy.2⟩)

def slideSupport (g y : ℝ) : ℝ := F S.C g y + y * P0_fun S.C g (S.T g)

theorem hasDerivAt_slideSupport (hy : y ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (slideSupport S g) (Fy S.C g y + P0_fun S.C g (S.T g)) y :=
  ((hasDerivAt_F_y S.C g hy).fun_add
    ((hasDerivAt_id' y).mul_const (P0_fun S.C g (S.T g)))).congr_deriv (by rw [one_mul])

theorem deriv2_slideSupport (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv^[2] (slideSupport S g) y = Q_poly S.C g y / ell y ^ 5 := by
  have hd := (hasDerivAt_Fy_y S.C g (Ioo_subset_Ico_self hy)).add_const
    (P0_fun S.C g (S.T g))
  change deriv (deriv (slideSupport S g)) y = _
  refine (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
  exact (hasDerivAt_slideSupport S (g := g) (Ioo_subset_Ico_self hz)).deriv

theorem slideSupport_curvature (hg : g ∈ J_shoot) :
    ∃ r ∈ Ioo 0 (S.T g), StrictConvexOn ℝ (Icc 0 r) (slideSupport S g) ∧
      StrictConcaveOn ℝ (Ico r 1) (slideSupport S g) := by
  obtain ⟨r, hr, _, hpos, hneg⟩ := Q_poly_sign_change S hg
  have hr₁ := hr.2.trans (S.hroot.2.1 g hg).2.1
  have hc : ContinuousOn (slideSupport S g) (Ico 0 1) :=
    fun _ hy => (hasDerivAt_slideSupport S hy).continuousAt.continuousWithinAt
  refine ⟨r, hr, ?_, ?_⟩
  · apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (hc.mono (fun _ hy => ⟨hy.1, hy.2.trans_lt hr₁⟩))
    rw [interior_Icc]
    intro y hy
    have h : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hr₁⟩
    rw [deriv2_slideSupport S h]
    exact div_pos (hpos y (Ioo_subset_Ico_self hy)) (pow_pos (ell_pos (Ioo_subset_Ico_self h)) _)
  apply strictConcaveOn_of_deriv2_neg (convex_Ico _ _) (hc.mono (Ico_subset_Ico_left hr.1.le))
  rw [interior_Ico]
  intro y hy
  have h : y ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans hy.1, hy.2⟩
  rw [deriv2_slideSupport S h]
  exact div_neg_of_neg_of_pos (hneg y (Ioo_subset_Ioc_self hy))
    (pow_pos (ell_pos (Ioo_subset_Ico_self h)) _)

theorem slideSupport_at_T (hg : g ∈ J_shoot) :
    slideSupport S g (S.T g) = V0_fun S.C g (S.T g) := by
  obtain ⟨h₀, h₁, _⟩ := S.hroot.2.1 g hg
  rw [slideSupport, P0_eq_neg_Fy, V0_eq_F_sub S.C g ⟨h₀.le, h₁⟩, mul_neg, sub_eq_add_neg]

theorem slideSupport_lt_V0_of_ne (hg : g ∈ J_shoot) (hy : y ∈ Ico (0 : ℝ) 1)
    (hne : y ≠ S.T g) : slideSupport S g y < V0_fun S.C g (S.T g) := by
  obtain ⟨r, hr, hl, hu⟩ := slideSupport_curvature S hg
  obtain ⟨ht, ht₁, _⟩ := S.hroot.2.1 g hg
  have hT : S.T g ∈ Ico r 1 := ⟨hr.2.le, ht₁⟩
  have hd : HasDerivAt (slideSupport S g) 0 (S.T g) := by
    simpa only [P0_eq_neg_Fy, add_neg_cancel] using
      hasDerivAt_slideSupport S (g := g) ⟨ht.le, ht₁⟩
  have upper (w : ℝ) (hw : w ∈ Ico r 1) (hne : w ≠ S.T g) :
      slideSupport S g w < V0_fun S.C g (S.T g) := by
    rw [← slideSupport_at_T S hg]
    rcases lt_or_gt_of_ne hne with h | h
    · exact (slope_pos_iff_of_le h.le).mp (hu.lt_slope_of_hasDerivAt hw hT h hd)
    exact (slope_neg_iff_of_le h.le).mp (hu.slope_lt_of_hasDerivAt hT hw h hd)
  rcases le_total y r with h | h
  · have h₀ : slideSupport S g 0 < V0_fun S.C g (S.T g) := by
      simp [slideSupport, F, ell]
      linarith only [S.hshape_Z0_pos g hg]
    have hseg := hl.convexOn.le_on_segment (left_mem_Icc.mpr hr.1.le)
      (right_mem_Icc.mpr hr.1.le) (z := y) (by rw [segment_eq_Icc hr.1.le]; exact ⟨hy.1, h⟩)
    exact hseg.trans_lt (max_lt h₀ (upper r ⟨le_rfl, hr.2.trans ht₁⟩ hr.2.ne))
  exact upper y ⟨h, hy.2⟩ hne

theorem slideSupport_le_V0 (hg : g ∈ J_shoot) (hy : y ∈ Ico (0 : ℝ) 1) :
    slideSupport S g y ≤ V0_fun S.C g (S.T g) := by
  rcases eq_or_ne y (S.T g) with rfl | h
  · exact (slideSupport_at_T S hg).le
  exact (slideSupport_lt_V0_of_ne S hg hy h).le

end

end DelaunayChains.SignedPotential
