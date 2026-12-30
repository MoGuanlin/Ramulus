import DelaunayChains.SignedPotential.SlideReduction
import DelaunayChains.SignedPotential.SlideSupport

namespace DelaunayChains.SignedPotential

open ODEModel Set Real

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S) {x z : ℝ}

theorem sqrt_sq_sub_B_sq (S : ShootingBounds) {g : ℝ} (hg : g ∈ J_shoot) :
    √(S.C ^ 2 - B_coef S.C g ^ 2) = A_coef S.C g := by
  have he : S.C ^ 2 - B_coef S.C g ^ 2 = A_coef S.C g ^ 2 := by
    rw [B_coef, A_coef, mul_pow, mul_pow, cos_sq']
    ring
  rw [he, sqrt_sq (A_pos S hg).le]

private theorem neg_height_mem (S : ShootingBounds) (hz : z ∈ Icc (-1 : ℝ) 0) :
    -z ∈ heightRange S := by
  apply unit_subset_heightRange
  simpa only [neg_mem_Icc_iff, neg_zero] using hz

theorem slideValue_lower_eq (x : ℝ) (hz : z ∈ Icc (-1 : ℝ) 0) :
    let g := minAngle B (-z)
    slideValue B x z (B_o_z B false x z) =
      ell x * (1 + x * z) * A_coef S.C g - 1 + x * V_of S.C S.T k_corr g -
        x ^ 2 * B_coef S.C g := by
  have hu := neg_height_mem S hz
  have hg := angle_subset B (minAngle_mem B hu)
  simp only [slideValue, B_o_z, Bool.false_eq_true, ↓reduceIte, sqrt_sq_sub_B_sq S hg,
    B_o_of_nonpos B x hz.2, R_dual_eq B hu, B_o_x_of_nonpos B x hz.2, ell]
  ring

theorem slideValue_lower_zero_pos (hz : z ∈ Icc (-1 : ℝ) 0) :
    0 < slideValue B 0 z (B_o_z B false 0 z) := by
  rw [slideValue_lower_eq B 0 hz]
  simpa [ell] using sub_pos.mpr
    (S.hshape_A_gt_one _ (angle_subset B (minAngle_mem B (neg_height_mem S hz))))

theorem ell_ell (hx : x ∈ Icc (0 : ℝ) 1) : ell (ell x) = x := by
  unfold ell
  rw [sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)), sub_sub_cancel, sqrt_sq hx.1]

theorem slideValue_lower_factor (hx : x ∈ Ioc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 0) :
    let g := minAngle B (-z)
    slideValue B x z (B_o_z B false x z) =
      x * (V_of S.C S.T k_corr g - ell x * (-z * A_coef S.C g) - F S.C g (ell x)) := by
  rw [slideValue_lower_eq B x hz]
  dsimp only [F]
  rw [ell_ell (Ioc_subset_Icc_self hx)]
  field_simp [hx.1.ne']
  ring

theorem slideValue_lower_of_pos (hx : x ∈ Ioc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 0) :
    let g := minAngle B (-z)
    0 ≤ slideValue B x z (B_o_z B false x z) ∧
      (slideValue B x z (B_o_z B false x z) = 0 ↔
        ell x = S.T g ∧ -z * A_coef S.C g = P0_fun S.C g (S.T g) ∧ k_corr g = 0) := by
  let g := minAngle B (-z)
  have hu := neg_height_mem S hz
  have hg : g ∈ J_shoot := angle_subset B (minAngle_mem B hu)
  have ht : ell x ∈ Ico (0 : ℝ) 1 := by
    refine ⟨sqrt_nonneg _, (sqrt_lt' zero_lt_one).mpr ?_⟩
    rw [one_pow]
    exact sub_lt_self _ (sq_pos_of_pos hx.1)
  have hF := sub_nonneg.mpr (slideSupport_le_V0 S hg ht)
  have hp := sub_nonneg.mpr (minAngle_mul_A_le_P0 B hu)
  have hk : 0 ≤ k_corr g := div_nonneg (le_max_left _ _) (by norm_num)
  have hgap :
      V_of S.C S.T k_corr g - ell x * (-z * A_coef S.C g) - F S.C g (ell x) =
        (V0_fun S.C g (S.T g) - slideSupport S g (ell x)) +
          (ell x * (P0_fun S.C g (S.T g) - -z * A_coef S.C g) + k_corr g) := by
    unfold V_of slideSupport
    ring
  rw [slideValue_lower_factor B hx hz, hgap]
  have hpk := add_nonneg (mul_nonneg ht.1 hp) hk
  refine ⟨mul_nonneg hx.1.le (add_nonneg hF hpk), ?_⟩
  rw [mul_eq_zero_iff_left hx.1.ne', add_eq_zero_iff_of_nonneg hF hpk,
    add_eq_zero_iff_of_nonneg (mul_nonneg ht.1 hp) hk, sub_eq_zero]
  have he : V0_fun S.C g (S.T g) = slideSupport S g (ell x) ↔ ell x = S.T g := by
    constructor
    · exact fun h => by_contra fun hn => (slideSupport_lt_V0_of_ne S hg ht hn).ne' h
    intro h
    rw [h, slideSupport_at_T S hg]
  rw [he]
  refine and_congr_right fun h => ?_
  have htpos : 0 < ell x := h.symm ▸ (S.hroot.2.1 g hg).1
  rw [mul_eq_zero_iff_left htpos.ne', sub_eq_zero, eq_comm (a := P0_fun S.C g (S.T g))]

theorem slideValue_lower_nonneg (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 0) :
    0 ≤ slideValue B x z (B_o_z B false x z) := by
  rcases hx.1.eq_or_lt with rfl | h
  · exact (slideValue_lower_zero_pos B hz).le
  exact (slideValue_lower_of_pos B ⟨h, hx.2⟩ hz).1

end

end DelaunayChains.SignedPotential
