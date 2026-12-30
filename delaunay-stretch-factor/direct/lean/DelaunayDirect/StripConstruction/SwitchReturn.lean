import DelaunayDirect.DirectModel
import DelaunayDirect.StripConstruction.SwitchRotation

namespace DelaunayDirect.StripConstruction

open Real Set DirectModel

variable {b : ℝ}

theorem return_angle_existsUnique (hb : 0 < b) (hmax : b ≤ 106 / 100) :
    ∃! r, r ∈ Ioo 0 (π / 2 - b) ∧ sin (b + r) + sin r = b := by
  let f (r : ℝ) := sin (b + r) + sin r
  have hπ : b < π / 2 := by linarith [pi_gt_three]
  have hm : StrictMonoOn f (Icc 0 (π / 2 - b)) := by
    intro x hx y hy hxy
    exact add_lt_add
      (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1]) (by linarith [hy.2])
        (add_lt_add_right hxy b))
      (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1]) (by linarith [hy.2]) hxy)
  have hlo : f 0 < b := by simpa [f] using sin_lt hb
  have hhi : b < f (π / 2 - b) := by
    simp only [f, add_sub_cancel, sin_pi_div_two, sin_pi_div_two_sub]
    linarith [one_sub_sq_div_two_le_cos (x := b), pow_le_pow_left₀ hb.le hmax 2]
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Ioo (sub_nonneg.mpr hπ.le) hc.continuousOn
    (show b ∈ Ioo _ _ from ⟨hlo, hhi⟩)
  exact ⟨r, ⟨hr, he⟩, fun s hs => hm.injOn (Ioo_subset_Icc_self hs.1)
    (Ioo_subset_Icc_self hr) (hs.2.trans he.symm)⟩

theorem return_angles (hb : 0 < b) (h1 : b ≤ 1) :
    0 < R_b b ∧ R_b b < T_b b ∧ T_b b < π / 2 ∧ sin (T_b b) + sin (R_b b) = b := by
  obtain ⟨r, hr, he⟩ := (return_angle_existsUnique hb (by linarith)).exists
  have hc : 0 < cos (b / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  have hm : sin (r + b / 2) = b / (2 * cos (b / 2)) := by
    rw [sin_add_sin, add_sub_cancel_right, show (b + r + r) / 2 = r + b / 2 by ring] at he
    rw [eq_div_iff (by positivity)]
    linarith only [he]
  have hR : R_b b = r := by
    rw [R_b, arcsin_eq_of_sin_eq hm ⟨by linarith [hr.1, pi_pos], by linarith [hr.2]⟩,
      add_sub_cancel_right]
  rw [T_b, hR]
  exact ⟨hr.1, by linarith, by linarith [hr.2], he⟩

theorem sin_T_pos (hb : 0 < b) (h1 : b ≤ 1) : 0 < sin (T_b b) := by
  obtain ⟨hr, hrt, ht, _⟩ := return_angles hb h1
  exact sin_pos_of_pos_of_lt_pi (hr.trans hrt) (ht.trans (by linarith [pi_pos]))

theorem sin_R_pos (hb : 0 < b) (h1 : b ≤ 1) : 0 < sin (R_b b) := by
  obtain ⟨hr, hrt, ht, _⟩ := return_angles hb h1
  exact sin_pos_of_pos_of_lt_pi hr (by linarith [pi_pos])

theorem d_ratio_mem (hb : 0 < b) (h1 : b ≤ 1) : d_ratio b ∈ Ioo 0 1 := by
  obtain ⟨hr, hrt, ht, _⟩ := return_angles hb h1
  have hs := sin_T_pos hb h1
  exact ⟨div_pos (sin_R_pos hb h1) hs, (div_lt_one hs).mpr
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) ht.le hrt)⟩

theorem return_root_eq (hb : 0 < b) (h1 : b ≤ 1) :
    √(1 - 2 * d_ratio b * cos b + d_ratio b ^ 2) = sin b / sin (T_b b) := by
  have ht := sin_T_pos hb h1
  have hs := sin_pos_of_pos_of_lt_pi hb (by linarith [pi_gt_three])
  have hr : sin (R_b b) = sin (T_b b) * cos b - cos (T_b b) * sin b := by
    rw [← sin_sub, T_b, add_sub_cancel_left]
  have hsq : 1 - 2 * d_ratio b * cos b + d_ratio b ^ 2 = (sin b / sin (T_b b)) ^ 2 := by
    rw [d_ratio, hr]
    field_simp
    linear_combination sin b ^ 2 * sin_sq_add_cos_sq (T_b b) -
      sin (T_b b) ^ 2 * sin_sq_add_cos_sq b
  rw [hsq, sqrt_sq (div_pos hs ht).le]

theorem return_sin_expansion (hb : 0 < b) (h1 : b ≤ 1) :
    b - sin b = sin (R_b b) * (1 + cos b - sin b * tan (R_b b / 2)) := by
  obtain ⟨hr, hrt, ht, hsum⟩ := return_angles hb h1
  have hh := sin_mul_tan_half hr (by linarith [pi_pos])
  rw [T_b, sin_add] at hsum
  linear_combination sin b * hh - hsum

theorem mul_sin_R_lt (hb : 0 < b) (h1 : b ≤ 1) : b * sin (R_b b) < b - sin b := by
  obtain ⟨hr, _, ht, _⟩ := return_angles hb h1
  rw [T_b] at ht
  have hc : 0 < cos (R_b b / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc' : 0 < cos (b + R_b b / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have he : cos b - sin b * tan (R_b b / 2) = cos (b + R_b b / 2) / cos (R_b b / 2) := by
    rw [tan_eq_sin_div_cos, cos_add]
    field_simp
  rw [return_sin_expansion hb h1, mul_comm b]
  exact mul_lt_mul_of_pos_left (by linarith [div_pos hc' hc]) (sin_R_pos hb h1)

end DelaunayDirect.StripConstruction
