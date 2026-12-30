import DelaunayDirect.SaturatedTrials.TrialTightLower
import DelaunayDirect.SaturatedTrials.TrialTightConstants

namespace DelaunayDirect.SaturatedTrials

open Real Set

namespace TightLeft

variable {i l z Y : ℝ}

private theorem sin_lt_supplement (hi : i < π) : sin i < π - i := by
  rw [← sin_pi_sub i]
  exact sin_lt (sub_pos.mpr hi)

theorem u_lt_of_pi_div_two_le (hi : π / 2 ≤ i) (hl : l ∈ Ioo 0 (π / 2))
    (ha : i + l < π) (he : l + z * sin i ≤ sin (i + l)) :
    u i l < π - i - z * sin i := by
  have hil := lt_add_of_pos_right i hl.1
  have hiπ := hil.trans ha
  have hc : cot i ≤ 0 := by
    have hcos := cos_nonpos_of_pi_div_two_le_of_le hi
      (hiπ.le.trans (le_add_of_nonneg_right pi_div_two_pos.le))
    rw [cot_eq_cos_div_sin]
    exact div_nonpos_of_nonpos_of_nonneg hcos
      (sin_pos_of_pos_of_lt_pi (pi_div_two_pos.trans_le hi) hiπ).le
  have hu : u i l ≤ l :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (one_sub_mul_cot_mem hl).1.le hc)
  have hs := (sin_lt_supplement ha).trans (sub_lt_sub_left hil π)
  exact hu.trans_lt (lt_sub_iff_add_lt.mpr (he.trans_lt hs))

theorem cot_lt_of_split_le (hi : i ∈ Ico (3 / 5) (π / 2)) :
    cot i < π - i - 1 := by
  have hs := split_angle_mem
  have h := angle_change_le_cot ⟨hs.1, hs.2.trans (half_lt_self pi_pos)⟩
    ⟨hs.1.trans_le hi.1, hi.2.trans (half_lt_self pi_pos)⟩ hi.1
  rw [← cot_eq_cos_div_sin, ← cot_eq_cos_div_sin] at h
  linarith only [h, cot_split_lt]

theorem u_lt_of_middle (hi : i ∈ Ico (3 / 5) (π / 2)) (hl : l ∈ Ioo 0 (π / 2))
    (he : l + z * sin i ≤ sin (i + l)) :
    u i l < π - i - z * sin i := by
  have hu := (u_mem_of_le_pi_div_two ⟨split_angle_mem.1.trans_le hi.1, hi.2.le⟩ hl).2
  linarith only [hu, cot_lt_of_split_le hi, he.trans (sin_le_one _)]

theorem upper_of_u_lt (hi : i ∈ Ioo 0 π) (hz : -1 ≤ z) (hY : Y ≤ 1)
    (hy : 0 < 1 + Y) (hu : u i l < π - i - z * sin i) :
    (1 + Y) * u i l < 2 * (π - i - z * Y * sin i) := by
  have hsum : 0 ≤ π - i + z * sin i := by
    linarith only [sin_lt_supplement hi.2, mul_le_mul_of_nonneg_right hz (sin_pos_of_mem_Ioo hi).le]
  refine (mul_lt_mul_of_pos_left hu hy).trans_le ?_
  linear_combination mul_nonneg (sub_nonneg.mpr hY) hsum

theorem strictAntiOn_cos_mul_gap :
    StrictAntiOn (fun x : ℝ => cos x * (π - x - sin x)) (Icc 0 (3 / 5)) := by
  intro x hx y hy hxy
  have hyπ := hy.2.trans_lt split_angle_mem.2
  have hc := cos_lt_cos_of_nonneg_of_le_pi_div_two hx.1 hyπ.le hxy
  have hs := sin_lt_sin_of_lt_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans hx.1) hyπ.le hxy
  have hg := sub_lt_sub (sub_lt_sub_left hxy π) hs
  have hcos := cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos pi_div_two_pos).trans_le hy.1, hyπ⟩
  have hgap := sub_pos.mpr (sin_lt_supplement (hyπ.trans (half_lt_self pi_pos)))
  exact (mul_lt_mul_of_pos_right hc hgap).trans (mul_lt_mul_of_pos_left hg (hcos.trans hc))

theorem upper_of_lt_split {q β v : ℝ} (hi : i ∈ Ioo 0 (3 / 5))
    (hcap : v < cos (3 / 5) * (π - 3 / 5 - sin (3 / 5)))
    (hβ : β < q) (hqv : q ≤ v) (hy : 0 < 1 + Y) (hzY : z * Y ≤ 1)
    (hq : q + β = (1 + Y) * (sin i + u i l * cos i)) :
    (1 + Y) * u i l < 2 * (π - i - z * Y * sin i) := by
  have hiπ := hi.2.trans split_angle_mem.2
  have hc := cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos pi_div_two_pos).trans hi.1, hiπ⟩
  have hs := sin_pos_of_pos_of_lt_pi hi.1 (hiπ.trans (half_lt_self pi_pos))
  have hv : v < cos i * (π - i - sin i) :=
    hcap.trans (strictAntiOn_cos_mul_gap (Ioo_subset_Icc_self hi)
      (right_mem_Icc.mpr split_angle_mem.1.le) hi.2)
  calc
    (1 + Y) * u i l < 2 * v / cos i := by
      rw [lt_div_iff₀ hc]
      linarith only [hq, mul_pos hy hs, hβ, hqv]
    _ < 2 * (π - i - sin i) := by
      rw [div_lt_iff₀ hc]
      linarith only [hv]
    _ ≤ 2 * (π - i - z * Y * sin i) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_of_le_one_left hs.le hzY) _) zero_le_two

end TightLeft

namespace Pattern.FreeTrial

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial) {v Y : ℝ}

theorem tight_left_estimate (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left)
    (hv : 0 < v) (hcap : v < cos (3 / 5) * (π - 3 / 5 - sin (3 / 5)))
    (hzero : (∑ f, (P f).w * P.b v f) = 0) (hY : |Y| ≤ 1)
    (hL : t.Li v Y + t.H' v t.i = (1 + Y) * TightLeft.u t.i t.l)
    (hq : t.Q v + t.β v = (1 + Y) * (sin t.i + TightLeft.u t.i t.l * cos t.i)) :
    0 < t.Li v Y + t.H' v t.i ∧
    t.Li v Y + t.H' v t.i < 2 * (π - t.i - t.z * Y * sin t.i) ∧
    2 * (π - t.i - t.z * Y * sin t.i) ≤ 2 * t.M v Y := by
  have hβ := t.abs_β_lt hp hv
  have hy := TightLeft.one_add_Y_pos hβ hY hq
  refine ⟨t.tight_left_lower hp ht hl hy hL, ?_,
    mul_le_mul_of_nonneg_left (t.M_lower hp hzero Y) zero_le_two⟩
  rw [hL]
  have hi : t.i ∈ Ioo 0 π := (hp.trial_angles t.val).1
  rcases lt_or_ge t.i (3 / 5) with h | h
  · have hqv : t.Q v ≤ v := mul_le_of_le_one_right hv.le (sin_le_one t.φ)
    exact TightLeft.upper_of_lt_split ⟨hi.1, h⟩ hcap (abs_lt.mp hβ).2 hqv hy
      (abs_le.mp (t.abs_z_mul_le hY)).2 hq
  apply TightLeft.upper_of_u_lt hi (abs_le.mp t.abs_z_lt.le).1 (abs_le.mp hY).2 hy
  have hd := t.left_decrease_mem hp ht hl
  have he := t.left_label_bound hp ht hl
  rcases le_or_gt (π / 2) t.i with hmid | hmid
  · exact TightLeft.u_lt_of_pi_div_two_le hmid hd (t.left_angle_lt_pi hp ht) he
  · exact TightLeft.u_lt_of_middle ⟨h, hmid⟩ hd he

theorem tight_left_estimate_of_stationarity {n : ℝ}
    (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left)
    (hv : 0 < v) (hcap : v < 8 / 5) (hzero : (∑ f, (P f).w * P.b v f) = 0)
    (hY : |Y| ≤ 1) (hn : n + t.H v t.i = 1 + Y)
    (ha : n = SaturatedTrials.Q v (P.φ t.left.castSucc) * sin (P.A t.left) +
      (P.suffixP v t.left.castSucc + P.z t.left.castSucc * Y) * cos (P.A t.left))
    (hi : n = t.Q v * sin t.i + t.Z v Y * cos t.i) :
    0 < t.Li v Y + t.H' v t.i ∧
    t.Li v Y + t.H' v t.i < 2 * (π - t.i - t.z * Y * sin t.i) ∧
    2 * (π - t.i - t.z * Y * sin t.i) ≤ 2 * t.M v Y := by
  have hstart := t.tight_left_start hp ht hl hzero ha
  obtain ⟨hL, hq⟩ := t.tight_left_identities hp ht hl hstart hi hn
  exact t.tight_left_estimate hp ht hl hv (hcap.trans TightLeft.split_product_gt) hzero hY hL hq

end Pattern.FreeTrial

end DelaunayDirect.SaturatedTrials
