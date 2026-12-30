import DelaunayDirect.SaturatedTrials.TrialAngles
import DelaunayDirect.SaturatedTrials.TrialTightLeft

namespace DelaunayDirect.SaturatedTrials

open Real Set

namespace TightLeft

variable {i l q β Y : ℝ}

theorem one_add_Y_pos (hβ : |β| < q) (hY : |Y| ≤ 1)
    (hq : q + β = (1 + Y) * (sin i + u i l * cos i)) :
    0 < 1 + Y := by
  have hpos : 0 < q + β := neg_lt_iff_pos_add'.mp (abs_lt.mp hβ).1
  rw [hq] at hpos
  exact lt_of_le_of_ne' (neg_le_iff_add_nonneg'.mp (abs_le.mp hY).1)
    (left_ne_zero_of_mul hpos.ne')

theorem one_sub_mul_cot_mem (hl : l ∈ Ioo 0 (π / 2)) :
    1 - l * cot l ∈ Ioo 0 1 := by
  have hd : l ∈ Ioo 0 π := ⟨hl.1, hl.2.trans (half_lt_self pi_pos)⟩
  have hs := sin_pos_of_mem_Ioo hd
  have hc : 0 < cos l := cos_pos_of_mem_Ioo
    ⟨(neg_neg_of_pos pi_div_two_pos).trans hl.1, hl.2⟩
  rw [cot_eq_cos_div_sin, ← mul_div_assoc]
  refine ⟨sub_pos.mpr ?_, sub_lt_self _ (div_pos (mul_pos hl.1 hc) hs)⟩
  rw [div_lt_iff₀ hs, one_mul]
  exact sub_pos.mp (sin_sub_mul_cos_pos hd)

theorem cot_nonneg (hi : i ∈ Ioc 0 (π / 2)) : 0 ≤ cot i := by
  have hs := sin_pos_of_mem_Ioo (Ioc_subset_Ioo_right (half_lt_self pi_pos) hi)
  have hc : 0 ≤ cos i := cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hi.1.le, hi.2⟩
  rw [cot_eq_cos_div_sin]
  exact div_nonneg hc hs.le

theorem u_mem_of_le_pi_div_two (hi : i ∈ Ioc 0 (π / 2)) (hl : l ∈ Ioo 0 (π / 2)) :
    u i l ∈ Icc l (l + cot i) := by
  have hc := cot_nonneg hi
  obtain ⟨h₀, h₁⟩ := one_sub_mul_cot_mem hl
  exact ⟨le_add_of_nonneg_right (mul_nonneg h₀.le hc),
    add_le_add_right (mul_le_of_le_one_left hc h₁.le) l⟩

theorem neg_cot_lt_cot (hi : 0 < i) (hl : 0 < l) (ha : i + l < π) :
    -cot l < cot i := by
  have h := lt_sub_iff_add_lt.mpr ha
  have hj : π - l ∈ Ioo 0 π := ⟨hi.trans h, sub_lt_self _ hl⟩
  have he := (sub_pos.mpr h).trans_le (angle_change_le_cot ⟨hi, h.trans hj.2⟩ hj h.le)
  rw [cos_pi_sub, sin_pi_sub, neg_div] at he
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin]
  exact sub_pos.mp he

theorem lower_eq (hs : 0 < sin l) :
    l - (1 - l * cot l) * cot l = (l - sin l * cos l) / sin l ^ 2 := by
  rw [cot_eq_cos_div_sin]
  field_simp
  linear_combination l * sin_sq_add_cos_sq l

theorem lower_pos (hl : l ∈ Ioo 0 (π / 2)) :
    0 < (l - sin l * cos l) / sin l ^ 2 := by
  have hs := sin_pos_of_pos_of_lt_pi hl.1 (hl.2.trans (half_lt_self pi_pos))
  have hlt : sin l * cos l < l :=
    (mul_le_of_le_one_right hs.le (cos_le_one l)).trans_lt (sin_lt hl.1)
  exact div_pos (sub_pos.mpr hlt) (pow_pos hs 2)

theorem lower_lt_u (hi : 0 < i) (hl : l ∈ Ioo 0 (π / 2)) (ha : i + l < π) :
    (l - sin l * cos l) / sin l ^ 2 < u i l := by
  have hs := sin_pos_of_pos_of_lt_pi hl.1 (hl.2.trans (half_lt_self pi_pos))
  rw [← lower_eq hs, sub_eq_add_neg, ← mul_neg, u]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (neg_cot_lt_cot hi hl.1 ha)
    (one_sub_mul_cot_mem hl).1) l

theorem u_pos (hi : 0 < i) (hl : l ∈ Ioo 0 (π / 2)) (ha : i + l < π) :
    0 < u i l := by
  rcases le_or_gt i (π / 2) with h | h
  · exact hl.1.trans_le (u_mem_of_le_pi_div_two ⟨hi, h⟩ hl).1
  · exact (lower_pos hl).trans (lower_lt_u (pi_div_two_pos.trans h) hl ha)

end TightLeft

namespace Pattern.FreeTrial

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial) {v Y : ℝ}

theorem tight_left_u_pos (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    0 < TightLeft.u t.i t.l :=
  TightLeft.u_pos (t.angles hp).1 (t.left_decrease_mem hp ht hl) (t.left_angle_lt_pi hp ht)

theorem tight_left_lower (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left)
    (hY : 0 < 1 + Y) (hL : t.Li v Y + t.H' v t.i = (1 + Y) * TightLeft.u t.i t.l) :
    0 < t.Li v Y + t.H' v t.i := by
  rw [hL]
  exact mul_pos hY (t.tight_left_u_pos hp ht hl)

theorem tight_left_lower_of_stationarity {n : ℝ}
    (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left) (hv : 0 < v)
    (hzero : (∑ f, (P f).w * P.b v f) = 0)
    (hY : |Y| ≤ 1) (hn : n + t.H v t.i = 1 + Y)
    (ha : n = SaturatedTrials.Q v (P.φ t.left.castSucc) * sin (P.A t.left) +
      (P.suffixP v t.left.castSucc + P.z t.left.castSucc * Y) * cos (P.A t.left))
    (hi : n = t.Q v * sin t.i + t.Z v Y * cos t.i) :
    0 < 1 + Y ∧ 0 < t.Li v Y + t.H' v t.i := by
  have hstart := t.tight_left_start hp ht hl hzero ha
  obtain ⟨hL, hq⟩ := t.tight_left_identities hp ht hl hstart hi hn
  have hy := TightLeft.one_add_Y_pos (t.abs_β_lt hp hv) hY hq
  exact ⟨hy, t.tight_left_lower hp ht hl hy hL⟩

end Pattern.FreeTrial

end DelaunayDirect.SaturatedTrials
