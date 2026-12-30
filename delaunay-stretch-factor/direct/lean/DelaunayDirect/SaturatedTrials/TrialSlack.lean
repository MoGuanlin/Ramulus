import DelaunayDirect.SaturatedTrials.TrialAngles
import DelaunayDirect.SaturatedTrials.TrialBalance

namespace DelaunayDirect.SaturatedTrials

open Real

theorem tan_half_mul_sin {d : ℝ} (hd : d ∈ Set.Ioo 0 π) :
    tan (d / 2) * sin d = 1 - cos d := by
  have hc : 0 < cos (d / 2) := cos_pos_of_mem_Ioo
    ⟨(neg_neg_of_pos pi_div_two_pos).trans (half_pos hd.1),
      div_lt_div_of_pos_right hd.2 zero_lt_two⟩
  have hs := sin_two_mul (d / 2)
  have he := cos_two_mul_eq_one_sub (d / 2)
  rw [mul_div_cancel₀ d two_ne_zero] at hs he
  rw [tan_eq_sin_div_cos, hs, he, mul_comm (2 * sin _) (cos _), ← mul_assoc,
    div_mul_cancel₀ _ hc.ne']
  ring

theorem slack_cauchy {r B L : ℝ} (hr : 0 < r) (hB : 0 < B) (hL : 0 < L) (h b : ℝ) :
    (r * h + B * b) ^ 2 ≤ (r * h ^ 2 / L + B) * (r * L + B * b ^ 2) := by
  apply sub_nonneg.mp
  calc
    0 ≤ r * B * (h * b - L) ^ 2 / L :=
      div_nonneg (mul_nonneg (mul_pos hr hB).le (sq_nonneg _)) hL.le
    _ = _ := by field_simp; ring

namespace Pattern.FreeTrial

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial) {v Y ρ : ℝ}

theorem angle_gap (hp : P.Strict) : t.j - t.i ∈ Set.Ioo 0 π := by
  obtain ⟨hi, hij, hj⟩ := t.angles hp
  exact ⟨sub_pos.mpr hij, (sub_lt_self t.j hi).trans hj⟩

theorem resolve_angles {Ni Nj : ℝ}
    (hi : Ni = t.Q v * sin t.i + t.Z v Y * cos t.i)
    (hj : Nj = t.Q v * sin t.j + t.Z v Y * cos t.j) :
    Ni = Nj * cos (t.j - t.i) + t.Lj v Y * sin (t.j - t.i) := by
  rw [hi, hj, Lj]
  conv_lhs =>
    rw [← sub_sub_cancel t.j t.i, sin_sub t.j (t.j - t.i), cos_sub t.j (t.j - t.i)]
  ring

theorem resolve_height (v : ℝ) :
    t.H v t.i = t.H v t.j * cos (t.j - t.i) - t.H' v t.j * sin (t.j - t.i) := by
  unfold H H'
  conv_lhs =>
    rw [← sub_sub_cancel t.j t.i, cos_sub t.j (t.j - t.i), sin_sub t.j (t.j - t.i)]
  ring

theorem slack_identities (hp : P.Strict)
    (hi : 1 + ρ = t.Q v * sin t.i + t.Z v Y * cos t.i)
    (hj : 1 = t.Q v * sin t.j + t.Z v Y * cos t.j)
    (hl : Y = t.H v t.i + ρ) (hr : Y = t.H v t.j) :
    t.Lj v Y = tan ((t.j - t.i) / 2) + ρ / sin (t.j - t.i) ∧
    t.Lj v Y - t.H' v t.j = (1 + Y) * tan ((t.j - t.i) / 2) := by
  have hd := t.angle_gap hp
  have hs := (sin_pos_of_mem_Ioo hd).ne'
  have hN := t.resolve_angles hi hj
  have hH := t.resolve_height v
  rw [one_mul] at hN
  rw [← hr] at hH
  constructor
  · apply mul_right_cancel₀ hs
    rw [add_mul, div_mul_cancel₀ _ hs, tan_half_mul_sin hd]
    linear_combination -hN
  · apply mul_right_cancel₀ hs
    rw [mul_assoc (1 + Y), tan_half_mul_sin hd]
    linear_combination -hN - hH - hl

theorem slack_bounds (hp : P.Strict) (hρ : 0 ≤ ρ) (hY : |Y| ≤ 1)
    (hL : t.Lj v Y = tan ((t.j - t.i) / 2) + ρ / sin (t.j - t.i))
    (he : t.Lj v Y - t.H' v t.j = (1 + Y) * tan ((t.j - t.i) / 2)) :
    0 < t.Lj v Y ∧ |t.H' v t.j| ≤ t.Lj v Y := by
  have hd := t.angle_gap hp
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos hd.1)
    (div_lt_div_of_pos_right hd.2 zero_lt_two)
  have hle : tan ((t.j - t.i) / 2) ≤ t.Lj v Y := by
    rw [hL]
    exact le_add_of_nonneg_right (div_nonneg hρ (sin_pos_of_mem_Ioo hd).le)
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hY
  have hb : t.Lj v Y - t.H' v t.j ∈ Set.Icc 0 (2 * t.Lj v Y) := by
    rw [he]
    exact ⟨mul_nonneg (by linarith only [hy₁]) ht.le,
      mul_le_mul (by linarith only [hy₂]) hle ht.le (by norm_num)⟩
  exact ⟨ht.trans_le hle, abs_le.mpr ⟨by linarith only [hb.2], sub_nonneg.mp hb.1⟩⟩

theorem r_mul_Lj_add_ℬ (hp : P.Strict) (v Y : ℝ) :
    t.r * t.Lj v Y + t.ℬ v = t.W v - t.M v Y := by
  rw [← t.M_add_r_mul_N hp v Y, N, mul_add, mul_div_cancel₀ _ (t.r_pos hp).ne',
    add_sub_cancel_left, add_comm]

theorem slack_square_lt (hp : P.Strict) (hv : 0 < v) (hM : 0 < t.M v Y)
    (hL : 0 < t.Lj v Y) (hH : |t.H' v t.j| ≤ t.Lj v Y) (b : ℝ) :
    (t.r * t.H' v t.j + t.ℬ v * b) ^ 2 / t.W v <
      t.r * t.Lj v Y + t.ℬ v * b ^ 2 := by
  have hr := t.r_pos hp
  have hB := t.ℬ_pos hp hv
  have hfirst : t.r * t.H' v t.j ^ 2 / t.Lj v Y + t.ℬ v < t.W v := by
    calc
      _ ≤ t.r * t.Lj v Y + t.ℬ v := by
        apply add_le_add_left
        rw [div_le_iff₀ hL, mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hH.trans (le_abs_self _))) hr.le
      _ = t.W v - t.M v Y := t.r_mul_Lj_add_ℬ hp v Y
      _ < t.W v := sub_lt_self _ hM
  have hsecond := add_pos_of_pos_of_nonneg (mul_pos hr hL) (mul_nonneg hB.le (sq_nonneg b))
  rw [div_lt_iff₀' (t.W_pos hp hv)]
  exact (slack_cauchy hr hB hL _ b).trans_lt (mul_lt_mul_of_pos_right hfirst hsecond)

theorem slack_second_pos (hp : P.Strict) (hs : ¬P.Tight t.right) (hv : 0 < v)
    (hM : 0 < t.M v Y) (hL : 0 < t.Lj v Y) (hH : |t.H' v t.j| ≤ t.Lj v Y) :
    0 < t.Li v Y * t.bi ^ 2 + t.r * t.Lj v Y * t.bj ^ 2 +
      t.𝒜 v * t.bi ^ 2 + t.ℬ v * t.bq ^ 2 -
      (t.H' v t.i * t.bi - t.r * t.H' v t.j * t.bj - t.𝒜 v * t.bi - t.ℬ v * t.bq) ^ 2 /
        t.W v := by
  obtain ⟨hi, hj, hq⟩ := t.velocities_slack hp hs
  have he : t.H' v t.i * t.bi - t.r * t.H' v t.j * t.bj - t.𝒜 v * t.bi - t.ℬ v * t.bq =
      -(t.r * t.H' v t.j + t.ℬ v * (t.z * cos t.j)) := by
    rw [hi, hj, hq]
    ring
  rw [he, neg_sq, hi, hj, hq]
  simpa using sub_pos.mpr (t.slack_square_lt hp hv hM hL hH (t.z * cos t.j))

end Pattern.FreeTrial

end DelaunayDirect.SaturatedTrials
