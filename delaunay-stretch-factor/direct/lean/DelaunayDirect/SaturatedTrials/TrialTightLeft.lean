import DelaunayDirect.SaturatedTrials.GuardCoordinates
import DelaunayDirect.SaturatedTrials.TrialBalance

namespace DelaunayDirect.SaturatedTrials

open Real Set

noncomputable section

namespace TightLeft

variable {i l z : ℝ}

theorem decrease_le_sines (hi : 0 < sin i) (hz : -1 ≤ z)
    (he : l + z * sin i ≤ sin (i + l)) :
    l ≤ sin (i + l) + sin i := by
  linarith only [he, mul_le_mul_of_nonneg_right hz hi.le]

theorem sines_le_two_cos_half (i : ℝ) (hl : l ∈ Ioo 0 π) :
    sin (i + l) + sin i ≤ 2 * cos (l / 2) := by
  have hc : 0 ≤ cos (l / 2) := cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (half_pos hl.1).le,
      (div_lt_div_of_pos_right hl.2 zero_lt_two).le⟩
  rw [sin_add_sin, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_two (sin_le_one _)) hc

theorem decrease_lt_pi_div_two (hl : l ∈ Ioo 0 π) (he : l ≤ 2 * cos (l / 2)) :
    l < π / 2 := by
  by_contra! h
  have hc : cos (l / 2) ≤ cos (π / 4) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [hl.2, pi_pos])
      (by linarith only [h])
  rw [cos_pi_div_four] at hc
  have hb : l ≤ √2 := by linarith only [he, hc]
  exact (hb.trans_lt (sqrt_two_lt_three_halves.trans
    (div_lt_div_of_pos_right pi_gt_three zero_lt_two))).not_ge h

variable {A Y n q₀ q p₀ p z₀ : ℝ}

theorem start_equation (he : l + z * sin i = z₀ * sin A)
    (hr : sin A * p₀ = l + q₀ * cos A - q * cos i + sin i * p)
    (ha : n = q₀ * sin A + (p₀ + z₀ * Y) * cos A) :
    n * sin A = q₀ + ((1 + Y) * l - (q * cos i - (p + z * Y) * sin i)) * cos A := by
  rw [ha]
  linear_combination q₀ * sin_sq_add_cos_sq A + cos A * hr - Y * cos A * he

def u (i l : ℝ) := l + (1 - l * cot l) * cot i

theorem u_mul_sines (hi : 0 < sin i) (hl : 0 < sin l) :
    u i l * (sin i * sin l) =
      cos i * sin l - l * (cos i * cos l - sin i * sin l) := by
  rw [u, cot_eq_cos_div_sin, cot_eq_cos_div_sin]
  field_simp
  ring

variable {ν β L H H' : ℝ}

theorem expand_start
    (ha : n * sin (i + l) = q * cos l - ν * sin l + ((1 + Y) * l - L) * cos (i + l))
    (hq : q = n * sin i + L * cos i) (hν : ν = H * cos i - H' * sin i) :
    (n + H) * cos i * sin l =
      (L + H') * sin i * sin l + (1 + Y) * l * (cos i * cos l - sin i * sin l) := by
  rw [hq, hν, sin_add, cos_add] at ha
  linear_combination ha

theorem identities (hi : 0 < sin i) (hl : 0 < sin l)
    (ha : n * sin (i + l) = q * cos l - ν * sin l + ((1 + Y) * l - L) * cos (i + l))
    (hq : q = n * sin i + L * cos i) (hν : ν = H * cos i - H' * sin i)
    (hβ : β = H * sin i + H' * cos i) (hY : n + H = 1 + Y) :
    L + H' = (1 + Y) * u i l ∧ q + β = (1 + Y) * (sin i + u i l * cos i) := by
  have he := expand_start ha hq hν
  rw [hY] at he
  have hL : L + H' = (1 + Y) * u i l := by
    apply mul_right_cancel₀ (mul_pos hi hl).ne'
    rw [mul_assoc (1 + Y), u_mul_sines hi hl]
    linear_combination -he
  refine ⟨hL, ?_⟩
  rw [hq, hβ]
  linear_combination sin i * hY + cos i * hL

end TightLeft

namespace Pattern.FreeTrial

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial)

def l := P.A t.left - t.i

theorem left_angle : P.A t.left = t.i + t.l := by
  rw [l, add_sub_cancel]

theorem left_angle_lt_pi (hp : P.Strict) (ht : P.Tight t.left) : t.i + t.l < π := by
  rw [← t.left_angle]
  exact (hp.tight_angles ht).1.2

theorem left_turn_eq (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    P.p t.left = t.l := (abs_of_pos hl).symm.trans ht

theorem left_direction (hp : P.Feasible) (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    P.φ t.left.castSucc = t.φ - t.l := by
  have he : t.φ - P.φ t.left.castSucc = t.l := (hp.turn t.left).trans (t.left_turn_eq ht hl)
  rw [← he, sub_sub_cancel]

theorem left_residual (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    t.l + t.z * sin t.i = P.z t.left.castSucc * sin (P.A t.left) := by
  have he := hp.residual_zero t.left
  rw [faceResidual, t.left_turn_eq ht hl] at he
  exact sub_eq_zero.mp he

theorem left_label_bound (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    t.l + t.z * sin t.i ≤ sin (t.i + t.l) := by
  rw [t.left_residual hp ht hl, ← t.left_angle]
  exact mul_le_of_le_one_left (sin_pos_of_mem_Ioo (hp.tight_angles ht).1).le
    (abs_le.mp (hp.z_bound _)).2

theorem left_decrease_mem (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    t.l ∈ Ioo 0 (π / 2) := by
  have hd : t.l ∈ Ioo 0 π :=
    ⟨hl.trans_eq (t.left_turn_eq ht hl),
      (lt_add_of_pos_left _ (t.angles hp).1).trans (t.left_angle_lt_pi hp ht)⟩
  have hs := TightLeft.decrease_le_sines (t.sines hp).1 (abs_le.mp t.abs_z_lt.le).1
    (t.left_label_bound hp ht hl)
  exact ⟨hd.1, TightLeft.decrease_lt_pi_div_two hd
    (hs.trans (TightLeft.sines_le_two_cos_half t.i hd))⟩

variable {v Y n : ℝ}

theorem tight_left_start (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left)
    (hzero : (∑ f, (P f).w * P.b v f) = 0)
    (ha : n = SaturatedTrials.Q v (P.φ t.left.castSucc) * sin (P.A t.left) +
      (P.suffixP v t.left.castSucc + P.z t.left.castSucc * Y) * cos (P.A t.left)) :
    n * sin (t.i + t.l) = SaturatedTrials.Q v (t.φ - t.l) +
      ((1 + Y) * t.l - t.Li v Y) * cos (t.i + t.l) := by
  rw [← t.left_angle, ← t.left_direction hp.toFeasible ht hl]
  exact TightLeft.start_equation (q := t.Q v) (p := t.suffixP v) (t.left_residual hp ht hl)
    (hp.suffix_recurrence hzero t.left) ha

theorem resolve_Q (hi : n = t.Q v * sin t.i + t.Z v Y * cos t.i) :
    t.Q v = n * sin t.i + t.Li v Y * cos t.i := by
  rw [hi, Li]
  linear_combination -t.Q v * sin_sq_add_cos_sq t.i

theorem resolve_height_i (v : ℝ) :
    t.ν v = t.H v t.i * cos t.i - t.H' v t.i * sin t.i ∧
    t.β v = t.H v t.i * sin t.i + t.H' v t.i * cos t.i := by
  unfold H H'
  constructor
  · linear_combination -t.ν v * sin_sq_add_cos_sq t.i
  · linear_combination -t.β v * sin_sq_add_cos_sq t.i

theorem tight_left_identities (hp : P.Strict) (ht : P.Tight t.left) (hl : 0 < P.p t.left)
    (ha : n * sin (t.i + t.l) = SaturatedTrials.Q v (t.φ - t.l) +
      ((1 + Y) * t.l - t.Li v Y) * cos (t.i + t.l))
    (hi : n = t.Q v * sin t.i + t.Z v Y * cos t.i)
    (hY : n + t.H v t.i = 1 + Y) :
    t.Li v Y + t.H' v t.i = (1 + Y) * TightLeft.u t.i t.l ∧
    t.Q v + t.β v = (1 + Y) * (sin t.i + TightLeft.u t.i t.l * cos t.i) := by
  have hd := t.left_decrease_mem hp ht hl
  have hs := sin_pos_of_pos_of_lt_pi hd.1 (hd.2.trans (half_lt_self pi_pos))
  have hq : SaturatedTrials.Q v (t.φ - t.l) = t.Q v * cos t.l - t.ν v * sin t.l := by
    unfold Q ν SaturatedTrials.Q
    rw [sin_sub, mul_sub, mul_assoc, mul_assoc]
  rw [hq] at ha
  obtain ⟨hν, hβ⟩ := t.resolve_height_i v
  exact TightLeft.identities (t.sines hp).1 hs ha (t.resolve_Q hi) hν hβ hY

end Pattern.FreeTrial

end

end DelaunayDirect.SaturatedTrials
