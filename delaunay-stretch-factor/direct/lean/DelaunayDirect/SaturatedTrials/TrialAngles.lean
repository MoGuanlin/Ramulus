import DelaunayDirect.SaturatedTrials.TrialSums

namespace DelaunayDirect.SaturatedTrials

open Real Set

theorem strictMonoOn_sin_sub_mul_cos :
    StrictMonoOn (fun t : ℝ => sin t - t * cos t) (Icc 0 π) := by
  have hd (x : ℝ) : HasDerivAt (fun t => sin t - t * cos t) (x * sin x) x := by
    convert (hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul (hasDerivAt_cos x)) using 1
    ring
  refine strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hd x).deriv]
  exact mul_pos hx.1 (sin_pos_of_mem_Ioo hx)

theorem sin_sub_mul_cos_pos {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < sin x - x * cos x := by
  simpa using strictMonoOn_sin_sub_mul_cos (left_mem_Icc.mpr pi_pos.le)
    (Ioo_subset_Icc_self hx) hx.1

theorem strictMonoOn_div_sin : StrictMonoOn (fun t : ℝ => t / sin t) (Ioo 0 π) := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 π) :
      HasDerivAt (fun t => t / sin t) ((sin x - x * cos x) / sin x ^ 2) x := by
    simpa only [one_mul] using
      (hasDerivAt_id' x).fun_div (hasDerivAt_sin x) (sin_pos_of_mem_Ioo hx).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hi := interior_subset hx
  rw [(hd x hi).deriv]
  exact div_pos (sin_sub_mul_cos_pos hi) (pow_pos (sin_pos_of_mem_Ioo hi) 2)

theorem weighted_angle_lt {x y w w' : ℝ} (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π)
    (hxy : x < y) (hw : 0 < w) (he : w * sin x = w' * sin y) : w * x < w' * y := by
  calc
    w * x = w * sin x * (x / sin x) := by
      rw [mul_assoc, mul_div_cancel₀ _ (sin_pos_of_mem_Ioo hx).ne']
    _ < w * sin x * (y / sin y) :=
      mul_lt_mul_of_pos_left (strictMonoOn_div_sin hx hy hxy) (mul_pos hw (sin_pos_of_mem_Ioo hx))
    _ = w' * y := by rw [he, mul_assoc, mul_div_cancel₀ _ (sin_pos_of_mem_Ioo hy).ne']

namespace Pattern.Strict

variable {m : ℕ} {P : Pattern m} (hp : P.Strict)
include hp

theorem trial_angle_changes (u : Fin m) :
    (P u.succ).w * (π - P.A u.succ) < (P u.castSucc).w * (π - P.B u.castSucc) ∧
    (P u.castSucc).w * P.B u.castSucc < (P u.succ).w * P.A u.succ := by
  obtain ⟨hi, hj⟩ := hp.trial_angles u
  have hwidth : (P u.castSucc).w * sin (P.B u.castSucc) =
      (P u.succ).w * sin (P.A u.succ) := (hp.trials u).width
  have hsub {x : ℝ} (hx : x ∈ Ioo 0 π) : π - x ∈ Ioo 0 π :=
    ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
  refine ⟨weighted_angle_lt (hsub hj) (hsub hi) (sub_lt_sub_left (hp.increase u) π)
    (hp.weight_pos _) ?_, weighted_angle_lt hi hj (hp.increase u) (hp.weight_pos _) hwidth⟩
  rw [sin_pi_sub, sin_pi_sub, hwidth]

theorem prefix_angle_bound (f : Fin (m + 1)) :
    (P f).w * (π - P.B f) ≤ ∑ g with g ≤ f, (P g).w * (P.A g - P.B g) := by
  induction f using Fin.induction with
  | zero =>
    rw [sum_to_eq, hp.apex_angles.1]
    simp
  | succ u ih =>
    rw [sum_to_eq]
    simp only [← Fin.le_castSucc_iff]
    refine le_trans ?_ (add_le_add_left ((hp.trial_angle_changes u).1.le.trans ih) _)
    rw [← mul_add, sub_add_sub_cancel]

theorem suffix_angle_bound (f : Fin (m + 1)) :
    (P f).w * P.A f ≤ ∑ g with f ≤ g, (P g).w * (P.A g - P.B g) := by
  induction f using Fin.reverseInduction with
  | last =>
    rw [sum_from_eq, hp.apex_angles.2,
      Finset.filter_false_of_mem (fun i _ => not_lt.mpr (Fin.le_last i)),
      Finset.sum_empty, add_zero, sub_zero]
  | cast u ih =>
    rw [sum_from_eq]
    simp only [Fin.castSucc_lt_iff_succ_le]
    refine le_trans ?_ (add_le_add_right ((hp.trial_angle_changes u).2.le.trans ih) _)
    rw [← mul_add, sub_add_cancel]

end Pattern.Strict

namespace Pattern.FreeTrial

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial)

theorem angular_bounds (hp : P.Strict) : π - t.i ≤ t.DL ∧ t.j ≤ t.DR / t.r := by
  constructor
  · rw [DL, t.sum_weight_mul, le_div_iff₀' (t.leftWeight_pos hp)]
    exact hp.prefix_angle_bound t.left
  · rw [le_div_iff₀' (t.r_pos hp), DR, t.sum_weight_mul, r, weight, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hp.suffix_angle_bound t.right) (t.leftWeight_pos hp).le

theorem M_lower (hp : P.Strict) {v : ℝ} (ht : (∑ f, (P f).w * P.b v f) = 0) (Y : ℝ) :
    π - t.i - t.z * Y * sin t.i ≤ t.M v Y := by
  rw [t.M_eq hp ht]
  exact sub_le_sub_right (t.angular_bounds hp).1 _

theorem N_lower (hp : P.Strict) (v Y : ℝ) :
    t.j + t.z * Y * sin t.j ≤ t.N v Y := by
  rw [t.N_eq hp]
  exact add_le_add_left (t.angular_bounds hp).2 _

theorem abs_z_mul_le {Y : ℝ} (hY : |Y| ≤ 1) : |t.z * Y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) t.abs_z_lt.le).trans hY

theorem M_pos (hp : P.Strict) {v : ℝ} (ht : (∑ f, (P f).w * P.b v f) = 0)
    {Y : ℝ} (hY : |Y| ≤ 1) : 0 < t.M v Y := by
  have hs : sin t.i < π - t.i := by
    rw [← sin_pi_sub t.i]
    exact sin_lt (sub_pos.mpr (hp.trial_angles t.val).1.2)
  refine lt_of_lt_of_le (sub_pos.mpr ?_) (t.M_lower hp ht Y)
  exact (mul_le_of_le_one_left (t.sines hp).1.le (abs_le.mp (t.abs_z_mul_le hY)).2).trans_lt hs

theorem N_pos (hp : P.Strict) (v : ℝ) {Y : ℝ} (hY : |Y| ≤ 1) : 0 < t.N v Y := by
  have hs : sin t.j < t.j := sin_lt (hp.trial_angles t.val).2.1
  refine lt_of_lt_of_le (neg_lt_iff_pos_add.mp ?_) (t.N_lower hp v Y)
  rw [← neg_mul]
  exact (mul_le_of_le_one_left (t.sines hp).2.le
    ((neg_le_abs _).trans (t.abs_z_mul_le hY))).trans_lt hs

end Pattern.FreeTrial

end DelaunayDirect.SaturatedTrials
