import DelaunayDirect.StripConstruction.SwitchAsymptotic

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set DirectModel

namespace SwitchRun

variable {n : ℕ} (w : SwitchRun n) (e : ActiveEdge)

def side (i : Fin n) : ℝ := w.radius e i.castSucc * (w.q i).s

theorem side_pos (i : Fin n) : 0 < w.side e i :=
  mul_pos (w.radius_pos e _) (w.q i).s_pos

theorem side_eq_dist_div (i : Fin n) :
    w.side e i = dist (w.state e i.succ).B (w.state e i.castSucc).B / e.D := by
  rw [w.state_succ, SwitchState.moving_length, mul_div_right_comm]
  rfl

end SwitchRun

namespace SwitchSchedule

variable {b : ℝ} {n : ℕ}

def logSlope (b : ℝ) : ℝ := 1 / sin (R_b b / 2)

theorem logSlope_pos (hb : 0 < b) (h1 : b ≤ 1) : 0 < logSlope b :=
  one_div_pos.mpr (sin_half_R_pos hb h1)

theorem log_sin_bound (hb : 0 < b) (h1 : b ≤ 1) {x y : ℝ}
    (hx : x ∈ angleRange b) (hy : y ∈ angleRange b) :
    |log (sin y) - log (sin x)| ≤ logSlope b * |y - x| := by
  have hs := sin_half_R_pos hb h1
  have hd (z : ℝ) (hz : z ∈ angleRange b) :
      HasDerivWithinAt (fun u => log (sin u)) (cos z / sin z) (angleRange b) z :=
    ((hasDerivAt_sin z).log (hs.trans_le (sin_half_R_le hb h1 hz)).ne').hasDerivWithinAt
  have hu (z : ℝ) (hz : z ∈ angleRange b) : ‖cos z / sin z‖ ≤ logSlope b := by
    have hl := sin_half_R_le hb h1 hz
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hs.trans_le hl)]
    exact div_le_div₀ zero_le_one (abs_cos_le_one _) hs hl
  have hc : Convex ℝ (angleRange b) := convex_Icc _ _
  simpa only [Real.norm_eq_abs] using hc.norm_image_sub_le_of_norm_hasDerivWithin_le hd hu hx hy

variable (h : SwitchSchedule b n)

include h in
private theorem log_sin_shift {x : ℝ} (i : Fin n) (hx : x ∈ angleRange b)
    (hy : x + i.val * gap n ∈ angleRange b) :
    |log (sin (x + i.val * gap n)) - log (sin x)| ≤ logSlope b / (n : ℝ) ^ 4 := by
  have hz := perturbation_mem (right_mem_Icc.mpr (gap_pos h.hn).le) i
  refine (log_sin_bound h.hb h.h1 hx hy).trans ?_
  rw [add_sub_cancel_left, abs_of_nonneg hz.1, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left hz.2 (logSlope_pos h.hb h.h1).le

private theorem log_incoming_error (i : Fin n) :
    |log (sin (h.perturbed.q i).θ) - log (sin (h.tied.q i).θ)| ≤
      logSlope b / (n : ℝ) ^ 4 := by
  rw [perturbed, h.incoming, h.tied_incoming]
  apply h.log_sin_shift i
  · rw [← h.tied_incoming]
    exact (h.angles_mem _ i).1
  · exact (h.angles_mem (right_mem_Icc.mpr (gap_pos h.hn).le) i).1

private theorem log_outgoing_error (i : Fin n) :
    |log (sin ((h.perturbed.q i).θ - (h.perturbed.q i).δ)) -
      log (sin ((h.tied.q i).θ - (h.tied.q i).δ))| ≤ logSlope b / (n : ℝ) ^ 4 := by
  rw [perturbed, h.outgoing, h.tied_outgoing]
  apply h.log_sin_shift i
  · rw [← h.tied_outgoing]
    exact (h.angles_mem _ i).2
  · rw [← h.outgoing (right_mem_Icc.mpr (gap_pos h.hn).le)]
    exact (h.angles_mem _ i).2

theorem log_d_error (i : Fin n) :
    |log (h.perturbed.q i).d - log (h.tied.q i).d| ≤ 2 * logSlope b / (n : ℝ) ^ 4 := by
  rw [SwitchControl.d, SwitchControl.d,
    log_div (h.perturbed.q i).sin_out_pos.ne' (h.perturbed.q i).sin_pos.ne',
    log_div (h.tied.q i).sin_out_pos.ne' (h.tied.q i).sin_pos.ne',
    sub_sub_sub_comm, mul_div_assoc, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.log_outgoing_error i) (h.log_incoming_error i))

theorem log_s_error (i : Fin n) :
    |log (h.perturbed.q i).s - log (h.tied.q i).s| ≤ logSlope b / (n : ℝ) ^ 4 := by
  have hs := sin_pos_of_pos_of_lt_pi h.delta_pos
    ((h.tied.q i).hδθ.trans (h.tied.q i).θ_lt_pi)
  rw [SwitchControl.s, SwitchControl.s, show (h.perturbed.q i).δ = b / n from rfl,
    show (h.tied.q i).δ = b / n from rfl, log_div hs.ne' (h.perturbed.q i).sin_pos.ne',
    log_div hs.ne' (h.tied.q i).sin_pos.ne', sub_sub_sub_cancel_left, abs_sub_comm]
  exact h.log_incoming_error i

variable (e : ActiveEdge)

theorem log_radius_error (i : Fin (n + 1)) :
    |log (h.perturbed.radius e i) - log (h.tied.radius e i)| ≤
      i.val * (2 * logSlope b / (n : ℝ) ^ 4) := by
  induction i using Fin.induction with
  | zero => simp [SwitchRun.radius_zero]
  | succ i ih =>
    rw [SwitchRun.radius_succ, SwitchRun.radius_succ,
      log_mul (h.perturbed.radius_pos e _).ne' (h.perturbed.q i).d_mem.1.ne',
      log_mul (h.tied.radius_pos e _).ne' (h.tied.q i).d_mem.1.ne', add_sub_add_comm,
      Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (h.log_d_error i))

theorem log_side_error (i : Fin n) :
    |log (h.perturbed.side e i) - log (h.tied.side e i)| ≤
      i.succ.val * (2 * logSlope b / (n : ℝ) ^ 4) := by
  rw [SwitchRun.side, SwitchRun.side,
    log_mul (h.perturbed.radius_pos e _).ne' (h.perturbed.q i).s_pos.ne',
    log_mul (h.tied.radius_pos e _).ne' (h.tied.q i).s_pos.ne', add_sub_add_comm,
    Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  refine (abs_add_le _ _).trans (add_le_add (h.log_radius_error e i.castSucc)
    ((h.log_s_error i).trans ?_))
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (logSlope_pos h.hb h.h1).le
    (by norm_num)) (by positivity)

include h in
private theorem log_total_le_one : 2 * logSlope b / (n : ℝ) ^ 3 ≤ 1 := by
  have hN := h.n_pos
  have hr := (R_b_le_one_turn h.hb h.h1).trans_lt R_one_lt_one_fifth
  have hn : 4 ≤ (n : ℝ) := by
    suffices 4 ≤ n by exact_mod_cast this
    by_contra! hlt
    have hl : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    have hi := one_div_le_one_div_of_le (pow_pos hN 2) (pow_le_pow_left₀ hN.le hl 2)
    linarith [h.small]
  have hR := half_pos (return_angles h.hb h.h1).1
  have hsin : R_b b / 2 ≤ 2 * sin (R_b b / 2) := by
    linarith [sin_ge_sub_cube hR.le, pow_le_of_le_one hR.le (by linarith) (by decide : 3 ≠ 0)]
  have hlow := (div_le_iff₀ (pow_pos hN 2)).mp (h.small.trans hsin)
  have hs := sin_half_R_pos h.hb h.h1
  rw [logSlope, mul_one_div, div_div, div_le_one (by positivity)]
  linarith only [mul_le_mul hlow hn (by norm_num) (by positivity)]

include h in
private theorem relative_error {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (i : Fin (n + 1))
    (hl : |log x - log y| ≤ i.val * (2 * logSlope b / (n : ℝ) ^ 4)) :
    |x / y - 1| ≤ 4 * logSlope b / (n : ℝ) ^ 3 := by
  have hN := h.n_pos
  have hc := logSlope_pos h.hb h.h1
  have hlog : |log (x / y)| ≤ 2 * logSlope b / (n : ℝ) ^ 3 := by
    rw [log_div hx.ne' hy.ne']
    calc
      _ ≤ (n : ℝ) * (2 * logSlope b / (n : ℝ) ^ 4) :=
        hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
          (by positivity))
      _ = _ := by field_simp
  have he := abs_exp_sub_one_le (hlog.trans h.log_total_le_one)
  rw [exp_log (div_pos hx hy)] at he
  refine he.trans ((mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_)
  ring

theorem radius_relative_error (i : Fin (n + 1)) :
    |h.perturbed.radius e i / h.tied.radius e i - 1| ≤ 4 * logSlope b / (n : ℝ) ^ 3 :=
  h.relative_error (h.perturbed.radius_pos e i) (h.tied.radius_pos e i) i (h.log_radius_error e i)

theorem side_relative_error (i : Fin n) :
    |h.perturbed.side e i / h.tied.side e i - 1| ≤ 4 * logSlope b / (n : ℝ) ^ 3 :=
  h.relative_error (h.perturbed.side_pos e i) (h.tied.side_pos e i) i.succ (h.log_side_error e i)

private theorem absolute_error {x y c : ℝ} (hy : 0 < y) (hc : |x / y - 1| ≤ c) :
    |x - y| ≤ c * y := by
  rwa [div_sub_one hy.ne', abs_div, abs_of_pos hy, div_le_iff₀ hy] at hc

theorem ratio_error :
    |h.perturbed.ratio e - h.tied.ratio e| ≤ 4 * logSlope b / (n : ℝ) ^ 3 := by
  have hc := logSlope_pos h.hb h.h1
  exact (absolute_error (h.tied.radius_pos e _) (h.radius_relative_error e (Fin.last n))).trans
    (mul_le_of_le_one_right (by positivity) (h.tied.radius_le_one e _))

theorem side_le {η : ℝ} (hη : η ∈ Icc 0 (gap n)) (i : Fin n) :
    (h.run hη).side e i ≤ logSlope b / n := by
  refine (mul_le_of_le_one_left ((h.run hη).q i).s_pos.le
    ((h.run hη).radius_le_one e i.castSucc)).trans ?_
  rw [SwitchControl.s, h.delta, logSlope, div_right_comm 1]
  exact div_le_div₀ (by positivity)
    ((sin_le h.delta_pos.le).trans (div_le_div_of_nonneg_right h.h1 h.n_pos.le))
    (sin_half_R_pos h.hb h.h1) (sin_half_R_le h.hb h.h1 (h.angles_mem hη i).1)

theorem length_error :
    |h.perturbed.length e / e.D - h.tied.length e / e.D| ≤
      4 * logSlope b ^ 2 / (n : ℝ) ^ 3 := by
  have hs (w : SwitchRun n) : w.length e / e.D = ∑ i, w.side e i := w.length_normalized e
  have hc := logSlope_pos h.hb h.h1
  have hN := h.n_pos
  rw [hs, hs, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, 4 * logSlope b / (n : ℝ) ^ 3 * (logSlope b / n) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (absolute_error (h.tied.side_pos e i) (h.side_relative_error e i)).trans
        (mul_le_mul_of_nonneg_left (h.side_le e _ i) (by positivity))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

def perturbationConst (b : ℝ) : ℝ := 4 * logSlope b ^ 2 + 4 * logSlope b

theorem surplus_error :
    |h.perturbed.surplus e - h.tied.surplus e| ≤ perturbationConst b / (n : ℝ) ^ 3 := by
  rw [SwitchRun.surplus, SwitchRun.surplus, sub_sub_sub_comm, add_sub_add_comm,
    sub_self, zero_add, perturbationConst, add_div]
  exact (abs_sub _ _).trans (add_le_add (h.length_error e) (h.ratio_error e))

end SwitchSchedule
end DelaunayDirect.StripConstruction
