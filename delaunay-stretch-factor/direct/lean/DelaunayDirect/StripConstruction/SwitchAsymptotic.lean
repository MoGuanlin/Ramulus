import DelaunayDirect.StripConstruction.SwitchReturnBound
import DelaunayDirect.StripConstruction.SwitchTelescope

noncomputable section
namespace DelaunayDirect.StripConstruction.SwitchSchedule

open Real Set Filter Topology Asymptotics DirectModel

variable {b : ℝ} {n : ℕ}

def surplusCoeff (b : ℝ) : ℝ :=
  (cos (T_b b) + cos (R_b b) - b ^ 3 / 6) / sin (T_b b)

theorem surplusCoeff_pos (hb : 0 < b) (h1 : b ≤ 1) : 0 < surplusCoeff b := by
  have hr := (R_b_le_one_turn hb h1).trans_lt R_one_lt_one_fifth
  have hc := cos_lt_cos_of_nonneg_of_le_pi (return_angles hb h1).1.le
    (by linarith [pi_gt_three]) hr
  have htest : 1 / 6 < cos (1 / 5) := by
    linarith [one_sub_sq_div_two_le_cos (x := 1 / 5)]
  apply div_pos _ (sin_T_pos hb h1)
  linarith [cos_T_pos hb h1, pow_le_pow_left₀ hb.le h1 3]

theorem sin_half_R_pos (hb : 0 < b) (h1 : b ≤ 1) : 0 < sin (R_b b / 2) := by
  obtain ⟨hr, hrt, ht, _⟩ := return_angles hb h1
  exact sin_pos_of_pos_of_lt_pi (half_pos hr) (by linarith)

theorem sin_half_R_le (hb : 0 < b) (h1 : b ≤ 1) {x : ℝ} (hx : x ∈ angleRange b) :
    sin (R_b b / 2) ≤ sin x := by
  obtain ⟨hr, _, ht, _⟩ := return_angles hb h1
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hx.2.trans ht.le) hx.1

private theorem mesh_error (hb : 0 < b) (h1 : b ≤ 1) {N : ℝ} (hN : 0 < N) :
    N * sin (b / N) - (b - b ^ 3 / 6 * (1 / N ^ 2)) ∈ Icc 0 ((1 / N ^ 2) ^ 2 / 120) := by
  have hδ := (div_pos hb hN).le
  have h₃ : N * (b / N - (b / N) ^ 3 / 6) = b - b ^ 3 / 6 * (1 / N ^ 2) := by
    field_simp
  have h₅ : N * ((b / N) ^ 5 / 120) ≤ (1 / N ^ 2) ^ 2 / 120 := by
    field_simp
    simpa using pow_le_pow_left₀ hb.le h1 5
  have hlo := mul_le_mul_of_nonneg_left (sin_ge_sub_cube hδ) hN.le
  have hhi := mul_le_mul_of_nonneg_left (sin_le_sub_cube_add_pow_five hδ) hN.le
  rw [h₃] at hlo
  rw [mul_add, h₃] at hhi
  exact ⟨sub_nonneg.mpr hlo, by linarith only [hhi, h₅]⟩

private theorem shift_error (hb : 0 < b) (h1 : b ≤ 1) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |b - sin (T_b b - u) - sin (R_b b - u) - (cos (T_b b) + cos (R_b b)) * u| ≤
      u ^ 2 / 2 := by
  let c := cos (T_b b) + cos (R_b b)
  have he : b - sin (T_b b - u) - sin (R_b b - u) - c * u =
      b * (1 - cos u) - c * (u - sin u) := by
    rw [sin_sub, sin_sub]
    unfold c
    linear_combination -cos u * (return_angles hb h1).2.2.2
  have hc : c ≤ 2 := by unfold c; linarith [cos_le_one (T_b b), cos_le_one (R_b b)]
  have hcos := sub_nonneg.mpr (cos_le_one u)
  have hsin := sub_nonneg.mpr (sin_le hu)
  rw [he, abs_le]
  constructor
  · linarith only [mul_nonneg hb.le hcos, mul_le_mul_of_nonneg_right hc hsin,
      sin_ge_sub_cube hu, pow_le_pow_of_le_one hu hu1 (by decide : 2 ≤ 3), sq_nonneg u]
  · linarith only [mul_le_of_le_one_left hcos h1, one_sub_sq_div_two_le_cos (x := u),
      mul_nonneg (show 0 ≤ c from (return_cos_sum_pos hb h1).le) hsin]

def tiedNumerator (b : ℝ) (n : ℕ) : ℝ :=
  n * sin (b / n) - sin (T_b b - 1 / (n : ℝ) ^ 2) - sin (R_b b - 1 / (n : ℝ) ^ 2)

variable (h : SwitchSchedule b n)

include h in
theorem tiedNumerator_error :
    |tiedNumerator b n - (cos (T_b b) + cos (R_b b) - b ^ 3 / 6) * (1 / (n : ℝ) ^ 2)| ≤
      (1 / (n : ℝ) ^ 2) ^ 2 := by
  have hN := h.n_pos
  have hu : 1 / (n : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by exact_mod_cast h.hn))
  have hm := mesh_error h.hb h.h1 hN
  have hs := abs_le.mp (shift_error h.hb h.h1 (by positivity) hu)
  unfold tiedNumerator
  rw [abs_le]
  constructor <;> linarith only [hm.1, hm.2, hs.1, hs.2, sq_nonneg (1 / (n : ℝ) ^ 2)]

private theorem quotient_error {N a t s m u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hm : 0 < m) (hms : m ≤ s) (ht : |t - s| ≤ u) (hN : |N - a * t * u| ≤ u ^ 2) :
    |N / s - a * u| ≤ (1 + a) * u ^ 2 / m := by
  have hs := hm.trans_le hms
  rw [div_sub' hs.ne', abs_div, abs_of_pos hs]
  refine div_le_div₀ (by positivity) ?_ hm hms
  refine (abs_sub_le _ (a * t * u) _).trans ?_
  rw [show a * t * u - s * (a * u) = a * u * (t - s) by ring, abs_mul,
    abs_of_nonneg (mul_nonneg ha hu), add_mul, one_mul]
  exact add_le_add hN ((mul_le_mul_of_nonneg_left ht (mul_nonneg ha hu)).trans_eq (by ring))

include h in
theorem sin_initial_lower : sin (R_b b / 2) ≤ sin (T_b b - 1 / (n : ℝ) ^ 2) := by
  have hx := h.angle_mem (Nat.zero_le n) (left_mem_Icc.mpr (by positivity))
  rw [add_zero, baseAngle_zero] at hx
  exact sin_half_R_le h.hb h.h1 hx

def tiedSurplusFormula (b : ℝ) (n : ℕ) : ℝ :=
  tiedNumerator b n / sin (T_b b - 1 / (n : ℝ) ^ 2)

theorem tied_surplus_eq (e : ActiveEdge) : h.tied.surplus e = tiedSurplusFormula b n :=
  h.tied_surplus e

def surplusErrorConst (b : ℝ) : ℝ := (1 + surplusCoeff b) / sin (R_b b / 2)

theorem surplusErrorConst_pos (hb : 0 < b) (h1 : b ≤ 1) : 0 < surplusErrorConst b :=
  div_pos (add_pos one_pos (surplusCoeff_pos hb h1)) (sin_half_R_pos hb h1)

include h in
theorem tiedSurplusFormula_error :
    |tiedSurplusFormula b n - surplusCoeff b / (n : ℝ) ^ 2| ≤
      surplusErrorConst b / (n : ℝ) ^ 4 := by
  let u := 1 / (n : ℝ) ^ 2
  have hu : 0 ≤ u := by unfold u; positivity
  have ht : |sin (T_b b) - sin (T_b b - u)| ≤ u := by
    simpa only [sub_sub_cancel, abs_of_nonneg hu] using abs_sin_sub_sin_le (T_b b) (T_b b - u)
  have hN : |tiedNumerator b n - surplusCoeff b * sin (T_b b) * u| ≤ u ^ 2 := by
    rw [surplusCoeff, div_mul_cancel₀ _ (sin_T_pos h.hb h.h1).ne']
    exact h.tiedNumerator_error
  calc
    _ = |tiedNumerator b n / sin (T_b b - u) - surplusCoeff b * u| := by
      rw [tiedSurplusFormula, show surplusCoeff b * u = surplusCoeff b / (n : ℝ) ^ 2 from
        mul_one_div _ _]
    _ ≤ (1 + surplusCoeff b) * u ^ 2 / sin (R_b b / 2) :=
      quotient_error (surplusCoeff_pos h.hb h.h1).le hu (sin_half_R_pos h.hb h.h1)
        h.sin_initial_lower ht hN
    _ = _ := by unfold surplusErrorConst u; ring

theorem tied_surplus_error (e : ActiveEdge) :
    |h.tied.surplus e - surplusCoeff b / (n : ℝ) ^ 2| ≤ surplusErrorConst b / (n : ℝ) ^ 4 := by
  rw [h.tied_surplus_eq]
  exact h.tiedSurplusFormula_error

theorem tied_surplus_isBigO (hb : 0 < b) (h1 : b ≤ 1) :
    (fun n : ℕ => tiedSurplusFormula b n -
      (cos (T_b b) + cos (R_b b) - b ^ 3 / 6) / ((n : ℝ) ^ 2 * sin (T_b b))) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 4) := by
  refine IsBigO.of_bound (surplusErrorConst b) ?_
  filter_upwards [eventually_valid hb h1] with n h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) ^ 4),
    mul_one_div, mul_comm ((n : ℝ) ^ 2), ← div_div]
  exact h.tiedSurplusFormula_error

theorem tied_surplus_lower (hsmall : surplusErrorConst b / (n : ℝ) ^ 2 < surplusCoeff b / 2)
    (e : ActiveEdge) : surplusCoeff b / (2 * (n : ℝ) ^ 2) < h.tied.surplus e := by
  have he := div_lt_div_of_pos_right hsmall (pow_pos h.n_pos 2)
  rw [div_div, ← pow_add, div_right_comm] at he
  rw [← div_div, div_right_comm]
  linarith only [he, (abs_sub_le_iff.mp (h.tied_surplus_error e)).2]

theorem eventually_tied_surplus_lower (hb : 0 < b) (h1 : b ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ h : SwitchSchedule b n,
      0 < surplusCoeff b / (2 * (n : ℝ) ^ 2) ∧
      ∀ e : ActiveEdge, surplusCoeff b / (2 * (n : ℝ) ^ 2) < h.tied.surplus e := by
  have hp := surplusCoeff_pos hb h1
  have hN : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_valid hb h1,
    (hN.const_div_atTop (surplusErrorConst b)).eventually_lt_const (half_pos hp)] with n h hsmall
  have hn := h.n_pos
  exact ⟨h, by positivity, h.tied_surplus_lower hsmall⟩

end DelaunayDirect.StripConstruction.SwitchSchedule
