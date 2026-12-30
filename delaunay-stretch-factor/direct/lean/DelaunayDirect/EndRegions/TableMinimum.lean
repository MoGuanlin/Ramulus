import DelaunayDirect.EndRegions.EndPrice
import DelaunayDirect.EndRegions.SineError
import DelaunayDirect.EndRegions.TableTangent

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set SignedTable

variable {M : MatchingRootBounds} {r t θ : ℝ}

lemma tangent_sine_remainder {v d b : ℝ} (hθ : |θ| ≤ π) (htan : v - d * θ ≤ b) :
    -(|d| * P_pi2 * (1 - cos θ)) ≤ b - v + d * sin θ := by
  have he := mul_le_mul_of_nonneg_left (abs_sub_sin_le_mul_one_sub_cos hθ) (abs_nonneg d)
  rw [← abs_mul, ← mul_assoc] at he
  linarith only [htan, (le_abs_self _).trans he]

lemma sin_lower_le_a0 (ht : t ∈ Ioc 0 (T M)) : sin t ≤ M.a0 := by
  rw [← sin_T M]
  exact sin_le_sin_of_le_of_le_pi_div_two ((neg_nonpos.mpr pi_div_two_pos.le).trans ht.1.le)
    ((T_bounds M).2.trans bCap_lt_half_pi).le ht.2

lemma tilt_slope_cap (M : MatchingRootBounds) : 2 * M.a0 * (22 / 100) * P_pi2 < 0.59 := by
  calc
    _ ≤ 2 * (75 / 100) * (22 / 100) * P_pi2 := by
      have hp : 0 < P_pi2 := pi_div_two_pos
      gcongr
      exact M.ha0_root.2.1.le
    _ < _ := by unfold P_pi2; linarith only [pi_lt_d4]

namespace EndRegionBounds

variable {P : ProfileBounds M} (cert : EndRegionBounds M P)
include cert

theorem positive_tilt_excess_lower (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M))
    (hθ : θ ∈ tiltInterval (positive P r t)) :
    (M.C_circ * sin (r + t) - 2 * sin t * |deriv P.V_ext r| * P_pi2) * (1 - cos θ) ≤
      tiltObjective P (positive P r t) θ - k P r t := by
  have ha := (cert.positive_closed hr ht).abs_tilt_le_pi hθ
  have he := tangent_sine_remainder ha (cert.positive_shift_tangent hr ht hθ)
  have hs := sin_pos_on_cap (lowerAngle_mem_cap ht)
  rw [cert.positive_tilt_excess hr ht hθ]
  linear_combination (2 * sin t) * he

lemma arm_sine_lower (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M)) :
    1.1 < M.C_circ * sin (r + t) := by
  obtain ⟨_, _, _, _, _, _, _, test, _⟩ := cert.checks
  exact test _ ⟨hr.1.trans (le_add_of_nonneg_right ht.1.le),
    add_le_add (hr.2.trans cert.x_star_bounds.2.le) ht.2⟩

lemma arm_slope_cost_lt (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M)) :
    2 * sin t * |deriv P.V_ext r| * P_pi2 < 0.59 := by
  have hd := P.hV_ext_deriv_bound r (mem_ext P (cert.arm_regular hr))
  have hs := sin_lower_le_a0 ht
  have ha := (sin_pos_on_cap (lowerAngle_mem_cap ht)).trans_le hs
  have hp : 0 < P_pi2 := pi_div_two_pos
  refine lt_of_le_of_lt ?_ (tilt_slope_cap M)
  gcongr

lemma positive_tilt_coefficient_pos (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M)) :
    0 < M.C_circ * sin (r + t) - 2 * sin t * |deriv P.V_ext r| * P_pi2 := by
  linarith only [cert.arm_sine_lower hr ht, cert.arm_slope_cost_lt hr ht]

theorem positive_tilt_excess_nonneg (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M))
    (hθ : θ ∈ tiltInterval (positive P r t)) :
    0 ≤ tiltObjective P (positive P r t) θ - k P r t :=
  (mul_nonneg (cert.positive_tilt_coefficient_pos hr ht).le
    (sub_nonneg.mpr (cos_le_one θ))).trans (cert.positive_tilt_excess_lower hr ht hθ)

theorem positive_tilt_isLeast (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M)) :
    IsLeast (tiltObjective P (positive P r t) '' tiltInterval (positive P r t)) (k P r t) := by
  refine ⟨⟨0, zero_mem_tiltInterval _, cert.positive_zero_tilt hr ht⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact sub_nonneg.mp (cert.positive_tilt_excess_nonneg hr ht hθ)

theorem Kminus_positive_eq_k (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M)) :
    Kminus P (positive P r t) = k P r t :=
  (Kminus_isLeast P (cert.positive_closed hr ht) ht).unique (cert.positive_tilt_isLeast hr ht)

theorem Kend_positive_eq_k (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M)) :
    Kend P (positive P r t) = k P r t :=
  (Kend_lower P (s := positive P r t) ht.2).trans (cert.Kminus_positive_eq_k hr ht)

end EndRegionBounds
end DelaunayDirect.EndRegions
