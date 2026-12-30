import DelaunayDirect.EndRegions.Saturation
import DelaunayDirect.EndRegions.TiltMinimum

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds} {r t x θ : ℝ}

namespace SignedTable

variable (P : ProfileBounds M)

def aStar (r : ℝ) := -deriv P.V_ext r / M.C_circ

def H (r t : ℝ) := cos (r + t) + 2 * sin t * aStar P r

def k (r t : ℝ) :=
  P_pi2 - t + sin t - M.C_circ * sin (r + t) + 2 * sin t * P.V_ext r

def positive (r t : ℝ) : PhysState := ⟨r, t, sin t, H P r t⟩

lemma mul_H (r t : ℝ) :
    M.C_circ * H P r t = M.C_circ * cos (r + t) - 2 * sin t * deriv P.V_ext r := by
  rw [H, aStar, mul_add, mul_left_comm M.C_circ (2 * sin t),
    mul_div_cancel₀ _ (C_pos M).ne', mul_neg, sub_eq_add_neg]

lemma height_iff (ht : t ∈ Ioo 0 π) :
    H P r t ∈ Ioo (cos (r + t)) (cos (r - t)) ↔ aStar P r ∈ Ioo 0 (sin r) := by
  have hs := mul_pos zero_lt_two (sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  have he : cos (r - t) = cos (r + t) + 2 * sin t * sin r := by
    rw [cos_sub, cos_add]
    ring
  rw [mem_Ioo, H, he, lt_add_iff_pos_right, mul_pos_iff_of_pos_left hs,
    add_lt_add_iff_left, mul_lt_mul_iff_right₀ hs, mem_Ioo]

end SignedTable

open SignedTable

namespace EndRegionBounds

variable {P : ProfileBounds M} (cert : EndRegionBounds M P)
include cert

lemma x_star_bounds : M.x_star ∈ Ioo 1.28688 1.28690 := by
  obtain ⟨_, _, contact, _⟩ := cert.closed_strip
  exact contact.interior.2.1

lemma x_star_regular : M.x_star ∈ Ioo (T M) P.R_zero :=
  ⟨by linarith [M.hr0_bounds, cert.x_star_bounds.1],
    by linarith [P.hR_bounds, cert.x_star_bounds.2]⟩

lemma arm_regular (hr : r ∈ Icc (T M) M.x_star) : r ∈ Icc (T M) P.R_zero :=
  ⟨hr.1, hr.2.trans cert.x_star_regular.2.le⟩

lemma arm_deriv_neg (hr : r ∈ Icc (T M) M.x_star) : deriv P.V_ext r < 0 :=
  ((deriv_V_strictMono P) (mem_ext P (cert.arm_regular hr))
    (mem_ext P ⟨(T_lt_R P).le, le_rfl⟩) (hr.2.trans_lt cert.x_star_regular.2)).trans_eq P.hR_deriv

lemma aStar_mem (hr : r ∈ Icc (T M) M.x_star) : aStar P r ∈ Ioo 0 (sin r) := by
  have hs : 7 / 10 < sin r := by
    refine M.ha0_root.1.trans_le ?_
    rw [← sin_T M]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos, M.hr0_bounds])
      (by linarith [hr.2, cert.x_star_bounds.2, pi_gt_three]) hr.1
  refine ⟨div_pos (neg_pos.mpr (cert.arm_deriv_neg hr)) (C_pos M), (div_lt_iff₀ (C_pos M)).mpr ?_⟩
  have hd := (abs_lt.mp (P.hV_ext_deriv_bound r (mem_ext P (cert.arm_regular hr)))).1
  linarith only [hd, mul_lt_mul_of_pos_right hs (C_pos M), (C_bounds M).1]

theorem positive_saturated (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioo 0 π) :
    (positive P r t).IsSaturated := by
  have hw := (height_iff P ht).mpr (cert.aStar_mem hr)
  have he := abs_of_pos (sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  exact ⟨⟨by change 0 < r; linarith [hr.1, M.hr0_bounds],
    by change r < π; linarith [hr.2, cert.x_star_bounds.2, pi_gt_three],
    ht.1, ht.2, he.le, hw⟩, he⟩

lemma positive_closed (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M)) :
    IsClosedState (positive P r t) := by
  have ht' : t ∈ Ioo 0 π := ⟨ht.1, ht.2.trans_lt ((cuts M).2.1.trans (cuts M).2.2)⟩
  exact .of_physical (.inr (.inr (cert.positive_saturated hr ht').1))

lemma K₀_one (hx : x ∈ Icc 0 π) (ht : t ∈ Ioc 0 bCap) :
    K₀ P x 1 t = P_pi2 - t + sin t - M.C_circ * sin (x + t) + 2 * sin t * B P x := by
  rw [K₀, cert.W_one hx ht, convertReward, G, G_of, sin_sub, sin_add]
  ring

theorem positive_zero_tilt (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M)) :
    tiltObjective P (positive P r t) 0 = k P r t := by
  have hc := lowerAngle_mem_cap ht
  have hx : r ∈ Icc 0 π := (cert.positive_closed hr ht).hφ
  rw [tiltObjective_zero]
  change K₀ P r (sin t / sin t) t = _
  rw [div_self (sin_pos_on_cap hc).ne', cert.K₀_one hx hc, B_regular P (cert.arm_regular hr), k]

theorem positive_tilt_excess (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M))
    (hθ : θ ∈ tiltInterval (positive P r t)) :
    tiltObjective P (positive P r t) θ - k P r t =
      M.C_circ * sin (r + t) * (1 - cos θ) +
        2 * sin t * (B P (r - θ) - P.V_ext r + deriv P.V_ext r * sin θ) := by
  have hc := lowerAngle_mem_cap ht
  have hx : r - θ ∈ Icc 0 π := (cert.positive_closed hr ht).tilt_phi_mem hθ
  simp only [tiltObjective, positive, div_self (sin_pos_on_cap hc).ne']
  rw [cert.K₀_one hx hc, mul_H, k, show r - θ + t = r + t - θ by ring, sin_sub]
  ring

end EndRegionBounds
end DelaunayDirect.EndRegions
