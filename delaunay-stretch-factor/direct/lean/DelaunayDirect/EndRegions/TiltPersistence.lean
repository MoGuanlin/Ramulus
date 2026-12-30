import DelaunayDirect.EndRegions.EndReflection
import DelaunayDirect.EndRegions.StoppingComparison

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Filter Real Set Topology

variable {M : MatchingRootBounds} {P : ProfileBounds M} {s : PhysState} {θ : ℝ}

lemma IsClosedState.height_mul_cos_lt_one (hs : IsClosedState s) (hθ : θ ∈ Ioo 0 π) :
    s.h * cos θ < 1 := by
  have h : |cos θ| < 1 := by
    apply abs_lt.mpr
    constructor
    · simpa only [cos_pi] using cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
    · simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
  apply lt_of_le_of_lt (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hs.height)).trans_lt h

namespace EndRegionBounds
variable (cert : EndRegionBounds M P)
include cert

theorem tiltObjective_deriv_u (hs : IsClosedState s) (ht : s.t ∈ Ioo 0 (T M)) :
    HasDerivAt (tiltObjective P s) (M.C_circ * (1 - s.h * cos (s.φ - s.t))) (s.φ - s.t) := by
  have hc := lowerAngle_mem_cap (Ioo_subset_Ioc_self ht)
  have hz := (label_div_sin_mem_iff (sin_pos_on_cap hc)).mpr hs.hd
  let u := s.φ - s.t
  have hd := ((((hasDerivAt_id' u).const_sub s.φ).sub_const s.t).sin.const_mul M.C_circ).const_sub
    (P_pi2 - s.t - s.e / sin s.t * sin s.t)
  refine ((hd.fun_sub ((hasDerivAt_sin u).const_mul (M.C_circ * s.h))).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · dsimp [u]
    rw [sub_sub_cancel, sub_self, cos_zero]
    ring
  · have hx : ∀ᶠ x in 𝓝 u, s.φ - x ∈ Ioo 0 (T M) :=
      (continuousAt_const.sub continuousAt_id).eventually
        (isOpen_Ioo.mem_nhds (by simpa [u] using ht))
    filter_upwards [hx] with x h
    have hp : s.φ - x ∈ Icc 0 π :=
      ⟨h.1.le, h.2.le.trans ((cuts M).2.1.trans (cuts M).2.2).le⟩
    rw [tiltObjective, K₀, convertReward, cert.W_left hp hz hc h.2.le, mul_zero, add_zero]

theorem minimizing_tilt_lt_u (hs : IsClosedState s) (ht : s.t ∈ Ioo 0 (T M))
    (hθ : θ ∈ tiltInterval s) (he : tiltObjective P s θ = Kminus P s) (hp : 0 < θ) :
    θ < s.φ - s.t := by
  have hle := (le_max_iff.mp hθ.2).resolve_left hp.not_ge
  refine hle.lt_of_ne ?_
  rintro rfl
  have hu : s.φ - s.t ∈ Ioo 0 π := ⟨hp, by linarith only [hs.hφ.2, ht.1]⟩
  have hd := mul_pos (C_pos M) (sub_pos.mpr (hs.height_mul_cos_lt_one hu))
  have hleft : s.φ - s.t ∈ Ioc (tiltLeft s) (tiltRight s) :=
    ⟨(zero_mem_tiltInterval s).1.trans_lt hp, hθ.2⟩
  apply (neg_neg_of_pos hd).not_ge
  apply nonneg_of_left_max (cert.tiltObjective_deriv_u hs ht).neg.hasDerivWithinAt
  filter_upwards [Icc_mem_nhdsLT_of_mem hleft] with x hx
  exact neg_le_neg (he.trans_le (Kminus_le_tiltObjective P hs (Ioo_subset_Ioc_self ht) hx))

theorem minimizing_tilt_persists (hs : IsClosedState s) (ht : s.t ∈ Ioo 0 (T M))
    (hθ : θ ∈ tiltInterval s) (he : tiltObjective P s θ = Kminus P s) :
    ∀ᶠ t in 𝓝 s.t, ∀ r : PhysState, r.φ = s.φ → r.t = t → θ ∈ tiltInterval r := by
  rcases lt_trichotomy 0 θ with hp | rfl | hn
  · have hu := cert.minimizing_tilt_lt_u hs ht hθ he hp
    filter_upwards [Iio_mem_nhds (show s.t < s.φ - θ by linarith)] with t h
    intro r hφ hr
    rw [tiltInterval, tiltRight, hφ, hr]
    exact ⟨(min_le_left _ _).trans hp.le,
      le_max_of_le_right (show θ ≤ s.φ - t by linarith [mem_Iio.mp h])⟩
  · exact Eventually.of_forall (fun _ r _ _ => zero_mem_tiltInterval r)
  · have hy := (tiltObjective_reflectY P hs (Ioo_subset_Ioc_self ht) hθ).trans
      (he.trans (Kminus_reflectY P hs ht.2.le).symm)
    have hu := cert.minimizing_tilt_lt_u hs.reflectY ht (neg_mem_tiltInterval_reflectY.mpr hθ)
      hy (neg_pos.mpr hn)
    dsimp only [reflectY] at hu
    filter_upwards [Iio_mem_nhds (show s.t < π - s.φ + θ by linarith)] with t h
    intro r hφ hr
    rw [tiltInterval, tiltLeft, hφ, hr]
    exact ⟨min_le_of_right_le (show s.φ + t - π ≤ θ by linarith [mem_Iio.mp h]),
      hn.le.trans (le_max_left _ _)⟩

end EndRegionBounds
end DelaunayDirect.EndRegions
