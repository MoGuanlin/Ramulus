import DelaunayDirect.EndRegions.FrozenInterval
import DelaunayDirect.EndRegions.FrozenSlopes

noncomputable section
namespace DelaunayDirect.EndRegions
open DirectModel Real Set

variable {M : MatchingRootBounds} {P : ProfileBounds M} {s v p t φ z : ℝ}

def frozenPath (P : ProfileBounds M) (s v p t : ℝ) :=
  P_pi2 + (v - 2 * t) - (v - p) - M.C_circ * sin (v - 2 * t) +
    2 * sin t * w P (v - t) (secantLabel p t) s

lemma frozenPath_eq (P : ProfileBounds M) (s v p : ℝ) :
    frozenPath P s v p = fun t => frozenSupport P s (v - 2 * t) v (v - p) := by
  funext t
  simp only [frozenSupport, show (v - 2 * t + v) / 2 = v - t by ring,
    show (v - (v - 2 * t)) / 2 = t by ring, show v - p - (v - t) = t - p by ring]
  rfl

def frozenPathSlope (P : ProfileBounds M) (s v p t : ℝ) :=
  let z := secantLabel p t
  (-2) + 2 * M.C_circ * cos (v - 2 * t) + 2 * cos t * w P (v - t) z s +
    2 * sin t * (-wφ P (v - t) z s + wz P (v - t) z s * secantLabel' p t)

lemma frozenPath_deriv (h : InFrozenCore P (v - t) (secantLabel p t) s) (ht : sin t ≠ 0) :
    HasDerivAt (frozenPath P s v p) (frozenPathSlope P s v p t) t := by
  have du := ((hasDerivAt_id' t).const_mul 2).const_sub v
  have dw := h.w_along ((hasDerivAt_id' t).const_sub v) (secantLabel_deriv p ht)
  have db := ((du.const_add P_pi2).sub_const (v - p)).fun_sub (du.sin.const_mul M.C_circ)
  refine (db.fun_add (((hasDerivAt_sin t).const_mul 2).fun_mul dw)).congr_deriv ?_
  unfold frozenPathSlope
  ring

theorem frozenPath_second (h : InFrozenCore P (v - t) (secantLabel p t) s) (ht : sin t ≠ 0) :
    sin t * deriv (deriv (frozenPath P s v p)) t / 2 =
      frozenBend P (v - t) (secantLabel p t) s t := by
  have dφ := (hasDerivAt_id' t).const_sub v
  have dz := secantLabel_deriv p ht
  have du := ((hasDerivAt_id' t).const_mul 2).const_sub v
  have db := (du.cos.const_mul (2 * M.C_circ)).const_add (-2)
  have dw := h.w_along dφ dz
  have ddw := (h.wφ_along dφ dz).neg.fun_add
    ((h.wz_along dφ dz).fun_mul (secantLabel_second p ht))
  have dd := (db.fun_add (((hasDerivAt_cos t).const_mul 2).fun_mul dw)).fun_add
    (((hasDerivAt_sin t).const_mul 2).fun_mul ddw)
  have hd : HasDerivAt (deriv (frozenPath P s v p))
      (2 * frozenBend P (v - t) (secantLabel p t) s t / sin t) t := by
    refine (dd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.neg_apply, frozenBend, secantLabel', show v - t - t = v - 2 * t by ring]
      field_simp
      ring
    filter_upwards [h.eventually dφ dz, continuous_sin.continuousAt.eventually_ne ht]
      with x hx hs using (frozenPath_deriv hx hs).deriv
  rw [hd.deriv]
  field_simp

theorem IsDelayedWinner.frozenPath_strictConvexOn (h : IsDelayedWinner P φ z t s)
    (cert : EndRegionBounds M P) :
    StrictConvexOn ℝ (Icc (e (t - z * sin t)) t) (frozenPath P s (φ + t) (t - z * sin t)) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Icc _ _) ?_ ?_
  · intro x hx
    obtain ⟨hy, _, box⟩ := h.secant_box cert hx
    have hs := sin_pos_on_cap (Ioc_subset_Ioc_right h.hs.2 hy)
    exact (frozenPath_deriv (box.core P) hs.ne').continuousAt.continuousWithinAt
  intro x hx
  obtain ⟨hy, _, box⟩ := h.secant_box cert hx
  have hs := sin_pos_on_cap (Ioc_subset_Ioc_right h.hs.2 hy)
  have hb := (cert.bends box (Ioc_subset_Icc_self hy)).2
  rw [← frozenPath_second (box.core P) hs.ne'] at hb
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp hb) hs.le

end DelaunayDirect.EndRegions
