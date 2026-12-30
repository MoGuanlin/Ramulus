import DelaunayDirect.EndRegions.FrozenSlopes
import DelaunayDirect.EndRegions.FrozenBends
import DelaunayDirect.EndRegions.ImmediateSupport

noncomputable section
namespace DelaunayDirect.EndRegions
open Real Set

variable {M : MatchingRootBounds} {P : ProfileBounds M} {φ z s t y : ℝ}

lemma sin_weight_lower (hs : s ∈ Ioc 0 bCap) (hy : y ∈ Icc 0 s) :
    y / s ≤ sin y / sin s := by
  have hsπ : s ∈ Icc 0 π := ⟨hs.1.le, by linarith [hs.2, bCap_lt_half_pi, pi_pos]⟩
  have hq : y / s ∈ Icc 0 1 := ⟨div_nonneg hy.1 hs.1.le, (div_le_one hs.1).mpr hy.2⟩
  have hc := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩ hsπ
    (sub_nonneg.mpr hq.2) hq.1 (sub_add_cancel _ _)
  apply (le_div_iff₀ (sin_pos_on_cap hs)).mpr
  simpa only [smul_eq_mul, sin_zero, mul_zero, zero_add, div_mul_cancel₀ _ hs.1.ne'] using hc

lemma sin_weight_bounds (hs : s ∈ Ioc 0 bCap) (hy : y ∈ Icc 0 s) :
    0 ≤ sin (s - y) / sin s ∧ 0 ≤ sin y / sin s ∧
      1 ≤ sin (s - y) / sin s + sin y / sin s := by
  have hr : s - y ∈ Icc 0 s := ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
  have ha := sin_weight_lower hs hr
  have hb := sin_weight_lower hs hy
  refine ⟨(div_nonneg hr.1 hs.1.le).trans ha, (div_nonneg hy.1 hs.1.le).trans hb, ?_⟩
  simpa only [← add_div, sub_add_cancel, div_self hs.1.ne'] using add_le_add ha hb

theorem frozenV_interpolate (P : ProfileBounds M) (φ z y : ℝ) (hs : s ∈ Ioc 0 bCap) :
    frozenV P φ z s y + wz P φ z s =
      sin (s - y) / sin s * (frozenV P φ z s 0 + wz P φ z s) +
      sin y / sin s * (frozenV P φ z s s + wz P φ z s) := by
  have hp := sin_pos_on_cap hs
  simp only [frozenV, sub_add_cancel, cos_zero, sin_zero, mul_one, mul_zero, add_zero, sin_sub]
  field_simp
  ring

theorem InBendBox.frozenV_zero_pos (h : InBendBox φ z s) (cert : EndRegionBounds M P) :
    0 < frozenV P φ z s 0 := by
  rw [frozenV, cos_zero, sin_zero]
  linarith only [(cert.bends h (left_mem_Icc.mpr h.s_mem.1.le)).1]

namespace IsDelayedWinner
variable (h : IsDelayedWinner P φ z t s)
include h

theorem frozenSupport_eq :
    frozenSupport P s (φ - t) (φ + t) (φ + z * sin t) = K₀ P φ z t := by
  rw [frozenSupport_eval P φ z s h.ht, K₀, h.wins]

lemma wz_nonneg : 0 ≤ wz P φ z s :=
  m_nonneg P (r_mem h.hφ h.z_mem h.s_mem).2 (j_mem h.z_mem h.s_mem)

theorem abs_frozenAlpha : |2 * wz P φ z s - 1| ≤ 1 := by
  have hm : wz P φ z s ≤ 1 := h.mass_le_one
  exact abs_le.mpr ⟨by linarith [h.wz_nonneg], by linarith⟩

variable (cert : EndRegionBounds M P)
include cert

theorem frozenSupport_deriv :
    HasFaceDerivAt (frozenSupport P s) (φ - t) (φ + t) (φ + z * sin t)
      (frozenU P φ z s t) (frozenV P φ z s t) (2 * wz P φ z s - 1) :=
  ((h.bendBox cert).core P).frozenSupport_deriv h.ht

theorem frozenV_at_trial : frozenV P φ z s s = 0 := by
  simpa only [mul_zero, add_zero] using
    ((h.bendBox cert).core P).frozenV_add_trial h.z_mem (h.stationary cert)

theorem frozenV_lower (hy : y ∈ Icc 0 s) :
    sin (s - y) / sin s * frozenV P φ z s 0 ≤ frozenV P φ z s y := by
  have hi := frozenV_interpolate P φ z y h.s_mem
  rw [h.frozenV_at_trial cert] at hi
  have hw := (sin_weight_bounds h.s_mem hy).2.2
  linarith only [hi, mul_le_mul_of_nonneg_right hw h.wz_nonneg]

theorem frozenV_nonneg (hy : y ∈ Icc 0 s) : 0 ≤ frozenV P φ z s y :=
  (mul_nonneg (sin_weight_bounds h.s_mem hy).1
    ((h.bendBox cert).frozenV_zero_pos cert).le).trans (h.frozenV_lower cert hy)

theorem frozenV_pos : 0 < frozenV P φ z s t := by
  have hd : s - t ∈ Ioc 0 bCap :=
    ⟨sub_pos.mpr h.hs.1, (sub_le_self _ h.ht.1.le).trans h.hs.2⟩
  exact (mul_pos (div_pos (sin_pos_on_cap hd) (sin_pos_on_cap h.s_mem))
    ((h.bendBox cert).frozenV_zero_pos cert)).trans_le (h.frozenV_lower cert ⟨h.ht.1.le, h.hs.1.le⟩)

theorem support_of_frozenU_nonpos (hu : frozenU P φ z s t ≤ 0) : HasFaceSupport P φ z t s :=
  ⟨frozenSupport P s, _, _, _, fun _ hx _ hz _ ht => frozenSupport_le_K₀ P h.hs.2 hx hz ht,
    h.frozenSupport_eq, h.frozenSupport_deriv cert, hu, (h.frozenV_pos cert).le, h.abs_frozenAlpha⟩

end IsDelayedWinner
end DelaunayDirect.EndRegions
