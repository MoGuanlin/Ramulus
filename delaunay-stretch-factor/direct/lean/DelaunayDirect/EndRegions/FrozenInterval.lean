import DelaunayDirect.EndRegions.FrozenBends

noncomputable section
namespace DelaunayDirect.EndRegions
open Real Set

variable {p x t z φ s : ℝ}

def secantLabel (p t : ℝ) := (t - p) / sin t

def secantLabel' (p t : ℝ) := (1 - secantLabel p t * cos t) / sin t

lemma secantLabel_alpha (v p : ℝ) (ht : t ∈ Ioc 0 bCap) :
    v - t + secantLabel p t * sin t = v - p := by
  rw [secantLabel, div_mul_cancel₀ _ (sin_pos_on_cap ht).ne']
  ring

lemma secantLabel_left (ht : e p ∈ Ioc 0 bCap) : secantLabel p (e p) = -1 := by
  rw [secantLabel, div_eq_iff (sin_pos_on_cap ht).ne']
  linarith only [e_add_sin p]

lemma secantLabel_right (z : ℝ) (ht : t ∈ Ioc 0 bCap) :
    secantLabel (t - z * sin t) t = z := by
  rw [secantLabel, sub_sub_cancel, mul_div_cancel_right₀ _ (sin_pos_on_cap ht).ne']

lemma secantLabel_deriv (p : ℝ) (ht : sin t ≠ 0) :
    HasDerivAt (secantLabel p) (secantLabel' p t) t := by
  refine (((hasDerivAt_id' t).sub_const p).fun_div (hasDerivAt_sin t) ht).congr_deriv ?_
  unfold secantLabel' secantLabel
  field_simp

lemma secantLabel_second (p : ℝ) (ht : sin t ≠ 0) :
    HasDerivAt (secantLabel' p) (secantLabel p t - 2 * cos t * secantLabel' p t / sin t) t := by
  have dn := ((secantLabel_deriv p ht).fun_mul (hasDerivAt_cos t)).const_sub 1
  refine (dn.fun_div (hasDerivAt_sin t) ht).congr_deriv ?_
  unfold secantLabel'
  field_simp
  ring

lemma secantLabel_strictMono (ht : t ∈ Ioc 0 bCap) (hp : t < p) :
    StrictMonoOn (secantLabel p) (Ioc 0 t) := by
  have sub : Ioc 0 t ⊆ Ioc 0 bCap := Ioc_subset_Ioc_right ht.2
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun _ hx => (secantLabel_deriv p (sin_pos_on_cap (sub hx)).ne').continuousAt.continuousWithinAt)
    ?_
  intro x hx
  have hx' := interior_subset hx
  have hs := sin_pos_on_cap (sub hx')
  have hn : secantLabel p x < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr (hx'.2.trans_lt hp)) hs
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self (sub hx'))
  rw [(secantLabel_deriv p hs.ne').deriv, secantLabel']
  exact div_pos (sub_pos.mpr ((mul_neg_of_neg_of_pos hn hc).trans zero_lt_one)) hs

namespace IsDelayedWinner
variable {M : MatchingRootBounds} {P : ProfileBounds M} (h : IsDelayedWinner P φ z t s)
include h

lemma secant_start : e (t - z * sin t) ∈ Ioo 0 t := by
  have hlt := (j_strictMono h.ht (show -z < 1 by linarith [h.hz.1])).trans_eq (j_one t)
  rw [sub_eq_add_neg, ← neg_mul]
  exact ⟨(j_bounds (reflect_label h.z_mem) h.ht).1, hlt⟩

variable (cert : EndRegionBounds M P)
include cert

theorem secant_width :
    t - e (t - z * sin t) ≤ (1 + z) * sin t ∧ (1 + z) * sin t < 0.025 := by
  have hs := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans h.secant_start.1.le)
    (h.ht.2.trans bCap_lt_half_pi.le) h.secant_start.2.le
  exact ⟨by linarith only [hs, e_add_sin (t - z * sin t)],
    (mul_le_of_le_one_right (by linarith [h.hz.1] : 0 ≤ 1 + z) (sin_le_one t)).trans_lt
      (by linarith [(h.bounds cert).2.1])⟩

lemma secant_labels (hx : x ∈ Icc (e (t - z * sin t)) t) :
    secantLabel (t - z * sin t) x ∈ Icc (-1) z := by
  have hz : z < 0 := by linarith [(h.bounds cert).2.1]
  have hp : t < t - z * sin t := by linarith only [mul_neg_of_neg_of_pos hz (sin_pos_on_cap h.ht)]
  have hm := (secantLabel_strictMono h.ht hp).monotoneOn
  have hl := Ioo_subset_Ioc_self h.secant_start
  have hy : x ∈ Ioc 0 t := ⟨hl.1.trans_le hx.1, hx.2⟩
  have he := secantLabel_left (Ioc_subset_Ioc_right h.ht.2 hl)
  exact ⟨he.ge.trans (hm hl hy hx.1),
    (hm hy (right_mem_Ioc.mpr h.ht.1) hx.2).trans_eq (secantLabel_right z h.ht)⟩

theorem secant_trial_direction (hx : x ∈ Icc (e (t - z * sin t)) t) :
    let A := φ + t - x + secantLabel (t - z * sin t) x * sin s
    |A - (φ + z * sin s)| < 0.025 ∧ A ∈ Ioo (π - 204 / 100) (204 / 100) := by
  intro A
  obtain ⟨_, hz, _, ha⟩ := h.bounds cert
  have hl := h.secant_labels cert hx
  have hw := (h.secant_width cert).1.trans_lt (h.secant_width cert).2
  have hn := sub_nonneg.mpr hl.2
  have hlow := mul_nonneg hn (sin_pos_on_cap h.s_mem).le
  have hhigh := (mul_le_of_le_one_right hn (sin_le_one s)).trans_lt
    (show z - secantLabel (t - z * sin t) x < 0.025 by linarith [hl.1])
  have hd : |A - (φ + z * sin s)| < 0.025 := by
    unfold A
    exact abs_lt.mpr ⟨by linarith only [hhigh, hx.2], by linarith only [hlow, hw, hx.1]⟩
  exact ⟨hd, by linarith only [(abs_lt.mp hd).1, ha.1, pi_lt_d4],
    by linarith only [(abs_lt.mp hd).2, ha.2]⟩

theorem secant_box (hx : x ∈ Icc (e (t - z * sin t)) t) :
    x ∈ Ioc 0 s ∧ φ + t - x - s ∈ Ioo 1.02 1.305 ∧
      InBendBox (φ + t - x) (secantLabel (t - z * sin t) x) s := by
  obtain ⟨_, hz, hu, _⟩ := h.bounds cert
  have hw := (h.secant_width cert).1.trans_lt (h.secant_width cert).2
  have hd : φ + t - x - s ∈ Ioo 1.02 1.305 :=
    ⟨by linarith [hu.1, hx.2], by linarith [hu.2, hx.1]⟩
  have hl := h.secant_labels cert hx
  exact ⟨⟨h.secant_start.1.trans_le hx.1, hx.2.trans h.hs.1.le⟩, hd,
    (h.bendBox cert).hs, ⟨by linarith [hd.1], by linarith [hd.2]⟩, ⟨hl.1, hl.2.trans hz.le⟩⟩

end IsDelayedWinner
end DelaunayDirect.EndRegions
