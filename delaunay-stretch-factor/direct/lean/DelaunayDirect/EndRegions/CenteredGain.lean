import DelaunayDirect.EndRegions.RawIncident

noncomputable section
namespace DelaunayDirect.EndRegions
open Filter Real Set PriceChecks Topology

lemma exists_secant_le_left_deriv {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ q ∈ Ioc (0 : ℝ) 1, ∀ d, HasDerivWithinAt f d (Iio q) q → f 1 - f 0 ≤ d := by
  let g := fun q => f q - q * (f 1 - f 0)
  have hg : ContinuousOn g (Icc 0 1) := hf.sub (continuousOn_id.mul continuousOn_const)
  have hm : ∃ q ∈ Ioc (0 : ℝ) 1, IsMaxOn g (Icc 0 1) q := by
    obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg
    rcases hq.1.eq_or_lt with h | h
    · have he : g q = g 1 := by simp [g, ← h]
      exact ⟨1, ⟨zero_lt_one, le_rfl⟩, fun y hy => (hmax hy).trans_eq he⟩
    exact ⟨q, ⟨h, hq.2⟩, hmax⟩
  obtain ⟨q, hq, hmax⟩ := hm
  refine ⟨q, hq, fun d hd => ?_⟩
  have hg' : HasDerivWithinAt g (d - (f 1 - f 0)) (Iio q) q := by
    exact (hd.fun_sub ((hasDerivWithinAt_id q (Iio q)).mul_const (f 1 - f 0))).congr_deriv
      (by rw [one_mul])
  apply sub_nonneg.mp
  apply nonneg_of_left_max hg'
  filter_upwards [Icc_mem_nhdsLT_of_mem hq] with y hy using hmax hy

variable {M : MatchingRootBounds} {P : ProfileBounds M} {R : ℕ → ProfileRowData}
  {φ z s m n t : ℝ}

lemma w_continuousOn_along (P : ProfileBounds M) {U : Set ℝ} {f l h : ℝ → ℝ}
    (hf : ContinuousOn f U) (hl : ContinuousOn l U) (hh : ContinuousOn h U)
    (hφ : MapsTo f U (Icc 0 π)) (hz : MapsTo l U (Icc (-1) 1)) (hs : MapsTo h U (Ioc 0 bCap)) :
    ContinuousOn (fun q => w P (f q) (l q) (h q)) U := by
  have hj : ContinuousOn (fun q => j (l q) (h q)) U :=
    e_continuous.comp_continuousOn (hh.add (hl.mul (continuous_sin.comp_continuousOn hh)))
  have hr : ContinuousOn (fun q => r (f q) (l q) (h q)) U := (hf.sub hh).add hj
  have hp := (continuous_sin.comp_continuousOn hj).div (continuous_sin.comp_continuousOn hh)
    (fun _ hq => (sin_pos_on_cap (hs hq)).ne')
  exact hp.mul ((G_continuous P).comp hr (fun _ hq => r_mem (hφ hq) (hz hq) (hs hq)))

theorem PriceChecks.ReadsExt.rawGain_increment (read : ReadsExt R P)
    (hm : m ∈ Icc 0 π) (hn : n ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap)
    (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap) :
    ∃ a ∈ uIcc m φ, ∃ b ∈ uIcc n z, ∃ c ∈ uIcc t s, ∃ W B,
      RawAt R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) a b c W ∧
      RawAt R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) (π - a) (-b) c B ∧
      rawGain P φ z s ≤ rawGain P m n t + (φ - m) * (W.wp + B.wp - M.C_circ * sin a) +
        (z - n) * (W.wz + B.wz - 1) + (s - t) * (W.ws - B.ws) := by
  let line := fun x y q : ℝ => x + q * (y - x)
  have inside (x y : ℝ) : MapsTo (line x y) (Icc 0 1) (uIcc x y) :=
    fun _ hq => (convex_Icc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hq
  have vel (x y q : ℝ) : HasDerivAt (line x y) (y - x) q := by
    simpa only [one_mul] using ((hasDerivAt_id' q).mul_const (y - x)).const_add x
  have cont (x y : ℝ) : ContinuousOn (line x y) (Icc 0 1) :=
    fun q _ => (vel x y q).continuousAt.continuousWithinAt
  have hf := (inside m φ).mono_right (uIcc_subset_Icc hm hφ)
  have hl := (inside n z).mono_right (uIcc_subset_Icc hn hz)
  have hh := (inside t s).mono_right (ordConnected_Ioc.uIcc_subset ht hs)
  let A := fun q => rawGain P (line m φ q) (line n z q) (line t s q)
  have hc : ContinuousOn A (Icc 0 1) := by
    have hw := w_continuousOn_along P (cont m φ) (cont n z) (cont t s) hf hl hh
    have hb := w_continuousOn_along P (continuousOn_const.sub (cont m φ)) (cont n z).neg
      (cont t s) (fun _ hq => reflect_phi (hf hq)) (fun _ hq => reflect_label (hl hq)) hh
    exact ((hw.sub hb).sub (cont n z)).add
      (continuousOn_const.mul (continuous_cos.comp_continuousOn (cont m φ)))
  obtain ⟨q, hq, hbound⟩ := exists_secant_le_left_deriv hc
  have h := Ioc_subset_Icc_self hq
  obtain ⟨W, B, hw, hb, hd⟩ := read.rawGain_along (vel m φ q) (vel n z q) (vel t s q) (hl h) (hh h)
  refine ⟨_, inside m φ h, _, inside n z h, _, inside t s h, W, B, hw, hb, ?_⟩
  have bound := hbound _ hd
  simp only [A, line, zero_mul, add_zero, one_mul, add_sub_cancel] at bound ⊢
  linarith only [bound]

theorem PriceChecks.Centered.rawGain_neg
    (test : Centered R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) φ z s)
    (read : ReadsExt R P) (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap) :
    rawGain P φ z s < 0 := by
  obtain ⟨m, hm, n, hn, t, ht, mid⟩ := test
  have hm' : m ∈ Icc 0 π := ⟨by linarith [M.hr0_bounds, hm.1], hm.2.le⟩
  have hn' := Ioo_subset_Icc_self hn
  have ht' := Ioo_subset_Ioc_self ht
  obtain ⟨a, ha, b, hb, c, hc, W, B, hw, hv, bound⟩ :=
    read.rawGain_increment hm' hn' ht' hφ hz hs
  exact bound.trans_lt (mid _ _ (read.rawAt m hn' ht') (read.rawAt (π - m) (reflect_label hn') ht')
    a ha b hb c hc W B hw hv)

namespace IsDelayedWinner

variable (h : IsDelayedWinner P φ z t s) (cert : EndRegionBounds M P)
include h cert

theorem bounds : DelayedBounds φ z s := by
  obtain ⟨_, read, _, test, _⟩ := cert.price_checks
  exact (h.bounds_or_centered read test).resolve_right fun mid =>
    h.values.2.2.not_gt (mid.rawGain_neg read h.hφ h.z_mem h.s_mem)

theorem stationary : HasDerivAt (w P φ z) 0 s :=
  h.stationary_of_lt_cap ((h.bounds cert).1.2.trans (by unfold bCap; norm_num))

end IsDelayedWinner
end DelaunayDirect.EndRegions
