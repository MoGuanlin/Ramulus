import DelaunayDirect.EndRegions.RawPartials

noncomputable section
namespace DelaunayDirect.EndRegions
open Filter Real Set PriceChecks Topology

variable {M : MatchingRootBounds} {P : ProfileBounds M} {R : ℕ → ProfileRowData}
  {q v : ℝ} {X : ℝ → ℝ}

lemma G_hasDerivAt_along_zero (P : ProfileBounds M) (hx : HasDerivAt X 0 q) :
    HasDerivAt (G P ∘ X) 0 q := by
  by_cases h : X q = T M ∨ X q = F M
  · obtain ⟨hl, hm, hr⟩ := cuts M
    have hi : X q ∈ Ioo (-bCap) π := by
      rcases h with h | h
      · rw [h]; exact ⟨hl, hm.trans hr⟩
      rw [h]; exact ⟨hl.trans hm, hr⟩
    have hn := hx.continuousAt.eventually (Icc_mem_nhds hi.1 hi.2)
    have hd := hx.isLittleO
    rw [hasDerivAt_iff_isLittleO]
    simp only [smul_zero, sub_zero, Function.comp_apply] at hd ⊢
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hd
    refine Asymptotics.isBigO_iff.mpr ⟨↑(16 / 10 : NNReal), ?_⟩
    filter_upwards [hn] with y hy
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (G_lipschitz P).dist_le_mul _ hy _ (Ioo_subset_Icc_self hi)
  obtain ⟨ht, hf⟩ := not_or.mp h
  simpa only [mul_zero] using (G_hasDerivAt_of_ne P ht hf).comp q hx

namespace PriceChecks.ReadsExt

theorem incident (read : ReadsExt R P) (x : ℝ) :
    ∃ a b, EndG R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) x (G P x) a ∧
      EndG R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) x (G P x) b ∧
      HasDerivWithinAt (G P) a (Iic x) x ∧ HasDerivWithinAt (G P) b (Ici x) x := by
  have htf := (cuts M).2.1
  by_cases ht : x = T M
  · subst x
    refine ⟨0, _, ?_, read.endG _, ?_, ?_⟩
    · rw [EndG, G_sub_one_add_cos]
      exact Or.inl ⟨le_rfl, B_left P le_rfl, by ring⟩
    · exact (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_mem (fun _ hy => G_left P hy) self_mem_Iic
    rw [Gslope_middle P ⟨le_rfl, htf.le⟩]
    exact (G_hasDerivWithinAt P ⟨le_rfl, htf.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE htf)
  by_cases hf : x = F M
  · subst x
    refine ⟨_, M.C_circ * sin (F M), read.endG _, ?_, ?_, ?_⟩
    · rw [EndG, G_sub_one_add_cos]
      exact Or.inr (Or.inr (Or.inr ⟨le_rfl, B_right P le_rfl, sub_self _⟩))
    · rw [Gslope_middle P ⟨htf.le, le_rfl⟩]
      exact (G_hasDerivWithinAt P ⟨htf.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE htf)
    exact (G_hasDeriv_right P ⟨le_rfl, (cuts M).2.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE (cuts M).2.2)
  have hd := G_hasDerivAt_of_ne P ht hf
  exact ⟨_, _, read.endG x, read.endG x, hd.hasDerivWithinAt, hd.hasDerivWithinAt⟩

theorem endG_along (read : ReadsExt R P) (hx : HasDerivAt X v q) :
    ∃ d, EndG R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) (X q) (G P (X q)) d ∧
      HasDerivWithinAt (G P ∘ X) (d * v) (Iio q) q := by
  obtain ⟨a, b, ha, hb, da, db⟩ := read.incident (X q)
  have dl := da.comp q hx.hasDerivWithinAt (mapsTo_preimage X (Iic (X q)))
  have dr := db.comp q hx.hasDerivWithinAt (mapsTo_preimage X (Ici (X q)))
  have hv := (hasDerivAt_iff_tendsto_slope_left_right.mp hx).1
  rcases lt_trichotomy v 0 with h | h | h
  · refine ⟨_, hb, dr.mono_of_mem_nhdsWithin ?_⟩
    filter_upwards [self_mem_nhdsWithin, hv.eventually (gt_mem_nhds h)] with y hy hs
    exact (slope_nonpos_iff_of_le (le_of_lt hy)).mp ((slope_comm X y q).le.trans (le_of_lt hs))
  · subst v
    refine ⟨_, ha, ?_⟩
    rw [mul_zero]
    exact (G_hasDerivAt_along_zero P hx).hasDerivWithinAt
  refine ⟨_, ha, dl.mono_of_mem_nhdsWithin ?_⟩
  filter_upwards [self_mem_nhdsWithin, hv.eventually (lt_mem_nhds h)] with y hy hs
  exact (slope_nonneg_iff_of_le (le_of_lt hy)).mp ((le_of_lt hs).trans_eq (slope_comm X q y))

theorem raw_along (read : ReadsExt R P) {f l h : ℝ → ℝ} {df dl dh : ℝ}
    (hf : HasDerivAt f df q) (hl : HasDerivAt l dl q) (hh : HasDerivAt h dh q)
    (hz : l q ∈ Icc (-1) 1) (hs : h q ∈ Ioc 0 bCap) :
    ∃ W, RawAt R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) (f q) (l q) (h q) W ∧
      HasDerivWithinAt (fun y => w P (f y) (l y) (h y))
        (df * W.wp + dl * W.wz + dh * W.ws) (Iio q) q := by
  have hr := (hf.fun_sub hh).fun_add (j_hasDerivAt_along hl hh hz hs)
  obtain ⟨d, hd, hg⟩ := read.endG_along hr
  exact ⟨_, rawAt_of_endG hz hs hd, w_hasDerivWithinAt_along hl hh hz hs hg⟩

theorem rawGain_along (read : ReadsExt R P) {f l h : ℝ → ℝ} {df dl dh : ℝ}
    (hf : HasDerivAt f df q) (hl : HasDerivAt l dl q) (hh : HasDerivAt h dh q)
    (hz : l q ∈ Icc (-1) 1) (hs : h q ∈ Ioc 0 bCap) :
    ∃ W B, RawAt R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) (f q) (l q) (h q) W ∧
      RawAt R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) (π - f q) (-l q) (h q) B ∧
      HasDerivWithinAt (fun y => rawGain P (f y) (l y) (h y))
        (df * (W.wp + B.wp - M.C_circ * sin (f q)) + dl * (W.wz + B.wz - 1) +
          dh * (W.ws - B.ws)) (Iio q) q := by
  obtain ⟨W, hw, dw⟩ := read.raw_along hf hl hh hz hs
  obtain ⟨B, hb, db⟩ := read.raw_along (hf.const_sub π) hl.neg hh (reflect_label hz) hs
  have dg := ((dw.fun_sub db).fun_sub hl.hasDerivWithinAt).fun_add
    (hf.cos.const_mul M.C_circ).hasDerivWithinAt
  exact ⟨W, B, hw, hb, dg.congr_deriv (by ring)⟩

end PriceChecks.ReadsExt
end DelaunayDirect.EndRegions
