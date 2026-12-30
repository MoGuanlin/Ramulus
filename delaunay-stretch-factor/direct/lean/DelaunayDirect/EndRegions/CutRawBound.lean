import DelaunayDirect.EndRegions.CutRaw

noncomputable section
namespace DelaunayDirect.EndRegions.Cut

open DirectModel Filter Real Set SignedTable Topology

variable {M : MatchingRootBounds} (P : ProfileBounds M)

lemma initial_test_strict :
    deriv P.V_ext (T M) < odeObj M.C_circ (T M) (P.V_ext (T M)) (T M) := by
  have hx := mem_ext P ⟨le_rfl, (T_lt_R P).le⟩
  have ht : T M ∈ Ioo 0 P_pi2 := ⟨T_pos M, (half_pi_mem_gap M).1⟩
  have hb : 1 < M.C_circ * sin (T M) := by
    rw [sin_T]
    nlinarith [(C_bounds M).1, M.ha0_root.1]
  rw [deriv_V_eq_min P hx]
  refine (P.hbeta_ext_min _ hx _ ht).lt_of_ne fun he => ?_
  have heq : T M = P.beta_ext (T M) :=
    (odeObj_existsUnique_min (P.hV_ext_reg.2 _ hx).1 hb).unique
      ⟨ht, fun j hj => he.ge.trans (P.hbeta_ext_min _ hx j hj)⟩
      ⟨P.hbeta_ext_mem _ hx, fun j hj => P.hbeta_ext_min _ hx j hj⟩
  rw [beta_ext_eq_beta P ⟨le_rfl, (T_mem_domR M).2⟩] at heq
  exact (T_lt_beta_T M).ne heq

lemma raw_face_T_strict :
    (1 - cos (T M)) * Q M (T M + T M) <
      2 * cos (T M) * (B P (T M) - sin (T M) * B' P (T M)) := by
  have ht := T_mem_cap M
  have hs := sin_pos_on_cap ht
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ht)
  rw [B_regular P ⟨le_rfl, (T_lt_R P).le⟩, B', ite_eq_left (T_lt_R P).le,
    ← sin_mul_tan_half ht]
  calc
    _ = 2 * cos (T M) * (P.V_ext (T M) - sin (T M) *
        odeObj M.C_circ (T M) (P.V_ext (T M)) (T M)) := by
      unfold odeObj Q
      field_simp
      ring
    _ < _ := mul_lt_mul_of_pos_left
      (sub_lt_sub_left (mul_lt_mul_of_pos_left (initial_test_strict P) hs) _) (by positivity)

theorem rawSlope_zero_neg : rawSlope P 0 < 0 := by
  have hx : T M ∈ Icc (T M) (F M) := ⟨le_rfl, (cuts M).2.1.le⟩
  have he := raw_u_eq P hx (T_mem_cap M)
  rw [sub_self] at he
  rw [rawSlope, projected_zero M, angle_zero M, he]
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self (T_mem_cap M))
  exact div_neg_of_neg_of_pos (sub_neg.mpr (raw_face_T_strict P)) (by positivity)

lemma exists_linear_bound {f : ℝ → ℝ} {L d : ℝ} (hL : 0 < L) (h₀ : f 0 = 0)
    (hm : AntitoneOn f (Icc 0 L)) (hd : HasDerivWithinAt f d (Ici 0) 0) (hneg : d < 0) :
    ∃ c > 0, ∀ u ∈ Icc 0 L, f u ≤ -c * u := by
  obtain ⟨k, hdk, hk⟩ := exists_between hneg
  have near : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≤ L ∧ f u ≤ k * u := by
    filter_upwards [Ioc_mem_nhdsGT hL, hd.Ioi_of_Ici.limsup_slope_le' self_notMem_Ioi hdk]
      with u hu hs
    rw [slope_def_field, h₀, sub_zero, sub_zero, div_lt_iff₀ hu.1] at hs
    exact ⟨hu.2, hs.le⟩
  obtain ⟨a, ha, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp near
  have hat : a ≤ L ∧ f a ≤ k * a := hsmall (right_mem_Ioc.mpr ha)
  have hc := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hk ha) hL
  refine ⟨-(k * a / L), neg_pos.mpr hc, fun u hu => ?_⟩
  rw [neg_neg]
  rcases hu.1.eq_or_lt with h | hp
  · rw [← h, h₀, mul_zero]
  rcases le_total u a with h | h
  · have hku : f u ≤ k * u := (hsmall (show u ∈ Ioc 0 a from ⟨hp, h⟩)).2
    exact hku.trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hL).mpr (mul_le_mul_of_nonpos_left hat.1 hk.le)) hp.le)
  calc
    f u ≤ f a := hm ⟨ha.le, hat.1⟩ hu h
    _ ≤ k * a := hat.2
    _ = k * a / L * L := (div_mul_cancel₀ _ hL.ne').symm
    _ ≤ _ := mul_le_mul_of_nonpos_left hu.2 hc.le

theorem raw_bound : ∃ c > 0, ∀ u ∈ Icc 0 (F M - T M), raw P u ≤ -c * u := by
  have hl := sub_pos.mpr (cuts M).2.1
  have hd := raw_deriv P (left_mem_Icc.mpr hl.le)
  exact exists_linear_bound hl (raw_zero P) (raw_antitone P)
    (hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hl)) (rawSlope_zero_neg P)

theorem raw_prices :
    ∃ c₁ > 0, ∀ φ z : ℝ, z ∈ Icc (-1) 1 → φ + z * sin (T M) = P_pi2 →
      convertReward M φ z (T M) (w P φ z (T M)) ≤ -c₁ * (φ - T M) ∧
      convertReward M φ z (T M) (z - M.C_circ * cos φ + w P (π - φ) (-z) (T M)) ≤
        -c₁ * (F M - φ) := by
  obtain ⟨c, hc, h⟩ := raw_bound P
  have first (φ z : ℝ) (hz : z ∈ Icc (-1) 1) (hα : φ + z * sin (T M) = P_pi2) :
      convertReward M φ z (T M) (w P φ z (T M)) ≤ -c * (φ - T M) := by
    obtain ⟨hl, hu⟩ := phi_mem hz hα
    rw [← raw_eval P hα]
    exact h _ ⟨sub_nonneg.mpr hl, sub_le_sub hu le_rfl⟩
  refine ⟨c, hc, fun φ z hz hα => ⟨first φ z hz hα, ?_⟩⟩
  rw [convertReward_reflect, show F M - φ = π - φ - T M by unfold F; ring]
  exact first _ _ (reflect_label hz) (reflect_alpha hα)

end DelaunayDirect.EndRegions.Cut
