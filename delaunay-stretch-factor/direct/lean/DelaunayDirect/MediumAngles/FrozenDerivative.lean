import DelaunayDirect.MediumAngles.OptimizerPartials

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

theorem hasDerivWithinAt_of_param {X Y f : ℝ → ℝ} {l u r dx m : ℝ}
    (hc : ContinuousOn X (Icc l u)) (hm : StrictMonoOn X (Icc l u)) (hr : r ∈ Icc l u)
    (hx : HasDerivWithinAt X dx (Icc l u) r) (hn : dx ≠ 0)
    (hy : HasDerivWithinAt Y (m * dx) (Icc l u) r)
    (he : ∀ y ∈ Icc l u, f (X y) = Y y) :
    HasDerivWithinAt f m (Icc (X l) (X u)) (X r) := by
  let g := Function.invFunOn X (Icc l u)
  have hi : LeftInvOn g X (Icc l u) := hm.injOn.leftInvOn_invFunOn
  have hg : ContinuousOn g (X '' Icc l u) := by
    have emb := (continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding hm.injOn.injective
    rw [← range_domRestrict, ← image_univ, emb.isEmbedding.isInducing.continuousOn_image_iff]
    exact continuous_subtypeVal.continuousOn.congr fun y _ => hi y.property
  have hs : Icc l u \ {r} ⊆ Icc l u := sdiff_subset
  have hmap := (hi.mono hs).map_nhdsWithin_eq (hi hr)
    ((hg _ (mem_image_of_mem X hr)).mono (image_mono hs)) ((hc _ hr).mono hs)
  rw [hm.injOn.image_sdiff, inter_eq_self_of_subset_right (singleton_subset_iff.mpr hr),
    image_singleton, hc.image_Icc_of_monotoneOn (hr.1.trans hr.2) hm.monotoneOn] at hmap
  rw [hasDerivWithinAt_iff_tendsto_slope, ← hmap, tendsto_map'_iff]
  have hd := (hasDerivWithinAt_iff_tendsto_slope.mp hy).div
    (hasDerivWithinAt_iff_tendsto_slope.mp hx) hn
  rw [mul_div_cancel_right₀ _ hn] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy'
  simp only [Function.comp_apply, Pi.div_apply, slope_def_field, he y hy'.1, he r hr]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hy'.2) _ _

theorem hasDerivWithinAt_param_join {X f : ℝ → ℝ} {l c u r m : ℝ}
    (hm : StrictMonoOn X (Icc l u)) (hc : c ∈ Icc l u) (hr : r ∈ Icc l u)
    (hl : r ∈ Icc l c → HasDerivWithinAt f m (Icc (X l) (X c)) (X r))
    (hu : r ∈ Icc c u → HasDerivWithinAt f m (Icc (X c) (X u)) (X r)) :
    HasDerivWithinAt f m (Icc (X l) (X u)) (X r) := by
  rcases lt_trichotomy r c with h | rfl | h
  · refine (hl ⟨hr.1, h.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hm hr hc h))] with x hx hx'
    exact ⟨hx.1, hx'⟩
  · have ha := hm.monotoneOn (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1
    have hb := hm.monotoneOn hr (right_mem_Icc.mpr (hr.1.trans hr.2)) hr.2
    rw [← Icc_union_Icc_eq_Icc ha hb]
    exact (hl ⟨hr.1, le_rfl⟩).union (hu ⟨le_rfl, hr.2⟩)
  refine (hu ⟨h.le, hr.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (hm hc hr h))] with x hx hx'
  exact ⟨hx', hx.2⟩

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r : ℝ}

theorem midSlope_profile (hr : r ≤ P.R_zero) : midSlope P r = deriv P.V_ext r :=
  ite_eq_left hr

theorem midSlope_tail (hr : P.R_zero ≤ r) :
    midSlope P r = tailCurvature P * (r - P.R_zero) := by
  rcases hr.eq_or_lt with rfl | h
  · simp [midSlope, P.hR_deriv]
  exact ite_eq_right h.not_ge

theorem B_tail_hasDerivWithinAt (hr : r ∈ Icc P.R_zero (F M)) :
    HasDerivWithinAt (B P) (tailCurvature P * (r - P.R_zero)) (Icc P.R_zero (F M)) r := by
  have hi := (hasDerivWithinAt_id r (Icc P.R_zero (F M))).sub_const P.R_zero
  have hd := (((hi.pow 2).div_const ((F M - P.R_zero) ^ 2)).const_sub 1).const_mul
    (P.V_ext P.R_zero)
  refine (hd.congr_of_mem (fun _ => B_tail P) hr).congr_deriv ?_
  simp only [tailCurvature, id_eq]
  ring

theorem B_mid_hasDerivWithinAt (hr : r ∈ Icc (T M) (F M)) :
    HasDerivWithinAt (B P) (midSlope P r) (Icc (T M) (F M)) r := by
  refine hasDerivWithinAt_param_join (strictMono_id.strictMonoOn _)
    (Ioo_subset_Icc_self (R_mem P)) hr ?_ ?_
  · intro h
    rw [midSlope_profile P h.2]
    exact B_profile_hasDerivWithinAt P h
  intro h
  rw [midSlope_tail P h.1]
  exact B_tail_hasDerivWithinAt P h

def frozenSlope (x : ℝ) : ℝ :=
  let r := Function.invFunOn (frozenX M) (Icc (T M) (F M)) x
  kR M r (d M r) (midSlope P r)

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem frozenX_continuous : ContinuousOn (frozenX M) (Icc (T M) (F M)) :=
  continuousOn_id.add (continuous_sin.comp_continuousOn H.d_continuous)

theorem frozenSlope_eq (hr : r ∈ Icc (T M) (F M)) :
    frozenSlope P (frozenX M r) = kR M r (d M r) (midSlope P r) := by
  simp only [frozenSlope, H.frozenX_strictMono.injOn.leftInvOn_invFunOn hr]

theorem kFrozen_derivatives_free (hr : r ∈ Icc (T M) (r₁ M)) :
    HasDerivWithinAt (kFrozen P) (kR M r (d M r) (midSlope P r))
      (Icc (frozenX M (T M)) (frozenX M (r₁ M))) (frozenX M r) ∧
    HasDerivWithinAt (frozenSlope P) (kRR M r (d M r) (deriv (deriv P.V_ext) r))
      (Icc (frozenX M (T M)) (frozenX M (r₁ M))) (frozenX M r) := by
  have sub : Icc (T M) (r₁ M) ⊆ Icc (T M) (F M) := Icc_subset_Icc_right H.r₁_mem.2.le
  obtain ⟨hp, hx⟩ := H.frozenX_derivative_free hr
  obtain ⟨hk, hs⟩ := H.free_parameter_derivatives P hr
  have hc := H.frozenX_continuous.mono sub
  have hm := H.frozenX_strictMono.mono sub
  rw [midSlope_profile P (H.free_mem_profile P hr).2]
  refine ⟨hasDerivWithinAt_of_param hc hm hr hx hp.ne' hk (fun _ hy => H.kFrozen_eq P (sub hy)),
    hasDerivWithinAt_of_param hc hm hr hx hp.ne' hs ?_⟩
  intro y hy
  rw [H.frozenSlope_eq P (sub hy), midSlope_profile P (H.free_mem_profile P hy).2]

private theorem translated_deriv {l u m : ℝ} {f g : ℝ → ℝ}
    (sub : Icc l u ⊆ Icc (r₁ M) (F M)) (hr : r ∈ Icc l u)
    (hd : HasDerivWithinAt g m (Icc l u) r) (he : ∀ y ∈ Icc l u, f (frozenX M y) = g y) :
    HasDerivWithinAt f m (Icc (frozenX M l) (frozenX M u)) (frozenX M r) := by
  have sub' := sub.trans (Icc_subset_Icc_left H.r₁_mem.1.le)
  have hx : HasDerivWithinAt (frozenX M) 1 (Icc l u) r := by
    refine ((hasDerivWithinAt_id r _).add_const M.a0).congr_of_mem ?_ hr
    intro y hy
    rw [frozenX, H.d_fixed (sub hy).1, sin_T, id_eq]
  exact hasDerivWithinAt_of_param (H.frozenX_continuous.mono sub')
    (H.frozenX_strictMono.mono sub') hr hx one_ne_zero (by rwa [mul_one]) he

theorem kFrozen_derivative_fixed (hr : r ∈ Icc (r₁ M) (F M)) :
    HasDerivWithinAt (kFrozen P) (kR M r (d M r) (midSlope P r))
      (Icc (frozenX M (r₁ M)) (frozenX M (F M))) (frozenX M r) := by
  have sub := Icc_subset_Icc_left (b := F M) H.r₁_mem.1.le
  rw [H.d_fixed hr.1]
  refine H.translated_deriv (Subset.refl _) hr
    ((k_hasDerivWithinAt_r P (B_mid_hasDerivWithinAt P (sub hr)) (T M)).mono sub) ?_
  intro y hy
  rw [H.kFrozen_eq P (sub hy), H.d_fixed hy.1]

private theorem frozenSlope_derivative_fixed {l u q : ℝ}
    (sub : Icc l u ⊆ Icc (r₁ M) (F M)) (hr : r ∈ Icc l u)
    (hd : HasDerivWithinAt (midSlope P) q (Icc l u) r) :
    HasDerivWithinAt (frozenSlope P) (kRR M r (d M r) q)
      (Icc (frozenX M l) (frozenX M u)) (frozenX M r) := by
  have hs := kR_hasDerivWithinAt M (hasDerivWithinAt_id r (Icc l u))
    (hasDerivWithinAt_const r _ (T M)) hd (mapsTo_id _)
  simp only [id_eq, mul_one, mul_zero, add_zero] at hs
  rw [H.d_fixed (sub hr).1]
  refine H.translated_deriv sub hr hs ?_
  intro y hy
  rw [H.frozenSlope_eq P (Icc_subset_Icc_left H.r₁_mem.1.le (sub hy)), H.d_fixed (sub hy).1]

theorem kFrozen_hasDerivWithinAt (hr : r ∈ Icc (T M) (F M)) :
    HasDerivWithinAt (kFrozen P) (kR M r (d M r) (midSlope P r))
      (Icc (frozenX M (T M)) (frozenX M (F M))) (frozenX M r) :=
  hasDerivWithinAt_param_join H.frozenX_strictMono (Ioo_subset_Icc_self H.r₁_mem) hr
    (fun h => (H.kFrozen_derivatives_free P h).1) (H.kFrozen_derivative_fixed P)

theorem frozenSlope_derivative_profile (hr : r ∈ Icc (T M) P.R_zero) :
    HasDerivWithinAt (frozenSlope P) (kRR M r (d M r) (deriv (deriv P.V_ext) r))
      (Icc (frozenX M (T M)) (frozenX M P.R_zero)) (frozenX M r) := by
  have sub : Icc (T M) P.R_zero ⊆ Icc (T M) (F M) := Icc_subset_Icc_right (R_mem P).2.le
  have hc := H.free_mem_profile P (right_mem_Icc.mpr H.r₁_mem.1.le)
  refine hasDerivWithinAt_param_join (H.frozenX_strictMono.mono sub) hc hr
    (fun h => (H.kFrozen_derivatives_free P h).2) ?_
  intro h
  refine H.frozenSlope_derivative_fixed P (Icc_subset_Icc_right (R_mem P).2.le) h ?_
  exact (profileSlope_hasDerivAt P hr).hasDerivWithinAt.congr_of_mem
    (fun _ hy => midSlope_profile P hy.2) h

theorem frozenSlope_derivative_tail (hr : r ∈ Icc P.R_zero (F M)) :
    HasDerivWithinAt (frozenSlope P) (kRR M r (d M r) (tailCurvature P))
      (Icc (frozenX M P.R_zero) (frozenX M (F M))) (frozenX M r) := by
  have hc := H.free_mem_profile P (right_mem_Icc.mpr H.r₁_mem.1.le)
  refine H.frozenSlope_derivative_fixed P (Icc_subset_Icc_left hc.2) hr ?_
  have hd := ((hasDerivWithinAt_id r (Icc P.R_zero (F M))).sub_const P.R_zero).const_mul
    (tailCurvature P)
  rw [mul_one] at hd
  exact hd.congr_of_mem (fun _ hy => midSlope_tail P hy.1) hr

theorem frozenX_image_Icc {l u : ℝ} (h : l ≤ u) (hl : T M ≤ l) (hu : u ≤ F M) :
    frozenX M '' Icc l u = Icc (frozenX M l) (frozenX M u) :=
  (H.frozenX_continuous.mono (Icc_subset_Icc hl hu)).image_Icc_of_monotoneOn h
    (H.frozenX_strictMono.monotoneOn.mono (Icc_subset_Icc hl hu))

theorem frozenSlope_continuous :
    ContinuousOn (frozenSlope P) (Icc (frozenX M (T M)) (frozenX M (F M))) := by
  obtain ⟨hl, hu⟩ := R_mem P
  have hm := H.frozenX_strictMono.monotoneOn
  have hc := Ioo_subset_Icc_self (R_mem P)
  rw [← Icc_union_Icc_eq_Icc (hm (left_mem_Icc.mpr (T_lt_F M).le) hc hl.le)
    (hm hc (right_mem_Icc.mpr (T_lt_F M).le) hu.le)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · intro x hx
    rw [← H.frozenX_image_Icc hl.le le_rfl hu.le] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact (H.frozenSlope_derivative_profile P hr).continuousWithinAt
  intro x hx
  rw [← H.frozenX_image_Icc hu.le hl.le le_rfl] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  exact (H.frozenSlope_derivative_tail P hr).continuousWithinAt

theorem kFrozen_hasDerivWithinAt_x {x : ℝ} (hx : x ∈ Icc (frozenX M (T M)) (frozenX M (F M))) :
    HasDerivWithinAt (kFrozen P) (frozenSlope P x)
      (Icc (frozenX M (T M)) (frozenX M (F M))) x := by
  rw [← H.frozenX_image_Icc (T_lt_F M).le le_rfl le_rfl] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  rw [H.frozenSlope_eq P hr]
  exact H.kFrozen_hasDerivWithinAt P hr

theorem frozenX_lt : frozenX M (T M) < frozenX M (F M) := by
  have h := T_lt_F M
  exact H.frozenX_strictMono (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

theorem derivWithin_kFrozen :
    EqOn (derivWithin (kFrozen P) (Icc (frozenX M (T M)) (frozenX M (F M)))) (frozenSlope P)
      (Icc (frozenX M (T M)) (frozenX M (F M))) :=
  fun x hx => (H.kFrozen_hasDerivWithinAt_x P hx).derivWithin (uniqueDiffOn_Icc H.frozenX_lt x hx)

theorem kFrozen_contDiffOn :
    ContDiffOn ℝ 1 (kFrozen P) (Icc (frozenX M (T M)) (frozenX M (F M))) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc H.frozenX_lt)).mpr
    ⟨fun _ hx => (H.kFrozen_hasDerivWithinAt_x P hx).differentiableWithinAt,
      (H.frozenSlope_continuous P).congr (H.derivWithin_kFrozen P)⟩

end CrossingSigns

end

end DelaunayDirect.MediumAngles
