import DelaunayDirect.MediumAngles.NumericAux
import DelaunayDirect.MediumAngles.AngleRectangle
import DelaunayDirect.MediumAngles.Comparison

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable (M : MatchingRootBounds)

theorem T_bounds : 0.8317 < T M ∧ T M < 0.8318 := by
  have h := M.hr0_bounds
  norm_num [T] at h ⊢
  exact h

theorem sin_T : sin (T M) = M.a0 := (sin_pi_div_two_sub _).trans M.ha0_root.2.2

theorem sin_F : sin (F M) = M.a0 := (sin_pi_sub _).trans (sin_T M)

theorem T_add_a : T M + M.a0 = P_pi2 := sub_add_cancel _ _

theorem F_sub_T : F M - T M = 2 * M.a0 := by unfold F T r0_of P_pi2; ring

theorem two_a_lt : 2 * M.a0 < P_pi2 := by
  linarith [(T_bounds M).1, T_add_a M, M.ha0_root.2.1]

theorem T_lt_F : T M < F M := by linarith [F_sub_T M, M.ha0_root.1]

theorem T_mem_domR : T M ∈ domR := by
  constructor <;> linarith [(T_bounds M).1, (T_bounds M).2]

theorem b_pos : 0 < b M := (M.hbeta_mem _ M.hmatch.1.1 _ (T_mem_domR M)).1

theorem b_lt_P : b M < P_pi2 := (M.hbeta_mem _ M.hmatch.1.1 _ (T_mem_domR M)).2

theorem b_le_supplement : b M ≤ π - b M := by
  have hb := b_lt_P M
  unfold P_pi2 at hb
  linarith

theorem central_sin_pos {M : MatchingRootBounds} {t : ℝ} (ht : t ∈ Icc (b M) (π - b M)) :
    0 < sin t :=
  sin_pos_of_pos_of_lt_pi ((b_pos M).trans_le ht.1) (ht.2.trans_lt (sub_lt_self _ (b_pos M)))

theorem raw_acute {M : MatchingRootBounds} {t : ℝ} (ht : t ∈ Icc (T M) (b M)) : t ∈ Ioo 0 P_pi2 :=
  ⟨lt_of_lt_of_le (by linarith [(T_bounds M).1]) ht.1, ht.2.trans_lt (b_lt_P M)⟩

theorem middleX_left_strictMono :
    StrictMonoOn (fun t => T M + sin t) (Icc (T M) (b M)) := by
  intro t ht u hu htu
  exact add_lt_add_right (sin_lt_sin_of_lt_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans (raw_acute ht).1.le) (raw_acute hu).2.le htu) _

theorem beta_differentiable {r : ℝ} (hr : r ∈ domR) : DifferentiableAt ℝ (beta M) r :=
  differentiableAt_of_deriv_ne_zero (M.hbeta_deriv r hr).1.ne

theorem beta_continuous : ContinuousOn (beta M) domR :=
  fun _ hr => (beta_differentiable M hr).continuousAt.continuousWithinAt

theorem beta_strictAnti : StrictAntiOn (beta M) domR :=
  strictAntiOn_of_deriv_neg (convex_Icc ..) (beta_continuous M)
    fun r hr => (M.hbeta_deriv r (interior_subset hr)).1

theorem freeX_strictMono : StrictMonoOn (fun r => r + sin (beta M r)) domR := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..)
    (continuousOn_id.add (continuous_sin.comp_continuousOn (beta_continuous M))) ?_
  intro r hr
  have hd := (hasDerivAt_id' r).add (beta_differentiable M (interior_subset hr)).hasDerivAt.sin
  exact lt_of_lt_of_eq (lt_trans (by norm_num) (M.hbeta_deriv r (interior_subset hr)).2) hd.deriv.symm

def transition (t : ℝ) : ℝ := crossing M t + sin t

theorem crossing_beta {r : ℝ} (hr : r ∈ domR) : crossing M (beta M r) = r :=
  (beta_strictAnti M).injOn.leftInvOn_invFunOn hr

private theorem crossing_in {l u t : ℝ} (hlu : l ≤ u) (hsub : Icc l u ⊆ domR)
    (ht : t ∈ Icc (beta M u) (beta M l)) :
    crossing M t ∈ Icc l u ∧ beta M (crossing M t) = t := by
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc' hlu ((beta_continuous M).mono hsub) ht
  rw [crossing_beta M (hsub hr)]
  exact ⟨hr, rfl⟩

def dStar (t r : ℝ) : ℝ := min t (d M r)
def clippedX (t r : ℝ) : ℝ := r + sin (dStar M t r)

namespace CrossingSigns

variable {M} (H : CrossingSigns M) {t r : ℝ}
include H

theorem r₁_spec : r₁ M ∈ Ioo 1.0190416 1.0190425 ∧ beta M (r₁ M) = T M := by
  have hsub : Icc gridLo gridHi ⊆ domR :=
    Icc_subset_Icc (by norm_num [gridLo]) (by norm_num [gridHi])
  obtain ⟨hr, he⟩ := crossing_in M (by norm_num [gridLo, gridHi]) hsub
    (t := T M) ⟨H.right.le, H.left.le⟩
  exact ⟨⟨lt_of_lt_of_le (by norm_num [gridLo]) hr.1,
    lt_of_le_of_lt hr.2 (by norm_num [gridHi])⟩, he⟩

theorem r₁_unique : ∃! r, r ∈ Ioo 1 1.04 ∧ beta M r = T M := by
  obtain ⟨⟨hl, hu⟩, he⟩ := H.r₁_spec
  refine ⟨r₁ M, ⟨⟨by linarith, by linarith⟩, he⟩, ?_⟩
  rintro r ⟨⟨h₁, h₂⟩, h⟩
  unfold r₁
  rw [← h, crossing_beta M (by constructor <;> linarith)]

theorem r₁_mem : r₁ M ∈ Ioo (T M) (F M) := by
  obtain ⟨hl, hu⟩ := H.r₁_spec.1
  constructor <;> linarith [(T_bounds M).1, (T_bounds M).2, F_sub_T M, M.ha0_root.1]

theorem free_subset : Icc (T M) (r₁ M) ⊆ domR :=
  Icc_subset_Icc (T_mem_domR M).1 (by linarith [H.r₁_spec.1.2])

theorem T_lt_b : T M < b M :=
  H.r₁_spec.2 ▸ (beta_strictAnti M) (T_mem_domR M)
    (H.free_subset (right_mem_Icc.mpr H.r₁_mem.1.le)) H.r₁_mem.1

theorem crossing_spec (ht : t ∈ Icc (T M) (b M)) :
    crossing M t ∈ Icc (T M) (r₁ M) ∧ beta M (crossing M t) = t :=
  crossing_in M H.r₁_mem.1.le H.free_subset ⟨H.r₁_spec.2.trans_le ht.1, ht.2⟩

theorem crossing_unique (ht : t ∈ Icc (T M) (b M)) :
    ∃! r, r ∈ Icc (T M) (r₁ M) ∧ beta M r = t := by
  refine ⟨crossing M t, H.crossing_spec ht, ?_⟩
  rintro r ⟨hr, rfl⟩
  exact (crossing_beta M (H.free_subset hr)).symm

theorem crossing_strictAnti : StrictAntiOn (crossing M) (Icc (T M) (b M)) := by
  intro t ht u hu htu
  obtain ⟨ht', et⟩ := H.crossing_spec ht
  obtain ⟨hu', eu⟩ := H.crossing_spec hu
  exact ((beta_strictAnti M).lt_iff_gt (H.free_subset ht') (H.free_subset hu')).mp
    (by rwa [et, eu])

theorem transition_strictAnti : StrictAntiOn (transition M) (Icc (T M) (b M)) := by
  intro t ht u hu htu
  obtain ⟨ht', et⟩ := H.crossing_spec ht
  obtain ⟨hu', eu⟩ := H.crossing_spec hu
  simpa only [transition, et, eu] using (freeX_strictMono M) (H.free_subset hu')
    (H.free_subset ht') (H.crossing_strictAnti ht hu htu)

theorem d_fixed (hr : r₁ M ≤ r) : d M r = T M := by
  rw [d, min_eq_right hr, H.r₁_spec.2]

theorem d_T : d M (T M) = b M := by rw [d, min_eq_left H.r₁_mem.1.le]; rfl

private theorem min_mem (hr : T M ≤ r) : min r (r₁ M) ∈ domR :=
  H.free_subset ⟨le_min hr H.r₁_mem.1.le, min_le_right ..⟩

theorem d_continuous : ContinuousOn (d M) (Icc (T M) (F M)) :=
  (beta_continuous M).comp (continuousOn_id.inf continuousOn_const)
    fun _ hr => H.min_mem hr.1

theorem d_antitone : AntitoneOn (d M) (Ici (T M)) :=
  fun _ hx _ hy hxy => (beta_strictAnti M).antitoneOn (H.min_mem hx) (H.min_mem hy)
    (min_le_min hxy le_rfl)

theorem d_mem (hr : r ∈ Icc (T M) (F M)) : d M r ∈ Icc (T M) (b M) := by
  have hF := H.d_fixed H.r₁_mem.2.le
  exact ⟨hF.symm.trans_le (H.d_antitone hr.1 (T_lt_F M).le hr.2),
    (H.d_antitone self_mem_Ici hr.1 hr.1).trans_eq H.d_T⟩

theorem frozenX_strictMono : StrictMonoOn (frozenX M) (Icc (T M) (F M)) := by
  have hl := H.r₁_mem.1.le
  have hu := H.r₁_mem.2.le
  apply strictMonoOn_Icc_glue hl hu
  · intro x hx y hy hxy
    simp only [frozenX, d, min_eq_left hx.2, min_eq_left hy.2]
    exact freeX_strictMono M (H.free_subset hx) (H.free_subset hy) hxy
  · intro x hx y hy hxy
    simp only [frozenX, H.d_fixed hx.1, H.d_fixed hy.1, add_lt_add_iff_right, hxy]

theorem crossing_mem (ht : t ∈ Icc (T M) (b M)) : crossing M t ∈ Icc (T M) (F M) :=
  Icc_subset_Icc_right H.r₁_mem.2.le (H.crossing_spec ht).1

theorem d_crossing (ht : t ∈ Icc (T M) (b M)) : d M (crossing M t) = t := by
  rw [d, min_eq_left (H.crossing_spec ht).1.2, (H.crossing_spec ht).2]

theorem dStar_raw (ht : t ∈ Icc (T M) (b M)) (hr : r ∈ Icc (T M) (crossing M t)) :
    dStar M t r = t :=
  min_eq_left ((H.d_crossing ht).symm.trans_le (H.d_antitone hr.1 (H.crossing_mem ht).1 hr.2))

theorem dStar_frozen (ht : t ∈ Icc (T M) (b M)) (hr : crossing M t ≤ r) :
    dStar M t r = d M r := by
  have hl := (H.crossing_mem ht).1
  exact min_eq_right ((H.d_antitone hl (hl.trans hr) hr).trans_eq (H.d_crossing ht))

theorem dStar_central (ht : b M ≤ t) (hr : r ∈ Icc (T M) (F M)) :
    dStar M t r = d M r := min_eq_right ((H.d_mem hr).2.trans ht)

theorem clippedX_strictMono (ht : T M ≤ t) :
    StrictMonoOn (clippedX M t) (Icc (T M) (F M)) := by
  rcases le_total t (b M) with hb | hb
  · have ht' : t ∈ Icc (T M) (b M) := ⟨ht, hb⟩
    obtain ⟨hl, hu⟩ := H.crossing_mem ht'
    apply strictMonoOn_Icc_glue hl hu
    · intro x hx y hy hxy
      simp only [clippedX, H.dStar_raw ht' hx, H.dStar_raw ht' hy, add_lt_add_iff_right, hxy]
    · intro x hx y hy hxy
      rw [clippedX, clippedX, H.dStar_frozen ht' hx.1, H.dStar_frozen ht' hy.1]
      exact H.frozenX_strictMono ⟨hl.trans hx.1, hx.2⟩ ⟨hl.trans hy.1, hy.2⟩ hxy
  intro x hx y hy hxy
  rw [clippedX, clippedX, H.dStar_central hb hx, H.dStar_central hb hy]
  exact H.frozenX_strictMono hx hy hxy

theorem clippedX_image (ht : T M ≤ t) :
    clippedX M t '' Icc (T M) (F M) = Icc (T M + sin (min t (b M))) (F M + M.a0) := by
  have hc : ContinuousOn (clippedX M t) (Icc (T M) (F M)) :=
    continuousOn_id.add (continuous_sin.comp_continuousOn (continuousOn_const.inf H.d_continuous))
  rw [hc.image_Icc_of_monotoneOn (T_lt_F M).le (H.clippedX_strictMono ht).monotoneOn]
  simp only [clippedX, dStar, H.d_T, H.d_fixed H.r₁_mem.2.le, min_eq_right ht, sin_T]

theorem frozenX_image :
    frozenX M '' Icc (T M) (F M) = Icc (T M + sin (b M)) (F M + M.a0) := by
  have hc := H.clippedX_image H.T_lt_b.le
  rw [min_self] at hc
  rw [← hc]
  exact image_congr fun r hr => by rw [clippedX, H.dStar_central le_rfl hr, frozenX]

end CrossingSigns

end

end DelaunayDirect.MediumAngles
