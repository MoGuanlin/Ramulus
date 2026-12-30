import DelaunayDirect.EndRegions.StripCertification
import DelaunayDirect.EndRegions.ProfileQueryClip

noncomputable section
namespace DelaunayDirect.EndRegions
open DirectModel Filter Real Set PriceChecks Topology

variable {a c A s t b : ℝ} {R : ℕ → ProfileRowData} {V Z : ℝ → ℝ → ℝ}

private lemma stripMotion (hs : s ∈ Icc 0 1.08) :
    0 ≤ sin s ∧ 0 ≤ sin (d₀ s) ∧ HasDerivAt d₀ (d₀' s) s := by
  have hn := sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, pi_gt_three])
  have hq : s - sin s ∈ Icc 0 (bCap + sin bCap) := by
    refine ⟨sub_nonneg.mpr (sin_le hs.1), ?_⟩
    unfold bCap
    linarith [hs.2, sin_gt_sub_cube (show (0 : ℝ) < 88 / 100 by norm_num)]
  have hd : d₀ s ∈ Icc 0 bCap := by rw [d₀_eq]; exact e_mem hq
  refine ⟨hn, sin_nonneg_of_nonneg_of_le_pi hd.1 (by linarith [hd.2, bCap_lt_half_pi, pi_pos]), ?_⟩
  rw [d₀', show d₀ = fun y => e (y - sin y) from funext d₀_eq, div_eq_inv_mul, ← one_div]
  exact (e_hasDerivAt hq).comp_of_eq s ((hasDerivAt_id' s).fun_sub (hasDerivAt_sin s)) rfl

lemma ratio_eq_p₀ (hs : s ∈ Icc 0 1.08) : ratio s = p₀ s := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h, ratio, p₀_zero]
  have hd : 0 < d₀ s := by rw [d₀_eq]; exact e_zero.ge.trans_lt (e_strictMono (sub_pos.mpr (sin_lt h)))
  have hn := sin_pos_of_pos_of_lt_pi h (by linarith [hs.2, pi_gt_three])
  have hm := (stripMotion hs).2.1
  rw [ratio, sinc_of_ne_zero h.ne', sinc_of_ne_zero hd.ne', p₀]
  field_simp
  nlinarith [congrArg (fun x => x * sin (d₀ s)) (d₀_add_sin s)]

lemma initial_le_of_left_deriv {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ U ⊆ Iio t, (𝓝[U] t).NeBot ∧
      ∃ d > 0, HasDerivWithinAt f d U t) : f 0 ≤ f 1 := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf
  rcases ht.1.eq_or_lt with h | h
  · exact h.symm ▸ hmin (right_mem_Icc.mpr zero_le_one)
  obtain ⟨U, hu, hn, d, hpos, hder⟩ := hd t ⟨h, ht.2⟩
  have hd' := (hasDerivWithinAt_iff_tendsto_slope' (fun hx => lt_irrefl t (hu hx))).mp hder
  obtain ⟨y, ⟨hy, hy₀⟩, hp⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds h))).and
    (hd'.eventually (lt_mem_nhds hpos))).exists
  have hyt : y < t := hu hy
  rw [slope_comm, slope_pos_iff_of_le hyt.le] at hp
  exact (hp.not_ge (hmin (show y ∈ Icc (0 : ℝ) 1 from ⟨hy₀.le, hyt.le.trans ht.2⟩))).elim

namespace IsProfileTable
variable (ht : IsProfileTable a 1238 R V Z) (ha : IsCosineRoot a) (hc : c ∈ boxI)
include ht ha hc

private theorem clipAlong {X : ℝ → ℝ} {d : ℝ} {S : Set ℝ} (hn : (𝓝[S] t).NeBot)
    (hX : HasDerivAt X d t) (hx : X t ≤ 204 / 100) :
    ∃ U ⊆ S, (𝓝[U] t).NeBot ∧ ∃ k, Clip R a c (X t) (stripG a c (V c) (X t)) k ∧
      HasDerivWithinAt (stripG a c (V c) ∘ X) (k * d) U t := by
  have hv := ht.regular c hc
  have h := hX.continuousAt.continuousWithinAt (s := S)
  rcases frequently_or_distrib.mp (Eventually.of_forall
    (fun u => le_total (X u) (r0_of a)) : ∀ᶠ u in 𝓝[S] t, _).frequently with hl | hr
  · have he := le_of_tendsto_of_frequently h hl
    refine ⟨S ∩ {u | X u ≤ r0_of a}, inter_subset_left, by
      rw [nhdsWithin_inter']; exact frequently_iff_neBot.mp hl,
      0, Or.inl ⟨he, stripG_eq_zero_of_le hv.1 he, rfl⟩, ?_⟩
    rw [zero_mul]
    exact (hasDerivWithinAt_const _ _ _).congr (fun _ hu => stripG_eq_zero_of_le hv.1 hu.2)
      (stripG_eq_zero_of_le hv.1 he)
  · have he := le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds h hr
    have hb := hx.trans_lt (profileTime_last ha).2
    have hd := stripG_slope_within hv (show X t ∈ Icc _ _ from ⟨he, hb.le⟩)
    refine ⟨S ∩ {u | r0_of a ≤ X u}, inter_subset_left, by
      rw [nhdsWithin_inter']; exact frequently_iff_neBot.mp hr,
      _, Or.inr ⟨he, _, ht.reads hc ⟨he, hb.le⟩, ite_eq_right he.not_gt, rfl⟩, ?_⟩
    have hw : Icc (r0_of a) (profileTime a 1238) ∈ 𝓝[Ici (r0_of a)] (X t) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hb))
    exact (hd.mono_of_mem_nhdsWithin hw).comp t hX.hasDerivWithinAt (fun _ hu => hu.2)

theorem outside (hA : A ∈ walls) (hs : s ∈ Icc 0 1.08) (test : Outside R a c A s b) :
    b ≤ stripGap a c (V c) (A - sin s) s := by
  let G := stripG a c (V c)
  have bounds {u w : ℝ} (hu : u ∈ walls) (hw : w ∈ Icc 0 1.08) :
      u - sin w ≤ 204 / 100 ∧ π - u - sin (d₀ w) ≤ 204 / 100 :=
    ⟨sub_le_self _ (stripMotion hw).1 |>.trans hu.2, by linarith [hu.1, (stripMotion hw).2.1]⟩
  have sample {x : ℝ} (hx : x ≤ 204 / 100) : ∃ d, Clip R a c x (G x) d := by
    obtain ⟨_, _, _, k, hk, _⟩ := ht.clipAlong ha hc (S := Iio 0) inferInstance
      (hasDerivAt_const (0 : ℝ) x) hx
    exact ⟨k, hk⟩
  have pair {u w : ℝ} (hu : u ∈ walls) (hw : w ∈ Icc 0 1.08) :
      ∃ d k, Pair R a c u w (G (u - sin w)) d (G (π - u - sin (d₀ w))) k := by
    obtain ⟨d, hd⟩ := sample (bounds hu hw).1
    obtain ⟨k, hk⟩ := sample (bounds hu hw).2
    exact ⟨d, k, hd, hk⟩
  rw [stripGap, returnY_eq, sub_add_cancel]
  rcases test with direct | ⟨hs₀, m, hm, t, ht₀, mid⟩
  · obtain ⟨_, _, hp⟩ := pair hA hs
    simpa only [ratio_eq_p₀ hs] using (direct _ _ _ _ hp).le
  have hm' := Ioo_subset_Icc_self hm
  obtain ⟨_, _, hp⟩ := pair hm' (Ioo_subset_Icc_self ht₀)
  let U := fun q : ℝ => m + q * (A - m)
  let W := fun q : ℝ => t + q * (s - t)
  let X := fun q => U q - sin (W q)
  let Y := fun q => π - U q - sin (d₀ (W q))
  let J := fun q => G (X q) - 1 + c * cos (X q) - p₀ (W q) * G (Y q)
  let f := fun q => J q - q * (b - J 0)
  suffices f 0 ≤ f 1 by
    simpa only [f, J, X, Y, U, W, one_mul, zero_mul, sub_zero, add_sub_cancel,
      le_sub_iff_add_le] using this
  have hu {q : ℝ} (hq : q ∈ Icc 0 1) : U q ∈ uIcc m A :=
    (convex_Icc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hq
  have hw {q : ℝ} (hq : q ∈ Icc 0 1) : W q ∈ uIcc t s :=
    (convex_Icc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hq
  have hw' {q : ℝ} (hq : q ∈ Icc 0 1) : W q ∈ Ioc 0 1.08 :=
    ordConnected_Ioc.uIcc_subset (Ioo_subset_Ioc_self ht₀) ⟨by linarith, hs.2⟩ (hw hq)
  have data (q : ℝ) (hq : q ∈ Icc 0 1) :
      X q ≤ 204 / 100 ∧ Y q ≤ 204 / 100 ∧
      HasDerivAt X (A - m - cos (W q) * (s - t)) q ∧
      HasDerivAt Y (-(A - m) - cos (d₀ (W q)) * (d₀' (W q) * (s - t))) q ∧
      HasDerivAt (fun z => p₀ (W z)) (p₀' (W q) * (s - t)) q := by
    have hq' := Ioc_subset_Icc_self (hw' hq)
    have hxy := bounds (uIcc_subset_Icc hm' hA (hu hq)) hq'
    have du : HasDerivAt U (A - m) q := by
      simpa only [one_mul] using ((hasDerivAt_id' q).mul_const (A - m)).const_add m
    have dw : HasDerivAt W (s - t) q := by
      simpa only [one_mul] using ((hasDerivAt_id' q).mul_const (s - t)).const_add t
    have dd := (stripMotion hq').2.2
    refine ⟨hxy.1, hxy.2, du.fun_sub dw.sin, (du.const_sub π).fun_sub (dd.comp q dw).sin, ?_⟩
    have hn := (sin_pos_of_pos_of_lt_pi (hw' hq).1 (by linarith [hq'.2, pi_gt_three])).ne'
    have dp : HasDerivAt p₀ (p₀' (W q)) (W q) := by
      refine (dd.sin.div (hasDerivAt_sin _) hn).congr_deriv ?_
      unfold p₀' p₀
      field_simp
    exact dp.comp q dw
  apply initial_le_of_left_deriv
  · have hg := (stripG_pos_lipschitz (r0_le_profileTime _ _) (ht.regular c hc)
      (fun _ h => (ht.bounds hc h).gSlope)).2.continuousOn
    have cg {x : ℝ} (hx : x ≤ 204 / 100) : ContinuousAt G x :=
      hg.continuousAt (Iic_mem_nhds (hx.trans_lt (profileTime_last ha).2))
    intro q hq
    obtain ⟨hx, hy, dx, dy, dp⟩ := data q hq
    exact (((((cg hx).comp dx.continuousAt).sub continuousAt_const).add
      (continuousAt_const.mul dx.cos.continuousAt)).sub
      (dp.continuousAt.mul ((cg hy).comp dy.continuousAt)) |>.sub
      (continuousAt_id.mul continuousAt_const)).continuousWithinAt
  intro q hq
  have h := Ioc_subset_Icc_self hq
  obtain ⟨hx, hy, dx, dy, dp⟩ := data q h
  obtain ⟨S, hS, hn, d, hd, dg⟩ := ht.clipAlong ha hc (S := Iio q) inferInstance dx hx
  obtain ⟨L, hL, hn', k, hk, dk⟩ := ht.clipAlong ha hc hn dy hy
  have lower := mid _ _ _ _ hp _ (hu h) _ (hw h) _ _ _ _ ⟨hd, hk⟩
  have dj := (((dg.mono hL).sub_const 1).fun_add (dx.cos.const_mul c).hasDerivWithinAt).fun_sub
    (dp.hasDerivWithinAt.fun_mul dk)
  refine ⟨L, hL.trans hS, hn', _, ?_, dj.fun_sub ((hasDerivWithinAt_id q L).mul_const (b - J 0))⟩
  dsimp only [Function.comp_apply, J, X, Y, G, U, W] at lower ⊢
  simp only [zero_mul, add_zero]
  linarith only [lower]

end IsProfileTable

theorem EndRegionBounds.closed_strip {M : MatchingRootBounds} {P : ProfileBounds M}
    (cert : EndRegionBounds M P) :
    let w := π - M.x_star - M.y_star
    ∃ V, (∀ c ∈ boxI, IsRegularODE M.a0 c (domExt M.a0) (V c)) ∧
      IsStripContact M.a0 V M.C_circ M.x_star (T_b w) ∧
      returnY M.x_star (T_b w) = M.y_star ∧ d₀ (T_b w) = R_b w ∧ T_b w < T M ∧
      EqOn (V M.C_circ) P.V_ext (domExt M.a0) ∧
      ∀ c ∈ boxI, M.C_circ ≤ c → ∀ x s, s ∈ Icc 0 1.08 → x + sin s ∈ walls →
        1 / 10 ^ 4 * ((x - M.x_star) ^ 2 + (s - T_b w) ^ 2) ≤ stripGap M.a0 c (V c) x s := by
  obtain ⟨rows, bits, hrows, test, _⟩ := cert.checks
  have ha := M.ha0_root
  obtain ⟨V, Z, ht, hv⟩ := (hrows.test ha).exists_profile ha
  obtain ⟨c, x, s, h⟩ := ht.contact ha test (fun d hd => (hv d hd).1)
  obtain ⟨hc, hx, hy, hs, hd, hT, _⟩ :=
    identify_contact h.mem_boxI (hv c h.mem_boxI).1 h.hx h.hs h.zero
  subst c x s
  refine ⟨V, fun d h => (hv d h).1, h, hy, hd, hT, (hv _ h.mem_boxI).2.1 _ P.hV_ext_reg, ?_⟩
  intro d hd' hcd y t ht' hy'
  by_cases hq : (y, t) ∈ stripBox
  · exact h.local_gap hd' hcd hq
  have he := test.exterior d hd' _ hy' t ht' (by rwa [add_sub_cancel_right]) _ _ h.hx h.hs
  simpa only [add_sub_cancel_right] using ht.outside ha hd' hy' ht' he

end DelaunayDirect.EndRegions
