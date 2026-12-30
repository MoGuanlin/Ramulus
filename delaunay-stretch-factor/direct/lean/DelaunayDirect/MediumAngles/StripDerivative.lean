import DelaunayDirect.MediumAngles.SaturationStrip

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {s x y : ℝ}

theorem stripAngle_hasDerivWithinAt (hs : s ∈ Icc 0 stripCap) :
    HasDerivWithinAt stripAngle (stripAngleSlope s (stripAngle s)) (Icc 0 stripCap) s := by
  obtain ⟨hd, he⟩ := stripAngle_spec hs
  have hi := addSinInverse_hasDerivWithinAt stripCap_lt_pi_div_two.le hd
  have ht := (hasDerivAt_id' s).fun_sub (hasDerivAt_sin s)
  have hm : MapsTo (fun r => r - sin r) (Icc 0 stripCap)
      (Icc (0 + sin 0) (stripCap + sin stripCap)) := by
    have h := (add_sin_strictMono.mono (Icc_subset_Icc_right stripCap_lt_pi_div_two.le)).monotoneOn
    intro r hr
    obtain ⟨hf, eq⟩ := stripAngle_spec hr
    dsimp only
    rw [← eq]
    exact ⟨h (left_mem_Icc.mpr (hr.1.trans hr.2)) hf hf.1,
      h hf (right_mem_Icc.mpr (hr.1.trans hr.2)) hf.2⟩
  refine (hi.comp_of_eq s ht.hasDerivWithinAt hm he).congr_deriv ?_
  rw [stripAngleSlope, div_eq_mul_inv, mul_comm]

theorem stripAngle_continuous : ContinuousOn stripAngle (Icc 0 stripCap) :=
  fun _ hs => (stripAngle_hasDerivWithinAt hs).continuousWithinAt

theorem stripRatio_continuous :
    ContinuousOn (fun s => sincRatio s (stripAngle s)) (Icc 0 stripCap) := by
  have hs : ContinuousOn sinc (Icc 0 stripCap) := continuous_sinc.continuousOn
  have hd := continuous_sinc.comp_continuousOn stripAngle_continuous
  exact ((continuousOn_const.sub hs).mul hd).div ((continuousOn_const.add hd).mul hs)
    (fun _ h => (sincRatio_den_pos h (stripAngle_spec h).1).ne')

theorem stripRatio_hasDerivWithinAt (hs : s ∈ Ioc 0 stripCap) :
    HasDerivWithinAt (fun r => sincRatio r (stripAngle r))
      (stripRatioSlope s (stripAngle s)) (Icc 0 stripCap) s := by
  have h := Ioc_subset_Icc_self hs
  have hn := (sin_pos_of_pos_of_lt_pi hs.1 (strip_lt_pi h)).ne'
  have hd := (stripAngle_hasDerivWithinAt h).sin
  have eq : ∀ r ∈ Icc 0 stripCap, sincRatio r (stripAngle r) = sin (stripAngle r) / sin r :=
    fun _ hr => sincRatio_eq hr (stripAngle_spec hr).1 (stripAngle_spec hr).2
  refine ((hd.fun_div (hasDerivAt_sin s).hasDerivWithinAt hn).congr_of_mem eq h).congr_deriv ?_
  rw [stripRatioSlope, eq s h]
  field_simp

variable {M : MatchingRootBounds} (P : ProfileBounds M)

theorem V_ext_hasDerivAt_domExt (hx : x ∈ domExt M.a0) :
    HasDerivAt P.V_ext (deriv P.V_ext x) x := by
  rcases le_or_gt x P.R_zero with h | h
  · exact (V_ext_hasDerivAt P (profile_mem_interior P ⟨hx.1, h⟩)).differentiableAt.hasDerivAt
  have hR := profile_mem_domExt P (right_mem_Icc.mpr (R_mem P).1.le)
  have hp := P.hR_deriv.symm.trans_lt (V_ext_deriv_strictMono P hR hx h)
  exact (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt

theorem stripG_eq_profile (hy : T M ≤ y) : stripG P y = G_of M.C_circ P.V_ext y :=
  ite_eq_right hy.not_gt

theorem stripM_eq_profile (hx : T M ≤ x) : stripM P x = P.V_ext x := by
  rw [stripM, stripG_eq_profile P hx, G_of]
  ring

theorem stripG_hasDerivWithinAt_zero (hy : y ≤ T M) :
    HasDerivWithinAt (stripG P) 0 (Iic (T M)) y :=
  (hasDerivWithinAt_const _ _ _).congr_of_mem (fun _ => stripG_zero P) hy

theorem stripG_hasDerivWithinAt_profile (hy : y ∈ domExt M.a0) :
    HasDerivWithinAt (stripG P) (M.C_circ * sin y + deriv P.V_ext y) (domExt M.a0) y := by
  have hc := ((hasDerivAt_cos y).const_mul M.C_circ).const_sub 1
  have hd := hc.fun_add (V_ext_hasDerivAt_domExt P hy)
  rw [mul_neg, neg_neg] at hd
  exact hd.hasDerivWithinAt.congr_of_mem (fun _ h => stripG_eq_profile P h.1) hy

theorem stripM_hasDerivWithinAt_cos (hx : x ≤ T M) :
    HasDerivWithinAt (stripM P) (-M.C_circ * sin x) (Iic (T M)) x :=
  (B_cos_hasDerivWithinAt P hx).congr_of_mem
    (fun _ h => stripM_eq_B P (h.trans (R_mem P).1.le)) hx

theorem stripM_hasDerivWithinAt_profile (hx : x ∈ domExt M.a0) :
    HasDerivWithinAt (stripM P) (deriv P.V_ext x) (domExt M.a0) x :=
  (V_ext_hasDerivAt_domExt P hx).hasDerivWithinAt.congr_of_mem
    (fun _ h => stripM_eq_profile P h.1) hx

theorem stripG_lipschitzOn : LipschitzOnWith 2 (stripG P) (Iic (204 / 100)) := by
  have hl : LipschitzOnWith 2 (stripG P) (domExt M.a0) := by
    refine (convex_Icc ..).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun r => M.C_circ * sin r + deriv P.V_ext r)
      (fun _ => stripG_hasDerivWithinAt_profile P) ?_
    intro r hr
    obtain ⟨h₁, h₂⟩ := P.hG_deriv_bounds r hr
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_le]
    norm_num
    constructor <;> linarith only [h₁, h₂]
  have hT : T M ≤ 204 / 100 := by linarith only [(T_bounds M).2]
  have hm : MapsTo (fun r => max r (T M)) (Iic (204 / 100)) (domExt M.a0) :=
    fun _ h => ⟨le_max_right .., max_le h hT⟩
  have he : (stripG P ∘ fun r => max r (T M)) = stripG P := by
    funext r
    rw [Function.comp_apply]
    rcases le_total r (T M) with h | h
    · rw [max_eq_right h, stripG_zero P le_rfl, stripG_zero P h]
    rw [max_eq_left h]
  simpa only [id_eq, he, mul_one] using
    hl.comp (LipschitzWith.id.max_const (T M)).lipschitzOnWith hm

theorem stripM_lipschitzOn : LipschitzOnWith 4 (stripM P) (Iic (204 / 100)) := by
  have hl : LipschitzWith 2 (fun x => M.C_circ * cos x - 1) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [sub_sub_sub_cancel_right, ← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (C_pos M)]
    exact mul_le_mul (by norm_num; linarith only [(C_bounds M).2]) (abs_cos_sub_cos_le x y)
      (abs_nonneg _) (by positivity)
  have he : stripM P = fun x => stripG P x + (M.C_circ * cos x - 1) := by
    funext x
    unfold stripM
    ring
  rw [he]
  exact ((stripG_lipschitzOn P).add hl.lipschitzOnWith).weaken (by norm_num)

theorem stripG_continuous : ContinuousOn (stripG P) (Iic (204 / 100)) :=
  (stripG_lipschitzOn P).continuousOn

theorem stripM_continuous : ContinuousOn (stripM P) (Iic (204 / 100)) :=
  (stripM_lipschitzOn P).continuousOn

theorem exteriorExpr_continuous :
    ContinuousOn (fun z : ℝ × ℝ => exteriorExpr P z.1 z.2 (stripAngle z.2))
      (stripBand ×ˢ Icc 0 stripCap) := by
  have hs : MapsTo Prod.snd (stripBand ×ˢ Icc 0 stripCap) (Icc 0 stripCap) := fun _ h => h.2
  have hd := stripAngle_continuous.comp' continuous_snd.continuousOn hs
  have hp := stripRatio_continuous.comp' continuous_snd.continuousOn hs
  have hx := continuous_fst.continuousOn.sub (continuous_sin.comp_continuousOn
    (continuous_snd.continuousOn (s := stripBand ×ˢ Icc 0 stripCap)))
  have hy := ((continuousOn_const (c := π)).sub continuous_fst.continuousOn).sub
    (continuous_sin.comp_continuousOn hd)
  exact ((stripM_continuous P).comp' hx (fun _ h =>
    (strip_arguments_le h.1 h.2 (stripAngle_spec h.2).1).1)).sub
      (hp.mul ((stripG_continuous P).comp' hy (fun _ h =>
        (strip_arguments_le h.1 h.2 (stripAngle_spec h.2).1).2)))

variable {A d m g : ℝ} {X Y : Set ℝ}

theorem exteriorExpr_hasDerivWithinAt_A
    (hm : HasDerivWithinAt (stripM P) m X (A - sin s))
    (hg : HasDerivWithinAt (stripG P) g Y (π - A - sin d)) :
    HasDerivWithinAt (fun a => exteriorExpr P a s d) (exteriorJA s d m g)
      ((fun a => a - sin s) ⁻¹' X ∩ (fun a => π - a - sin d) ⁻¹' Y) A := by
  let S := (fun a => a - sin s) ⁻¹' X ∩ (fun a => π - a - sin d) ⁻¹' Y
  have hi := hasDerivWithinAt_id A S
  have hx := hi.sub_const (sin s)
  have hy := (hi.const_sub π).sub_const (sin d)
  have h₁ := hm.comp A (h := fun a => a - sin s) hx (fun _ h => h.1)
  have h₂ := hg.comp A (h := fun a => π - a - sin d) hy (fun _ h => h.2)
  refine (h₁.fun_sub (h₂.const_mul (sincRatio s d))).congr_deriv ?_
  unfold exteriorJA
  ring

theorem exteriorExpr_hasDerivWithinAt {a σ : ℝ → ℝ} {t u v : ℝ} {S : Set ℝ}
    (hs : HasDerivWithinAt σ v S t) (hσ : MapsTo σ S (Icc 0 stripCap))
    (ht : σ t ∈ Ioc 0 stripCap)
    (hm : HasDerivWithinAt (fun z => stripM P (a z - sin (σ z)))
      (m * (u - cos (σ t) * v)) S t)
    (hg : HasDerivWithinAt (fun z => stripG P (π - a z - sin (stripAngle (σ z))))
      (g * (-u - cos (stripAngle (σ t)) * (stripAngleSlope (σ t) (stripAngle (σ t)) * v))) S t) :
    HasDerivWithinAt (fun z => exteriorExpr P (a z) (σ z) (stripAngle (σ z)))
      (u * exteriorJA (σ t) (stripAngle (σ t)) m g + v * exteriorJS (σ t) (stripAngle (σ t)) m
        (stripG P (π - a t - sin (stripAngle (σ t)))) g) S t := by
  have hp := (stripRatio_hasDerivWithinAt ht).comp t hs hσ
  refine (hm.fun_sub (hp.fun_mul hg)).congr_deriv ?_
  simp only [Function.comp_apply, exteriorJA, exteriorJS]
  ring

theorem exteriorExpr_hasDerivWithinAt_s (hs : s ∈ Ioc 0 stripCap)
    (hm : HasDerivWithinAt (stripM P) m X (A - sin s))
    (hg : HasDerivWithinAt (stripG P) g Y (π - A - sin (stripAngle s))) :
    HasDerivWithinAt (fun r => exteriorExpr P A r (stripAngle r))
      (exteriorJS s (stripAngle s) m (stripG P (π - A - sin (stripAngle s))) g)
      (Icc 0 stripCap ∩ (fun r => A - sin r) ⁻¹' X ∩
        (fun r => π - A - sin (stripAngle r)) ⁻¹' Y) s := by
  let S := Icc 0 stripCap ∩ (fun r => A - sin r) ⁻¹' X ∩
    (fun r => π - A - sin (stripAngle r)) ⁻¹' Y
  have hd := (stripAngle_hasDerivWithinAt (Ioc_subset_Icc_self hs)).mono
    (show S ⊆ Icc 0 stripCap from fun _ h => h.1.1)
  have hx := (hasDerivAt_sin s).hasDerivWithinAt (s := S) |>.const_sub A
  have h₁ := hm.comp s (h := fun r => A - sin r) hx (fun _ h => h.1.2)
  have h₂ := hg.comp s (h := fun r => π - A - sin (stripAngle r))
    (hd.sin.const_sub (π - A)) (fun _ h => h.2)
  refine (exteriorExpr_hasDerivWithinAt P (a := fun _ => A) (m := m) (g := g) (u := 0)
    (hasDerivWithinAt_id s S) (fun _ h => h.1.1) hs
    (h₁.congr_deriv (by simp)) (h₂.congr_deriv (by simp))).congr_deriv ?_
  simp

end

end DelaunayDirect.MediumAngles
