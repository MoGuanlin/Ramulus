import DelaunayDirect.MediumAngles.FrozenCenter
import DelaunayDirect.MediumAngles.TrialTilt

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r t : ℝ}

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem frozenST_fixed_hasDerivWithinAt {l u q : ℝ}
    (hl : r₁ M ≤ l) (hu : u ≤ F M) (hr : r ∈ Icc l u)
    (hp : HasDerivWithinAt (frozenSlope P) (kRR M r (d M r) q)
      (Icc (frozenX M l) (frozenX M u)) (frozenX M r)) :
    HasDerivWithinAt (fun y => frozenST P (y + M.a0) (T M))
      (fixedStartSlope P r q) (Icc l u) r := by
  have h₀ := H.r₁_mem.1.le.trans hl
  have sub : Icc l u ⊆ Icc (T M) (F M) := Icc_subset_Icc h₀ hu
  have hx : MapsTo (fun y => y + M.a0) (Icc l u) (Icc (frozenX M l) (frozenX M u)) := by
    rw [← H.frozenX_image_Icc (hr.1.trans hr.2) h₀ hu]
    intro y hy
    exact ⟨y, hy, by rw [frozenX, H.d_fixed (hl.trans hy.1), sin_T]⟩
  have hsub : Icc (frozenX M l) (frozenX M u) ⊆ Icc (frozenX M (T M)) (frozenX M (F M)) := by
    rw [← H.frozenX_image_Icc (hr.1.trans hr.2) h₀ hu,
      ← H.frozenX_image_Icc (T_lt_F M).le le_rfl le_rfl]
    exact image_mono sub
  have hk := (H.kFrozen_hasDerivWithinAt P (sub hr)).mono hsub
  have he : frozenX M r = r + M.a0 := by rw [frozenX, H.d_fixed (hl.trans hr.1), sin_T]
  rw [he, H.d_fixed (hl.trans hr.1)] at hk hp
  have hi : HasDerivWithinAt (fun y => y + M.a0) 1 (Icc l u) r :=
    ((hasDerivAt_id' r).add_const M.a0).hasDerivWithinAt
  have h₁ := (hi.sub_const (sin (T M))).cos.const_mul (-M.C_circ * cos (T M))
  have hv := hk.comp r (h := fun y => y + M.a0) hi hx
  have hs := hp.comp r (h := fun y => y + M.a0) hi hx
  have h₂ := (hv.const_add (T M - P_pi2)).const_mul (sin (T M))
  have h₃ := hs.mul_const (cos (T M) ^ 2 - sin (T M) ^ 2)
  refine ((h₁.fun_sub h₂).fun_sub h₃).congr_deriv ?_
  simp only [fixedStartSlope, cos_two_mul', sin_T, add_sub_cancel_right]
  ring

theorem frozenST_fixed_profile (hr : r ∈ Icc (r₁ M) P.R_zero) :
    HasDerivWithinAt (fun y => frozenST P (y + M.a0) (T M))
      (fixedStartSlope P r (deriv (deriv P.V_ext) r)) (Icc (r₁ M) P.R_zero) r := by
  have h := H.frozenX_strictMono.monotoneOn (left_mem_Icc.mpr (T_lt_F M).le)
    (Ioo_subset_Icc_self H.r₁_mem) H.r₁_mem.1.le
  exact H.frozenST_fixed_hasDerivWithinAt P le_rfl (R_mem P).2.le hr
    ((H.frozenSlope_derivative_profile P ⟨H.r₁_mem.1.le.trans hr.1, hr.2⟩).mono
      (Icc_subset_Icc_left h))

theorem frozenST_fixed_tail (hr : r ∈ Icc P.R_zero (F M)) :
    HasDerivWithinAt (fun y => frozenST P (y + M.a0) (T M))
      (fixedStartSlope P r (tailCurvature P)) (Icc P.R_zero (F M)) r :=
  H.frozenST_fixed_hasDerivWithinAt P
    (H.free_mem_profile P (right_mem_Icc.mpr H.r₁_mem.1.le)).2 le_rfl hr
    (H.frozenSlope_derivative_tail P hr)

theorem frozenST_fixed_continuous :
    ContinuousOn (fun y => frozenST P (y + M.a0) (T M)) (Icc (r₁ M) (F M)) := by
  have h := (H.free_mem_profile P (right_mem_Icc.mpr H.r₁_mem.1.le)).2
  rw [← Icc_union_Icc_eq_Icc h (R_mem P).2.le]
  exact ContinuousOn.union_of_isClosed
    (fun _ hr => (H.frozenST_fixed_profile P hr).continuousWithinAt)
    (fun _ hr => (H.frozenST_fixed_tail P hr).continuousWithinAt) isClosed_Icc isClosed_Icc

theorem frozenST_fixed_nonneg (N : FrozenSigns P) (hr : r ∈ Icc (r₁ M) (F M)) :
    0 ≤ frozenST P (r + M.a0) (T M) := by
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMinOn ⟨r, hr⟩ (H.frozenST_fixed_continuous P)
  by_contra! hn
  have hneg : frozenST P (y + M.a0) (T M) < 0 := lt_of_le_of_lt (hm hr) hn
  have hlt : r₁ M < y := hy.1.lt_of_ne (by
    rintro rfl
    exact (H.frozenST_r₁ P).not_lt hneg)
  have hd : ∃ q, IsMidCurvature P y q ∧ HasDerivWithinAt
      (fun v => frozenST P (v + M.a0) (T M)) (fixedStartSlope P y q) (Icc (r₁ M) y) y := by
    rcases le_or_gt y P.R_zero with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩,
        (H.frozenST_fixed_profile P ⟨hy.1, h⟩).mono (Icc_subset_Icc_right h)⟩
    refine ⟨_, Or.inr ⟨h.le, rfl⟩,
      (H.frozenST_fixed_tail P ⟨h.le, hy.2⟩).mono_of_mem_nhdsWithin ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h)] with v hv hv'
    exact ⟨hv', hv.2.trans hy.2⟩
  obtain ⟨q, hq, hd⟩ := hd
  have hs := (N.fixed y hy q hq).resolve_right
    (left_deriv_nonpos_at_min ⟨hlt, hy.2⟩ hm hd).not_gt
  have hy' := Icc_subset_Icc_left H.r₁_mem.1.le hy
  have hk := H.kFrozen_eq P hy'
  have hp := H.frozenSlope_eq P hy'
  rw [frozenX, H.d_fixed hy.1, sin_T] at hk hp
  rw [frozenST, hk, hp] at hneg
  exact hneg.not_ge hs.le

theorem frozenST_start_nonneg (N : FrozenSigns P) (hr : r ∈ Icc (T M) (F M)) :
    0 ≤ frozenST P (frozenX M r) (d M r) := by
  rcases le_total r (r₁ M) with h | h
  · exact (H.frozenST_start_free P ⟨hr.1, h⟩).ge
  rw [frozenX, H.d_fixed h, sin_T]
  exact H.frozenST_fixed_nonneg P N ⟨h, hr.2⟩

end CrossingSigns

def frozenSTT (x t : ℝ) : ℝ :=
  frozenSTTExpr M.C_circ x t (kFrozen P x) (frozenSlope P x)

theorem frozenST_hasDerivAt (x t : ℝ) :
    HasDerivAt (frozenST P x) (frozenSTT P x t) t := by
  have hs := hasDerivAt_sin t
  have hc := hasDerivAt_cos t
  have h₁ := (hc.const_mul (-M.C_circ)).fun_mul (hs.const_sub x).cos
  have h₂ := hs.fun_mul (((hasDerivAt_id' t).sub_const P_pi2).add_const (kFrozen P x))
  have h₃ := ((hc.pow 2).fun_sub (hs.pow 2)).const_mul (frozenSlope P x)
  refine ((h₁.fun_sub h₂).fun_sub h₃).congr_deriv ?_
  unfold frozenSTT frozenSTTExpr
  ring

theorem frozenS_nonneg_of_curvature {x a : ℝ} (hat : a ≤ t)
    (hs : 0 ≤ frozenS P x a) (hp : 0 ≤ frozenST P x a)
    (hq : ∀ w ∈ Icc a t, 0 < frozenSTT P x w) : 0 ≤ frozenS P x t := by
  have hm : StrictMonoOn (frozenST P x) (Icc a t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun w _ => (frozenST_hasDerivAt P x w).continuousAt.continuousWithinAt) ?_
    intro w hw
    rw [(frozenST_hasDerivAt P x w).deriv]
    exact hq w (interior_subset hw)
  have hn : MonotoneOn (frozenS P x) (Icc a t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun w _ => (frozenS_hasDerivAt P x w).continuousAt.continuousWithinAt)
      (fun w _ => (frozenS_hasDerivAt P x w).hasDerivWithinAt) ?_
    intro w hw
    have hw' := interior_subset hw
    exact hp.trans (hm.monotoneOn (left_mem_Icc.mpr hat) hw' hw'.1)
  exact hs.trans (hn (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat) hat)

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem frozenS_nonneg (N : FrozenSigns P) (hr : r ∈ Icc (T M) (F M))
    (ht : t ∈ Icc (d M r) (π - b M)) : 0 ≤ frozenS P (frozenX M r) t := by
  rcases N.frozen r hr t ht with ⟨_, hq⟩ | hs | ⟨m, hm, z, hc⟩
  · refine frozenS_nonneg_of_curvature P ht.1 (H.frozenS_start_nonneg P hr)
      (H.frozenST_start_nonneg P N hr) ?_
    intro w hw
    rw [frozenSTT, H.kFrozen_eq P hr, H.frozenSlope_eq P hr]
    exact hq w hw
  · rw [frozenS, H.kFrozen_eq P hr, H.frozenSlope_eq P hr]
    exact hs.le
  exact (H.frozenS_pos_of_center P hr hm hc).le

theorem WTrial_tilt_limsup_nonpos (N : FrozenSigns P) {φ u x : ℝ} (hφ : φ ∈ Icc 0 π)
    (ht : t ∈ Icc (T M) (π - b M)) (hx : x ∈ trialX M t)
    (hm : trialCandidate P φ u t x = WTrial P φ u t)
    (hu : x = F M + M.a0 → P_pi2 ≤ t) (hl : x = T M + sin (b M) → t < P_pi2) :
    limsup (fun w => (slope (WTrial P φ u) t w : EReal)) (𝓝[>] t) ≤ 0 := by
  have he := sub_add_cancel x (sin t)
  have ha := trialX_tilt_eventually ht (r := x - sin t) (by rwa [he])
    (by rwa [he]) (by rwa [he])
  rw [trialX, ← H.clippedX_image ht.1] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine (H.WTrial_tilt_limsup P φ u ht hy (he.trans hxy.symm) (by rwa [he]) ha).trans ?_
  apply EReal.coe_nonpos.mpr
  refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (add_nonneg (rawLoss_nonneg (C_pos M).le hφ _) ?_)) (sq_nonneg _)
  split_ifs with h
  · exact le_rfl
  exact H.frozenS_nonneg P N hy ⟨le_of_not_gt h, ht.2⟩

end CrossingSigns

end

end DelaunayDirect.MediumAngles
