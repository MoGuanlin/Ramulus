import DelaunayDirect.MediumAngles.FrozenStart

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

private theorem exists_left_mul_le_sub {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (uIcc a b)) :
    ∃ x ∈ uIcc a b, ∀ m, HasDerivWithinAt f m (Icc (min a b) x) x →
      m * (b - a) ≤ f b - f a := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, left_mem_uIcc, fun _ _ => by simp⟩
  let g := fun y => f y * (b - a) - y * (f b - f a)
  have hg : ContinuousOn g (uIcc a b) :=
    (hc.mul continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
  have he : g (max a b) = g (min a b) := by
    have eq : g a = g b := by unfold g; ring
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, eq]
    rwa [max_eq_left h, min_eq_right h]
  have hm : ∃ x ∈ Ioc (min a b) (max a b), IsMinOn g (uIcc a b) x := by
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn nonempty_uIcc hg
    rcases hx.1.eq_or_lt with h | h
    · refine ⟨max a b, ⟨min_lt_max.mpr hab, le_rfl⟩, fun y hy => ?_⟩
      exact (he.trans (congrArg g h)).trans_le (hmin hy)
    exact ⟨x, ⟨h, hx.2⟩, hmin⟩
  obtain ⟨x, hx, hmin⟩ := hm
  refine ⟨x, Ioc_subset_Icc_self hx, fun m hd => ?_⟩
  have dg := (hd.mul_const (b - a)).fun_sub
    ((hasDerivWithinAt_id x _).mul_const (f b - f a))
  rw [one_mul] at dg
  exact sub_nonpos.mp (left_deriv_nonpos_at_min hx hmin dg)

namespace CrossingSigns

variable {M : MatchingRootBounds} (P : ProfileBounds M) (H : CrossingSigns M)
  {r t m z q : ℝ}
include H

theorem frozenS_hasDerivWithinAt_x (t : ℝ) (hr : r ∈ Icc (T M) (F M)) {J : Set ℝ}
    (hJ : J ⊆ Icc (frozenX M (T M)) (frozenX M (F M)))
    (hp : HasDerivWithinAt (frozenSlope P) (kRR M r (d M r) q) J (frozenX M r)) :
    HasDerivWithinAt (fun x => frozenS P x t) (frozenSX P r t q) J (frozenX M r) := by
  have hi := hasDerivWithinAt_id (frozenX M r) J
  have hk := (H.kFrozen_hasDerivWithinAt P hr).mono hJ
  have h₁ := (((hi.sub_const (sin t)).sin.const_mul M.C_circ).sub_const (sin t))
  have h₂ := (hk.const_add (t - P_pi2)).mul_const (cos t)
  have h₃ := (hp.mul_const (sin t)).mul_const (cos t)
  refine ((h₁.fun_add h₂).fun_sub h₃).congr_deriv ?_
  rw [id_eq, frozenSX]
  ring

theorem frozenS_left_x (t : ℝ) (hr : r ∈ Icc (T M) (F M)) :
    ∃ q, IsMidCurvature P r q ∧ HasDerivWithinAt (fun x => frozenS P x t)
      (frozenSX P r t q) (Icc (frozenX M (T M)) (frozenX M r)) (frozenX M r) := by
  have hR := Ioo_subset_Icc_self (R_mem P)
  have hm := H.frozenX_strictMono.monotoneOn
  have sub : Icc (frozenX M (T M)) (frozenX M r) ⊆
      Icc (frozenX M (T M)) (frozenX M (F M)) :=
    Icc_subset_Icc_right (hm hr (right_mem_Icc.mpr (T_lt_F M).le) hr.2)
  rcases le_or_gt r P.R_zero with h | h
  · exact ⟨_, Or.inl ⟨h, rfl⟩, H.frozenS_hasDerivWithinAt_x P t hr sub
      ((H.frozenSlope_derivative_profile P ⟨hr.1, h⟩).mono (Icc_subset_Icc_right (hm hr hR h)))⟩
  refine ⟨_, Or.inr ⟨h.le, rfl⟩, H.frozenS_hasDerivWithinAt_x P t hr sub
    ((H.frozenSlope_derivative_tail P ⟨h.le, hr.2⟩).mono_of_mem_nhdsWithin ?_)⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ici_mem_nhds (H.frozenX_strictMono hR hr h))] with x hx hx'
  exact ⟨hx', (sub hx).2⟩

theorem frozenX_image_uIcc (hm : m ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M)) :
    frozenX M '' uIcc m r = uIcc (frozenX M m) (frozenX M r) := by
  have h := H.frozenX_strictMono.monotoneOn
  rcases le_total m r with hf | hf
  · rw [uIcc_of_le hf, uIcc_of_le (h hm hr hf), H.frozenX_image_Icc hf hm.1 hr.2]
  rw [uIcc_of_ge hf, uIcc_of_ge (h hr hm hf), H.frozenX_image_Icc hf hr.1 hm.2]

theorem frozenS_pos_of_center (hr : r ∈ Icc (T M) (F M)) (hm : m ∈ Icc (T M) (F M))
    (hc : FrozenCenterTest P r t m z) : 0 < frozenS P (frozenX M r) t := by
  have hsub : uIcc (frozenX M m) (frozenX M r) ⊆
      Icc (frozenX M (T M)) (frozenX M (F M)) := by
    rw [← H.frozenX_image_uIcc hm hr, ← H.frozenX_image_Icc (T_lt_F M).le le_rfl le_rfl]
    exact image_mono (uIcc_subset_Icc hm hr)
  have hcx : ContinuousOn (fun x => frozenS P x t) (uIcc (frozenX M m) (frozenX M r)) := by
    have hk := (H.kFrozen_contDiffOn P).continuousOn.mono hsub
    have hp := (H.frozenSlope_continuous P).mono hsub
    unfold frozenS frozenSExpr
    fun_prop
  have hct : ContinuousOn (frozenS P (frozenX M m)) (uIcc z t) :=
    fun _ _ => (frozenS_hasDerivAt P _ _).continuousAt.continuousWithinAt
  obtain ⟨w, hw, htw⟩ := exists_left_mul_le_sub hct
  have ht := htw _ (frozenS_hasDerivAt P _ _).hasDerivWithinAt
  obtain ⟨x, hx, hxx⟩ := exists_left_mul_le_sub hcx
  rw [← H.frozenX_image_uIcc hm hr] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨q, hq, hd⟩ := H.frozenS_left_x P t (uIcc_subset_Icc hm hr hy)
  have hx := hxx _ (hd.mono (Icc_subset_Icc_left (hsub (left_mem_Icc.mpr inf_le_sup)).1))
  have hsign := hc y hy q hq w hw
  rw [← H.kFrozen_eq P hm, ← H.frozenSlope_eq P hm, ← frozenS, ← frozenST] at hsign
  linarith only [hsign, ht, hx]

end CrossingSigns

end

end DelaunayDirect.MediumAngles
