import DelaunayDirect.EndRegions.ProfileGluing
import DelaunayDirect.EndRegions.ProfileUniform

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set
open scoped ContDiff

variable {a b c : ℝ} {U V : ℝ → ℝ} {S : Set (ℝ × ℝ × ℝ)}

theorem profile_unique_Icc (hU : IsIntegralCurveOn U (odeRHS c) (Icc a b))
    (hg : ∀ r ∈ Icc a b, (c, r, U r) ∈ profileRegion)
    (hV : IsIntegralCurveOn V (odeRHS c) (Icc a b)) (he : U a = V a) :
    EqOn U V (Icc a b) := by
  have hc : ContinuousOn (fun r => (c, r, U r)) (Icc a b) :=
    continuousOn_const.prodMk (continuousOn_id.prodMk hU.continuousOn)
  obtain ⟨δ, hδ, step⟩ := profile_uniform_step (isCompact_Icc.image_of_continuousOn hc)
    (image_subset_iff.mpr (fun r hr => hg r hr))
  have hclosed : IsClosed ({r | U r = V r} ∩ Icc a b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq hU.continuousOn hV.continuousOn
  change Icc a b ⊆ {r | U r = V r}
  apply hclosed.Icc_subset_of_forall_mem_nhdsWithin he
  rintro t ⟨het, ht⟩
  change U t = V t at het
  obtain ⟨W, _, _, _, hu⟩ := step (mem_image_of_mem _ (Ico_subset_Icc_self ht))
  let d := min (t + δ) b
  have hd : t < d := lt_min (lt_add_of_pos_right _ hδ) ht.2
  have hsub : Icc t d ⊆ Icc a b := Icc_subset_Icc ht.1 (min_le_right _ _)
  have h := hu d ⟨hd.le, min_le_left _ _⟩
  have h₁ := h U rfl (hU.mono hsub)
  have h₂ := h V het.symm (hV.mono hsub)
  exact Filter.mem_of_superset (Icc_mem_nhdsGT hd) fun _ hr => (h₁ hr).symm.trans (h₂ hr)

theorem regularODE_unique (ha : IsCosineRoot a) (hc : c ∈ boxI)
    (hb : b ≤ 204 / 100 + 1 / 1024)
    (hU : IsRegularODE a c (Icc (r0_of a) b) U)
    (hV : IsRegularODE a c (Icc (r0_of a) b) V) :
    EqOn U V (Icc (r0_of a) b) := by
  apply profile_unique_Icc (c := c) (fun r hr => (hU.2 r hr).2) _
    (fun r hr => (hV.2 r hr).2) (hU.1.trans hV.1.symm)
  intro r hr
  exact ⟨(hU.2 r hr).1, lt_trans (by norm_num : (1 : ℝ) < 1.1)
    (profile_b_lower ha hc ⟨hr.1, hr.2.trans hb⟩)⟩

theorem profile_continue_Ico (hab : a < b) (hS : IsCompact S) (hs : S ⊆ profileRegion)
    (hU : IsIntegralCurveOn U (odeRHS c) (Ico a b))
    (hg : ∀ r ∈ Ico a b, (c, r, U r) ∈ S) :
    ∃ d > b, ∃ V : ℝ → ℝ, EqOn V U (Ico a b) ∧ IsIntegralCurveOn V (odeRHS c) (Icc a d) ∧
      (∀ r ∈ Icc a d, (c, r, V r) ∈ profileRegion) ∧
      ∀ W, W a = U a → IsIntegralCurveOn W (odeRHS c) (Icc a d) → EqOn V W (Icc a d) := by
  obtain ⟨δ, hδ, step⟩ := profile_uniform_step hS hs
  obtain ⟨t, ht, htb⟩ := exists_between (max_lt hab (sub_lt_self b hδ))
  obtain ⟨hat, htδ⟩ := max_lt_iff.mp ht
  have hbd : b < t + δ := sub_lt_iff_lt_add.mp htδ
  obtain ⟨W, he, hW, hreg, hu⟩ := step (hg t ⟨hat.le, htb⟩)
  let V := joinCurve t U W
  have hleft : Icc a t ⊆ Ico a b := fun _ hr => ⟨hr.1, hr.2.trans_lt htb⟩
  have hV : IsIntegralCurveOn V (odeRHS c) (Icc a (t + δ)) :=
    integralCurveOn_join hat.le (htb.trans hbd).le (hU.mono hleft) hW he.symm
  have heq : EqOn V U (Ico a b) := by
    intro r hr
    rcases le_total r t with h | h
    · exact joinCurve_left h
    have hsub : Icc t r ⊆ Ico a b := fun _ hx => ⟨hat.le.trans hx.1, hx.2.trans_lt hr.2⟩
    have he' := hu r ⟨h, (hr.2.trans hbd).le⟩ U rfl (hU.mono hsub)
    exact (joinCurve_right he.symm h).trans (he' (right_mem_Icc.mpr h))
  have hv : ∀ r ∈ Icc a (t + δ), (c, r, V r) ∈ profileRegion := by
    intro r hr
    rcases le_total r t with h | h
    · rw [heq (hleft ⟨hr.1, h⟩)]
      exact hs (hg r (hleft ⟨hr.1, h⟩))
    unfold V
    rw [joinCurve_right he.symm h]
    exact hreg r ⟨h, hr.2⟩
  refine ⟨t + δ, hbd, V, heq, hV, hv, fun Y hy hY => ?_⟩
  exact profile_unique_Icc hV hv hY ((heq (left_mem_Ico.mpr hab)).trans hy.symm)

theorem regularODE_continue (hb : r0_of a < b) (hS : IsCompact S) (hs : S ⊆ profileRegion)
    (hU : IsRegularODE a c (Ico (r0_of a) b) U)
    (hg : ∀ r ∈ Ico (r0_of a) b, (c, r, U r) ∈ S) :
    ∃ d > b, ∃ V : ℝ → ℝ, EqOn V U (Ico (r0_of a) b) ∧
      IsRegularODE a c (Icc (r0_of a) d) V ∧
      (∀ r ∈ Icc (r0_of a) d, 1 < c * sin r) ∧
      ∀ W, IsRegularODE a c (Icc (r0_of a) d) W → EqOn V W (Icc (r0_of a) d) := by
  obtain ⟨d, hd, V, he, hV, hr, hu⟩ := profile_continue_Ico hb hS hs
    (fun r h => (hU.2 r h).2) hg
  exact ⟨d, hd, V, he, ⟨(he (left_mem_Ico.mpr hb)).trans hU.1,
    fun r h => ⟨(hr r h).1, hV r h⟩⟩, fun r h => (hr r h).2,
    fun W hW => hu W (hW.1.trans hU.1.symm) (fun r h => (hW.2 r h).2)⟩

theorem regularODE_continue_closed (hb : r0_of a < b)
    (hU : IsRegularODE a c (Icc (r0_of a) b) U)
    (hs : ∀ r ∈ Icc (r0_of a) b, 1 < c * sin r) :
    ∃ d > b, ∃ V : ℝ → ℝ, EqOn V U (Icc (r0_of a) b) ∧
      IsRegularODE a c (Icc (r0_of a) d) V ∧ ContDiffOn ℝ ∞ V (Icc (r0_of a) d) ∧
      HasDerivAt V (odeRHS c b (U b)) b := by
  have hu : IsIntegralCurveOn U (odeRHS c) (Icc (r0_of a) b) := fun r hr => (hU.2 r hr).2
  have hc : ContinuousOn (fun r => (c, r, U r)) (Icc (r0_of a) b) :=
    continuousOn_const.prodMk (continuousOn_id.prodMk hu.continuousOn)
  have hg (r : ℝ) (hr : r ∈ Icc (r0_of a) b) : (c, r, U r) ∈ profileRegion :=
    ⟨(hU.2 r hr).1, hs r hr⟩
  have hU' : IsRegularODE a c (Ico (r0_of a) b) U :=
    ⟨hU.1, fun r hr => ⟨(hg r (Ico_subset_Icc_self hr)).1, hu.mono Ico_subset_Icc_self r hr⟩⟩
  obtain ⟨d, hd, V, _, hV, hv, _⟩ := regularODE_continue hb
    (isCompact_Icc.image_of_continuousOn hc) (image_subset_iff.mpr hg) hU'
    (fun _ hr => mem_image_of_mem _ (Ico_subset_Icc_self hr))
  have hV' : IsIntegralCurveOn V (odeRHS c) (Icc (r0_of a) d) := fun r hr => (hV.2 r hr).2
  have he := profile_unique_Icc hu hg (hV'.mono (Icc_subset_Icc le_rfl hd.le))
    (hU.1.trans hV.1.symm)
  refine ⟨d, hd, V, he.symm, hV, regularODE_contDiffOn hV (uniqueDiffOn_Icc (hb.trans hd)) hv, ?_⟩
  rw [he (right_mem_Icc.mpr hb.le)]
  exact (hV' b ⟨hb.le, hd.le⟩).hasDerivAt (Icc_mem_nhds hb hd)

end DelaunayDirect.EndRegions
