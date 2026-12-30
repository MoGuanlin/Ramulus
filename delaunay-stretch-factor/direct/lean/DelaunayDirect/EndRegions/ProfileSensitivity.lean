import DelaunayDirect.EndRegions.ProfileMeshAverages
import DelaunayDirect.EndRegions.ProfileSensitivityBounds

noncomputable section
namespace DelaunayDirect.EndRegions.IsProfileMeshBox

open DirectModel Filter Function Metric ODE Real Set Topology

variable {a t m ρ l u B c d : ℝ} {x Z U : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    (h : IsProfileMeshBox t m ρ l u B) (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hx : dist (x profileRef) m ≤ ρ)
    (hdx : ∀ e ∈ boxI, HasDerivWithinAt x (Z e) boxI e) (hz : ∀ e ∈ boxI, |Z e| ≤ 40)
    (he : ∀ e ∈ boxI, V e t = x e)
    (hV : ∀ e ∈ boxI, IsIntegralCurveOn (V e) (odeRHS e) (profileCell t))

private lemma linear_margin {z : ℝ} (hz : |z| ≤ 40) :
    dist z 0 + 454 * (t + 1 / 1024 - t) < 41 := by
  rw [Real.dist_eq, sub_zero]
  linarith

include h ha ht hx hdx hz he hV

theorem linear_tube (hc : c ∈ boxI) (hd : d ∈ boxI) :
    IsPicardTube (profileLinearField V c d) t (t + 1 / 1024) 0 41 454 11 := by
  refine ⟨by linarith, by norm_num, by norm_num, ?_, ?_, ?_, by linarith⟩
  · obtain ⟨h₁, h₂⟩ := h.averages_continuousOn ha ht hx hdx hz he hV hc hd
    let S := profileCell t ×ˢ closedBall (0 : ℝ) 41
    have hf : MapsTo Prod.fst S (profileCell t) := fun _ hp => hp.1
    exact ((h₁.comp' continuous_fst.continuousOn hf).mul continuous_snd.continuousOn).add
      (h₂.comp' continuous_fst.continuousOn hf)
  · intro r hr z hm
    obtain ⟨h₁, h₂⟩ := h.average_bounds ha ht hx hdx hz he hV hc hd hr
    have hz' : |z| ≤ 41 := by simpa [mem_closedBall, Real.dist_eq] using hm
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (mul_le_mul h₁ hz' (abs_nonneg _) (by norm_num)) h₂).trans (by norm_num)
  · intro r hr z _ w _
    rw [Real.dist_eq, Real.dist_eq, profileLinearField, profileLinearField,
      add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (h.average_bounds ha ht hx hdx hz he hV hc hd hr).1 (abs_nonneg _)

lemma linear_field_close (hc : c ∈ boxI) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[boxI] c, ∀ r ∈ profileCell t, ∀ z ∈ closedBall (0 : ℝ) 41,
      dist (profileLinearField V c c r z) (profileLinearField V c d r z) ≤ 42 * ε := by
  obtain ⟨hv, hq⟩ := h.averages_tendstoUniformlyOn ha ht hx hdx hz he hV hc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv ε hε,
    Metric.tendstoUniformlyOn_iff.mp hq ε hε] with d hd hd' r hr z hm
  have h₁ := hd r hr
  have h₂ := hd' r hr
  rw [Real.dist_eq] at h₁ h₂
  have hz' : |z| ≤ 41 := by simpa [mem_closedBall, Real.dist_eq] using hm
  rw [Real.dist_eq, profileLinearField_self, profileZp, profileLinearField,
    add_sub_add_comm, ← sub_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul h₁.le hz' (abs_nonneg _) hε.le) h₂.le).trans (by linarith)

theorem profileQuotient_tendstoUniformlyOn (hc : c ∈ boxI) (hu : U t = Z c)
    (hU : IsIntegralCurveOn U (profileLinearField V c c) (profileCell t)) :
    TendstoUniformlyOn (profileQuotient V c) U (𝓝[boxI \ {c}] c) (profileCell t) := by
  have hf := h.linear_tube ha ht hx hdx hz he hV hc hc
  have hm := linear_margin (t := t) (hz c hc)
  rw [← hu] at hm
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp (hdx c hc)
  have hδ := h.linear_field_close ha ht hx hdx hz he hV hc (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hs _ (half_pos hε),
    hδ.filter_mono (nhdsWithin_mono c sdiff_subset)] with d hd hs' hδ' r hr
  have hne : d ≠ c := hd.2
  have hQ := profileQuotient_continuousOn (hV c hc).continuousOn (hV d hd.1).continuousOn
  have hQm : MapsTo (profileQuotient V c d) (profileCell t) (closedBall 0 41) := by
    intro y hy
    simpa only [mem_closedBall, Real.dist_eq, sub_zero] using
      h.abs_profileQuotient_le ha ht hx hdx hz he hV hc hd.1 hne hy
  refine (hf.solution_dist_le (ε := ε / 2 + 42 * (ε / 2) * (1 / 1024))
    hU hm hQ hQm ?_ hr).trans_lt ?_
  · intro y hy
    have heq : profileQuotient V c d y =
        picard (profileLinearField V c d) t (slope x c d) (profileQuotient V c d) y :=
      h.profileQuotient_averaged ha ht hx hdx hz he hV hc hd.1 hne hy
    have hg := h.linear_tube ha ht hx hdx hz he hV hc hd.1
    have hp := hf.picard_dist_le_of_field hg (x := U t) (y := slope x c d) hQ hQm hδ' hy
    rw [← heq] at hp
    rw [← hu, dist_comm] at hs'
    exact hp.trans (add_le_add hs'.le
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hy.2) (by positivity)))
  · rw [div_lt_iff₀ (sub_pos.mpr hf.short)]
    linarith

theorem exists_sensitivity :
    ∃ Y : ℝ → ℝ → ℝ, ∀ c ∈ boxI, Y c t = Z c ∧
      IsIntegralCurveOn (Y c) (fun r => profileZp c r (V c r)) (profileCell t) ∧
      ∀ r ∈ profileCell t, HasDerivWithinAt (fun d => V d r) (Y c r) boxI c := by
  have step (c : ℝ) (hc : c ∈ boxI) :=
    (h.linear_tube ha ht hx hdx hz he hV hc hc).exists_solution (linear_margin (hz c hc))
  choose! Y hY using step
  refine ⟨Y, fun c hc => ?_⟩
  obtain ⟨hy, hode, _⟩ := hY c hc
  have hlim := h.profileQuotient_tendstoUniformlyOn ha ht hx hdx hz he hV hc hy hode
  refine ⟨hy, fun r hr => ?_, fun r hr => profile_level_deriv_of_tendstoUniformlyOn hlim hr⟩
  simpa only [profileLinearField_self, profileCell] using hode r hr

omit hz
variable {z zz zp : Set ℝ}

theorem exists_sensitivity_bounds (hs : IsProfileSensitivityBox t l u z zz zp)
    (hz : MapsTo Z boxI z) :
    ∃ Y, (∀ c ∈ boxI, Y c t = Z c) ∧ IsProfileSensitivity V Y t z zz zp := by
  obtain ⟨Y, hY⟩ := h.exists_sensitivity ha ht hx hdx (hs.entry_bound hz) he hV
  have field (c : ℝ) (hc : c ∈ boxI) (r : ℝ) (hr : r ∈ profileCell t) :
      Y c r ∈ zz → profileZp c r (V c r) (Y c r) ∈ zp :=
    hs.field r hr _ (h.solution_mem_bracket ha ht hx hdx he hV (hs.entry_bound hz) hc hr).2 _
  have step (c : ℝ) (hc : c ∈ boxI) :=
    profileCell_first_exit (hY c hc).2.1 (show Y c t ∈ z from (hY c hc).1.symm ▸ hz hc)
      hs.enlarged hs.closed (field c hc) hs.margin
  have mem (c : ℝ) (hc : c ∈ boxI) (r : ℝ) (hr : r ∈ profileCell t) :=
    interior_subset (step c hc r hr).1
  refine ⟨Y, fun c hc => (hY c hc).1, fun c hc => (hY c hc).2.2, fun c hc => (hY c hc).2.1,
    fun c hc r hr => (step c hc r hr).1, fun c hc r hr => field c hc r hr (mem c hc r hr),
    fun c hc r hr => hs.bound _ (mem c hc r hr), ?_⟩
  intro c hc
  simpa only [add_sub_cancel_left] using
    (step c hc _ (right_mem_Icc.mpr (by linarith))).2

end DelaunayDirect.EndRegions.IsProfileMeshBox
