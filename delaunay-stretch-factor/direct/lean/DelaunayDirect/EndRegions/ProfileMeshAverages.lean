import DelaunayDirect.EndRegions.ProfileAverages
import DelaunayDirect.EndRegions.ProfileMeshDependence

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Function Metric Real Set Topology

def profileLinearField (V : ℝ → ℝ → ℝ) (c d r z : ℝ) :=
  profileAverage odeHv V c d r * z + profileAverage odeHc V c d r

lemma profileLinearField_self (V : ℝ → ℝ → ℝ) (c r z : ℝ) :
    profileLinearField V c c r z = profileZp c r (V c r) z := by
  rw [profileLinearField, profileAverage_self, profileAverage_self]
  rfl

namespace IsProfileMeshBox

variable {a t m ρ l u B c d r s : ℝ} {x Z : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    (h : IsProfileMeshBox t m ρ l u B) (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hx : dist (x profileRef) m ≤ ρ)
    (hdx : ∀ e ∈ boxI, HasDerivWithinAt x (Z e) boxI e) (hz : ∀ e ∈ boxI, |Z e| ≤ 40)
    (he : ∀ e ∈ boxI, V e t = x e)
    (hV : ∀ e ∈ boxI, IsIntegralCurveOn (V e) (odeRHS e) (profileCell t))

include h ha ht hx hdx hz he hV

lemma segment_mem (hc : c ∈ boxI) (hd : d ∈ boxI) (hr : r ∈ profileCell t)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    profileSegment V c d r s ∈ boxI ×ˢ profileCell t ×ˢ closedBall m (ρ + 0.0009) := by
  have hv (e : ℝ) (he' : e ∈ boxI) : V e r ∈ closedBall m (ρ + 0.0009) := by
    have hm := h.entry_margin hx hdx hz he'
    rw [← he e he'] at hm
    exact ball_subset_closedBall ((h.tube ha ht he').solution_mem (hV e he') hm hr)
  exact ⟨(convex_Icc _ _).lineMap_mem hc hd hs, hr,
    (convex_closedBall _ _).lineMap_mem (hv c hc) (hv d hd) hs⟩

lemma segment_regular (hc : c ∈ boxI) (hd : d ∈ boxI) (hr : r ∈ profileCell t) :
    MapsTo (profileSegment V c d r) (Icc 0 1) profileRegion := by
  intro s hs
  obtain ⟨h₁, h₂, h₃⟩ := h.segment_mem ha ht hx hdx hz he hV hc hd hr hs
  exact ⟨h.pos _ h₃, regular ha ht h₁ h₂⟩

theorem average_bounds (hc : c ∈ boxI) (hd : d ∈ boxI) (hr : r ∈ profileCell t) :
    |profileAverage odeHv V c d r| ≤ 11 ∧ |profileAverage odeHc V c d r| ≤ 3 := by
  have hs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) := h.segment_mem ha ht hx hdx hz he hV hc hd hr hs
  constructor
  · apply abs_profileAverage_le
    intro s h₀
    obtain ⟨h₁, h₂, h₃⟩ := hs h₀
    exact profileHv_le_eleven (Ioo_subset_Ioo h.lo.le h.hi.le (h.bracket ha ht h₁ h₂ h₃))
  · apply abs_profileAverage_le
    intro s h₀
    obtain ⟨h₁, h₂, h₃⟩ := hs h₀
    exact h.level_bound ha ht h₁ h₂ h₃

theorem average_uniformContinuousOn (hc : c ∈ boxI) ⦃g : ℝ × ℝ × ℝ → ℝ⦄
    (hg : ContinuousOn g profileRegion) :
    UniformContinuousOn (uncurry (profileAverage g V c)) (boxI ×ˢ profileCell t) :=
  profileAverage_uniformContinuousOn isCompact_Icc isCompact_Icc
    (h.solution_uniformContinuousOn ha ht hx hdx hz he hV).continuousOn hc
    (fun _ hd _ hr => h.segment_regular ha ht hx hdx hz he hV hc hd hr) hg

theorem averages_continuousOn (hc : c ∈ boxI) (hd : d ∈ boxI) :
    ContinuousOn (profileAverage odeHv V c d) (profileCell t) ∧
    ContinuousOn (profileAverage odeHc V c d) (profileCell t) := by
  have hu := h.average_uniformContinuousOn ha ht hx hdx hz he hV hc
  exact ⟨(hu odeHv_continuousOn).continuousOn.uncurry_left d hd,
    (hu odeHc_continuousOn).continuousOn.uncurry_left d hd⟩

theorem averages_tendstoUniformlyOn (hc : c ∈ boxI) :
    TendstoUniformlyOn (profileAverage odeHv V c) (fun r => profileHv (odeP c r (V c r)))
      (𝓝[boxI] c) (profileCell t) ∧
    TendstoUniformlyOn (profileAverage odeHc V c) (fun r => profileHc r (odeP c r (V c r)))
      (𝓝[boxI] c) (profileCell t) := by
  have hu := h.average_uniformContinuousOn ha ht hx hdx hz he hV hc
  exact ⟨((hu odeHv_continuousOn).tendstoUniformlyOn hc).congr_right
      (fun r _ => profileAverage_self odeHv V c r),
    ((hu odeHc_continuousOn).tendstoUniformlyOn hc).congr_right
      (fun r _ => profileAverage_self odeHc V c r)⟩

theorem profileQuotient_averaged (hc : c ∈ boxI) (hd : d ∈ boxI) (hne : d ≠ c)
    (hr : r ∈ profileCell t) :
    profileQuotient V c d r = slope x c d +
      ∫ y in t..r, profileLinearField V c d y (profileQuotient V c d y) := by
  rw [profileQuotient_integral (fun _ h' => h.tube ha ht h')
    (fun _ h' => h.entry_margin hx hdx hz h') he hV hc hd hr]
  apply congrArg (slope x c d + ·)
  apply intervalIntegral.integral_congr
  intro y hy
  have hy' := uIcc_subset_Icc (left_mem_Icc.mpr (h.tube ha ht hc).ordered) hr hy
  exact odeRHS_quotient_eq_averages (h.segment_regular ha ht hx hdx hz he hV hc hd hy') hne

end IsProfileMeshBox
end DelaunayDirect.EndRegions
