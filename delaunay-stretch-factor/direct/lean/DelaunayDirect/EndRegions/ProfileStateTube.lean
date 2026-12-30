import DelaunayDirect.EndRegions.ProfileSensitivityBounds

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Metric Real Set
open scoped Pointwise

variable {a c t r m ρ l u B : ℝ} {H z zz zp : Set ℝ}
    {x Z : ℝ → ℝ} {V Y : ℝ → ℝ → ℝ}

lemma profile_level_increment_mem (hd : ∀ d ∈ boxI, HasDerivWithinAt x (Z d) boxI d)
    (hz : MapsTo Z boxI z) (hc : c ∈ boxI) :
    x c - x profileRef ∈ (boxI - {profileRef}) * z :=
  profile_increment_mem hd (convex_Icc _ _) profileRef_mem hc
    (Set.sub_mem_sub hc (mem_singleton _)) (fun _ hy => hz (uIcc_subset_Icc profileRef_mem hc hy))

theorem IsProfileSensitivity.level_increments (h : IsProfileSensitivity V Y t z zz zp)
    (hr : r ∈ profileCell t) (hv : ∀ d ∈ boxI, 0 < V d r)
    (hb : ∀ d ∈ boxI, 1 < d * sin r) (hc : c ∈ boxI) :
    V c r - V profileRef r ∈ (boxI - {profileRef}) * zz ∧
    odeRHS c r (V c r) - odeRHS profileRef r (V profileRef r) ∈ (boxI - {profileRef}) * zp := by
  have hd (d : ℝ) (hd : d ∈ boxI) := h.level d hd r hr
  exact ⟨profile_level_increment_mem hd (fun d hd' => interior_subset (h.mem d hd' r hr)) hc,
    profile_level_increment_mem (fun d hd' =>
      odeRHS_hasDerivWithinAt_level (hd d hd') (hv d hd') (hb d hd'))
      (fun d hd' => h.slope d hd' r hr) hc⟩

def IsProfileFieldRange (t m ρ l u : ℝ) (H : Set ℝ) : Prop :=
  ∀ c ∈ boxI, ∀ r ∈ profileCell t, ∀ v ∈ closedBall m (ρ + 0.0009), ∀ p ∈ Icc l u,
    profileH v (c * cos r) (c * sin r) p ∈ H

def profileNarrowTube (m ρ : ℝ) (H z : Set ℝ) : Set ℝ :=
  closedBall m ρ + Icc (0 : ℝ) (1 / 1024) * H + (boxI - {profileRef}) * z

namespace IsProfileMeshBox

variable (h : IsProfileMeshBox t m ρ l u B)

include h

theorem narrow_subset (hH : ∀ y ∈ H, |y| ≤ B) (hz : ∀ y ∈ z, |y| ≤ 40) :
    profileNarrowTube m ρ H z ⊆ ball m (ρ + 0.0009) := by
  rintro _ ⟨_, ⟨v, hv, _, ⟨d, hd, y, hy, rfl⟩, rfl⟩,
    _, ⟨_, ⟨c, hc, e, he, rfl⟩, w, hw, rfl⟩, rfl⟩
  rw [mem_singleton_iff] at he
  rw [mem_closedBall, Real.dist_eq] at hv
  rw [mem_ball, Real.dist_eq, he, add_sub_right_comm, add_sub_right_comm v]
  refine (abs_add_le _ _).trans_lt ((add_le_add_left (abs_add_le _ _) _).trans_lt ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg hd.1]
  have h₁ := mul_le_mul hd.2 (hH y hy) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left (hz w hw) (abs_nonneg (c - profileRef))
  linarith only [hv, h₁, h₂, h.margin c hc]

theorem solution_mem_narrow (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hx : dist (x profileRef) m ≤ ρ) (hdx : ∀ d ∈ boxI, HasDerivWithinAt x (Z d) boxI d)
    (he : ∀ d ∈ boxI, V d t = x d)
    (hV : ∀ d ∈ boxI, IsIntegralCurveOn (V d) (odeRHS d) (profileCell t))
    (hs : IsProfileSensitivityBox t l u z zz zp) (hz : MapsTo Z boxI z)
    (hH : IsProfileFieldRange t m ρ l u H) (hc : c ∈ boxI) (hr : r ∈ profileCell t) :
    V c r ∈ profileNarrowTube m ρ H z := by
  have ht₀ : t ∈ profileCell t := left_mem_Icc.mpr (by linarith)
  have hd : V c r - V c t ∈ Icc (0 : ℝ) (1 / 1024) * H := by
    refine profile_increment_mem (g := fun s => odeRHS c s (V c s)) (hV c hc)
      (convex_Icc _ _) ht₀ hr (profileCell_offset hr) ?_
    intro s hseg
    have hs' := uIcc_subset_Icc ht₀ hr hseg
    obtain ⟨hv, hp⟩ := h.solution_mem_bracket ha ht hx hdx he hV (hs.entry_bound hz) hc hs'
    rw [odeRHS_eq_profileH (h.pos _ hv) (regular ha ht hc hs')]
    exact hH c hc s hs' _ hv _ hp
  have heq : V c r = x profileRef + (V c r - V c t) + (x c - x profileRef) := by
    rw [he c hc]
    ring
  rw [heq]
  exact Set.add_mem_add (Set.add_mem_add (mem_closedBall.mpr hx) hd)
    (profile_level_increment_mem hdx hz hc)

end IsProfileMeshBox
end DelaunayDirect.EndRegions
