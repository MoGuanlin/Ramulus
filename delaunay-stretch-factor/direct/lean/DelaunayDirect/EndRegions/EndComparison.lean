import DelaunayDirect.EndRegions.CutFace
import DelaunayDirect.EndRegions.CutTrialMargin

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real

variable {s r : PhysState}

theorem IsClosedTrial.split_at_cuts (h : IsClosedTrial s r) {lo hi : ℝ}
    (hl : s.t ≤ lo) (hm : lo ≤ hi) (hu : hi ≤ r.t) :
    ∃ x y : PhysState, x.t = lo ∧ y.t = hi ∧
      IsClosedTrial s x ∧ IsClosedTrial x y ∧ IsClosedTrial y r := by
  cases h with
  | @mk φ z ω a b hp ha _ hb =>
    change a ≤ lo at hl
    change hi ≤ b at hu
    have hlo := ha.trans_le hl
    have hhi := hu.trans_lt hb
    exact ⟨trialPoint φ z ω lo, trialPoint φ z ω hi, rfl, rfl,
      .mk hp ha hl (hm.trans_lt hhi), .mk hp hlo hm hhi, .mk hp (hlo.trans_le hm) hu hb⟩

namespace EndRegionBounds

variable {M : MatchingRootBounds} {P : ProfileBounds M} (cert : EndRegionBounds M P)
include cert

theorem cut_margin : ∃ γ > 0, Cut.TrialMargin P γ ∧ Cut.FaceMargin P γ := by
  obtain ⟨a, ha, ht⟩ := Iend_cut_margin P
  obtain ⟨b, hb, hf⟩ := cert.Kend_cut_margin
  exact ⟨min a b, lt_min ha hb, ht.mono (min_le_left _ _), hf.mono (min_le_right _ _)⟩

theorem Iend_trial_crossing {γ : ℝ} (hγ : Cut.TrialMargin P γ)
    (h : IsClosedTrial s r) (hs : s.t ≤ T M) (hr : F M ≤ r.t) :
    γ ≤ Iend P s - Iend P r := by
  obtain ⟨x, y, hx, hy, hsx, hxy, hyr⟩ := h.split_at_cuts hs (cuts M).2.1.le hr
  exact (hγ hxy hx hy).trans
    (sub_le_sub (cert.Iend_trial_lower hsx hx.le) (cert.Iend_trial_upper hyr hy.ge))

theorem Iend_trial (h : IsClosedTrial s r) (hs : s.t ≤ T M ∨ F M ≤ s.t)
    (hr : r.t ≤ T M ∨ F M ≤ r.t) : Iend P r ≤ Iend P s := by
  rcases hs with hs | hs
  · rcases hr with hr | hr
    · exact cert.Iend_trial_lower h hr
    obtain ⟨_, hpos, hγ⟩ := Iend_cut_margin P
    exact sub_nonneg.mp (hpos.le.trans (cert.Iend_trial_crossing hγ h hs hr))
  exact cert.Iend_trial_upper h hs

theorem Kend_face_crossing (h : IsClosedFace s r) (hs : F M ≤ s.t) (hr : r.t ≤ T M) :
    Kend P r - Kend P s ≤ |r.alpha - s.alpha| := by
  obtain ⟨x, y, hx, hy, hsx, hxy, hyr, hcost⟩ := h.split_at_cuts hr (cuts M).2.1.le hs
  calc
    Kend P r - Kend P s =
        (Kend P x - Kend P s) + (Kend P y - Kend P x) + (Kend P r - Kend P y) := by ring
    _ ≤ |x.alpha - s.alpha| + |y.alpha - x.alpha| + |r.alpha - y.alpha| :=
      add_le_add (add_le_add (cert.Kend_face_upper hsx hx.ge)
        (cert.Kend_face_cuts hxy hx hy)) (cert.Kend_face_lower hyr hy.le)
    _ = _ := hcost

theorem Kend_face (h : IsClosedFace s r) (hs : s.t ≤ T M ∨ F M ≤ s.t)
    (hr : r.t ≤ T M ∨ F M ≤ r.t) : Kend P r - Kend P s ≤ |r.alpha - s.alpha| := by
  rcases hs with hs | hs
  · exact cert.Kend_face_lower h hs
  rcases hr with hr | hr
  · exact cert.Kend_face_crossing h hs hr
  exact cert.Kend_face_upper h hr

theorem Kend_face_fixed_alpha (h : IsClosedFace s r) (hs : s.t ≤ T M ∨ F M ≤ s.t)
    (hr : r.t ≤ T M ∨ F M ≤ r.t) (hα : r.alpha = s.alpha) : Kend P r ≤ Kend P s := by
  simpa only [hα, sub_self, abs_zero, sub_nonpos] using cert.Kend_face h hs hr

end EndRegionBounds
end DelaunayDirect.EndRegions
