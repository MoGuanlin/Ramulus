import DelaunayDirect.EndRegions.CutPrice
import DelaunayDirect.EndRegions.EndFace

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds} {P : ProfileBounds M} {s r : PhysState} {c₂ γ δ : ℝ}

namespace Cut

lemma common_tilt (hs : IsClosedState s) (ht : s.t = T M) :
    s.alpha - P_pi2 ∈ tiltInterval s ∧ s.e / sin (T M) ∈ Icc (-1) 1 ∧
      s.φ - (s.alpha - P_pi2) + s.e / sin (T M) * sin (T M) = P_pi2 := by
  have ha := sin_pos_on_cap (T_mem_cap M)
  have hz := (label_div_sin_mem_iff ha).mpr (show |s.e| ≤ sin (T M) by rw [← ht]; exact hs.hd)
  have hα : s.φ - (s.alpha - P_pi2) + s.e / sin (T M) * sin (T M) = P_pi2 := by
    rw [div_mul_cancel₀ _ ha.ne', PhysState.alpha]
    ring
  refine ⟨mem_tiltInterval_iff.mpr ?_, hz, hα⟩
  rw [ht]
  exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (phi_mem hz hα)

lemma PriceBound.Kminus_le (hb : PriceBound P c₂) (hs : IsClosedState s) (ht : s.t = T M) :
    Kminus P s ≤ -c₂ * sin (T M) * (1 - |s.e / sin s.t|) -
      M.C_circ * s.h * sin (s.alpha - P_pi2) := by
  obtain ⟨hθ, hz, hα⟩ := common_tilt hs ht
  have ht' : s.t ∈ Ioc 0 (T M) := ⟨(SignedTable.T_pos M).trans_eq ht.symm, ht.le⟩
  refine (Kminus_le_tiltObjective P hs ht' hθ).trans ?_
  rw [tiltObjective, ht]
  exact sub_le_sub (hb _ _ hz hα) le_rfl

def FaceMargin (P : ProfileBounds M) (γ : ℝ) : Prop :=
  ∀ ⦃s r : PhysState⦄, IsClosedFace s r → s.t = F M → r.t = T M → r.alpha = s.alpha →
    γ * (2 - |s.e / sin s.t| - |r.e / sin r.t|) ≤ Kend P s - Kend P r

theorem PriceBound.faceMargin (hb : PriceBound P c₂) : FaceMargin P (c₂ * sin (T M)) := by
  intro s r hf hs hr hα
  have hz : (reflectZ s).t = T M := by simp [reflectZ, hs, F]
  have h₁ := hb.Kminus_le hf.src.reflectZ hz
  have h₂ := hb.Kminus_le hf.dst hr
  rw [reflectZ_alpha, show (reflectZ s).h = -s.h from rfl,
    show (reflectZ s).e = s.e from rfl, show (reflectZ s).t = π - s.t from rfl,
    sin_pi_sub] at h₁
  rw [hα, ← hf.height_eq] at h₂
  rw [Kend_upper P hs.ge, Kplus, Kend_lower P hr.le]
  linarith only [h₁, h₂]

lemma FaceMargin.mono (h : FaceMargin P γ) (hle : δ ≤ γ) : FaceMargin P δ := by
  intro s r hf hs hr hα
  refine le_trans (mul_le_mul_of_nonneg_right hle ?_) (h hf hs hr hα)
  have ha := sin_pos_on_cap (T_mem_cap M)
  have hs' : 0 < sin s.t := by rw [hs, F, sin_pi_sub]; exact ha
  have hr' : 0 < sin r.t := by rw [hr]; exact ha
  linarith only [abs_le.mpr ((label_div_sin_mem_iff hs').mpr hf.src.hd),
    abs_le.mpr ((label_div_sin_mem_iff hr').mpr hf.dst.hd)]

end Cut

namespace EndRegionBounds

variable (cert : EndRegionBounds M P)
include cert

theorem Kend_cut_margin : ∃ γ > 0, Cut.FaceMargin P γ := by
  obtain ⟨c₂, hc₂, hb⟩ := cert.K₀_cut_bound
  exact ⟨_, mul_pos hc₂ (sin_pos_on_cap (Cut.T_mem_cap M)), hb.faceMargin⟩

theorem Kend_cut_fixed_alpha (hf : IsClosedFace s r) (hs : s.t = F M) (hr : r.t = T M)
    (hα : r.alpha = s.alpha) : Kend P r ≤ Kend P s := by
  obtain ⟨γ, hγ, h⟩ := cert.Kend_cut_margin
  simpa only [zero_mul, sub_nonneg] using h.mono hγ.le hf hs hr hα

end EndRegionBounds
end DelaunayDirect.EndRegions
