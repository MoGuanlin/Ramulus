import DelaunayDirect.EndRegions.ClosedFace
import DelaunayDirect.EndRegions.StoppingComparison
import DelaunayDirect.EndRegions.TiltApex

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds} {P : ProfileBounds M} {s r : PhysState} {θ : ℝ}

lemma IsClosedFace.tiltInterval_subset (hf : IsClosedFace s r) :
    tiltInterval s ⊆ tiltInterval r :=
  Icc_subset_Icc (min_le_min le_rfl (sub_le_sub hf.uv.2 le_rfl)) (max_le_max le_rfl hf.uv.1)

lemma IsClosedFace.mapsTo_lower (hf : IsClosedFace s r) (hs : s.t ≤ T M) :
    MapsTo (coordsOfState ∘ facePoint s r) (Icc 0 1) (lowerDomain M) := by
  intro q hq
  have h := (hf.split hq).1
  exact ⟨h.dst, h.angle_le.trans hs⟩

lemma Kminus_continuousOn_face (P : ProfileBounds M)
    (hf : IsClosedFace s r) (hs : s.t ≤ T M) :
    ContinuousOn (fun q => Kminus P (facePoint s r q)) (Icc 0 1) :=
  (Kminus_continuousOn P).comp' (continuous_facePoint s r).continuousOn (hf.mapsTo_lower hs)

namespace EndRegionBounds
variable (cert : EndRegionBounds M P)
include cert

theorem tiltObjective_face (hf : IsClosedFace s r) (hs : s.t ≤ T M) (hr : 0 < r.t)
    (hθ : θ ∈ tiltInterval s) :
    tiltObjective P r θ - tiltObjective P s θ ≤ |r.alpha - s.alpha| := by
  obtain ⟨hp, hz, ht⟩ := hf.src.tilt_mem_stoppingDomain ⟨hr.trans_le hf.angle_le, hs⟩ hθ
  obtain ⟨hp', hz', ht'⟩ := hf.dst.tilt_mem_stoppingDomain ⟨hr, hf.angle_le.trans hs⟩
    (hf.tiltInterval_subset hθ)
  have hu : s.φ - θ - s.t ≤ r.φ - θ - r.t := by linarith only [hf.uv.1]
  have hv : r.φ - θ + r.t ≤ s.φ - θ + s.t := by linarith only [hf.uv.2]
  rw [tiltObjective, tiltObjective, hf.height_eq, sub_sub_sub_cancel_right]
  refine (cert.K₀_face hp hz ht hp' hz' ht' hu hv).trans_eq ?_
  rw [div_mul_cancel₀ _ (sin_pos_on_cap ht').ne', div_mul_cancel₀ _ (sin_pos_on_cap ht).ne']
  congr 1
  unfold PhysState.alpha
  ring

theorem Kminus_face_of_pos (hf : IsClosedFace s r) (hs : s.t ≤ T M) (hr : 0 < r.t) :
    Kminus P r - Kminus P s ≤ |r.alpha - s.alpha| := by
  obtain ⟨θ, hθ, _, he⟩ := Kminus_attained P hf.src ⟨hr.trans_le hf.angle_le, hs⟩
  have hmin := Kminus_le_tiltObjective P hf.dst ⟨hr, hf.angle_le.trans hs⟩
    (hf.tiltInterval_subset hθ)
  rw [← he]
  exact (sub_le_sub hmin le_rfl).trans (cert.tiltObjective_face hf hs hr hθ)

theorem Kminus_face (hf : IsClosedFace s r) (hs : s.t ≤ T M) :
    Kminus P r - Kminus P s ≤ |r.alpha - s.alpha| := by
  by_cases hr : 0 < r.t
  · exact cert.Kminus_face_of_pos hf hs hr
  rcases hf.src.ht.1.eq_or_lt with hz | hp
  · simp [hf.eq_of_src_zero hz.symm]
  have hk : ContinuousOn (fun q => Kminus P (facePoint s r q) - Kminus P s) (Icc 0 1) :=
    (Kminus_continuousOn_face P hf hs).sub continuousOn_const
  have ha : Continuous (fun q => |(facePoint s r q).alpha - s.alpha|) := by
    simp_rw [facePoint_alpha]
    fun_prop
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hlim := ((hk 1 h₁).mono Ico_subset_Icc_self).closure_le
    (by rwa [closure_Ico zero_ne_one]) ha.continuousWithinAt
    (fun q hq => cert.Kminus_face_of_pos (hf.split (Ico_subset_Icc_self hq)).1 hs
      (hf.angle_pos hp hq))
  rwa [facePoint_one hf.height_eq] at hlim

end EndRegionBounds
end DelaunayDirect.EndRegions
