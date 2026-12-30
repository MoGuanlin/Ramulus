import DelaunayDirect.EndRegions.LabelBounds
import DelaunayDirect.EndRegions.FaceSegment

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set

variable {φ z t φ' z' t' d : ℝ}

lemma mem_stoppingFaceDomain_of_d (hφ : φ ∈ Icc 0 π) (ht : t ∈ Ioc 0 bCap)
    (hd : |d| ≤ sin t) : (φ - t, φ + t, φ + d) ∈ stoppingFaceDomain := by
  have hs := sin_pos_on_cap ht
  refine ⟨(φ, d / sin t, t), ⟨hφ, (label_div_sin_mem_iff hs).mpr hd, ht⟩, ?_⟩
  simp only [faceCoords, div_mul_cancel₀ _ hs.ne']

theorem convex_stoppingFaceDomain : Convex ℝ stoppingFaceDomain := by
  rintro _ ⟨⟨φ, z, t⟩, ⟨hφ, hz, ht⟩, rfl⟩ _ ⟨⟨φ', z', t'⟩, ⟨hφ', hz', ht'⟩, rfl⟩ a b ha hb hab
  have angle {s : ℝ} (hs : s ∈ Ioc 0 bCap) : s ∈ Icc 0 π :=
    ⟨hs.1.le, hs.2.trans (by linarith [bCap_lt_half_pi, pi_pos])⟩
  have hd := abs_label_interpolation (angle ht) (angle ht')
    (abs_label_mul_sin hz (sin_pos_on_cap ht).le)
    (abs_label_mul_sin hz' (sin_pos_on_cap ht').le) ha hb hab
  have hp : a * φ + b * φ' ∈ Icc 0 π := (convex_Icc _ _) hφ hφ' ha hb hab
  have hs : a * t + b * t' ∈ Ioc 0 bCap := (convex_Ioc _ _) ht ht' ha hb hab
  change (a * (φ - t) + b * (φ' - t'), a * (φ + t) + b * (φ' + t'),
    a * (φ + z * sin t) + b * (φ' + z' * sin t')) ∈ stoppingFaceDomain
  convert! mem_stoppingFaceDomain_of_d hp hs hd using 1
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))

variable {M : MatchingRootBounds} {P : ProfileBounds M}

namespace EndRegionBounds
variable (cert : EndRegionBounds M P)
include cert

theorem K₀_face (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap)
    (hφ' : φ' ∈ Icc 0 π) (hz' : z' ∈ Icc (-1) 1) (ht' : t' ∈ Ioc 0 bCap)
    (hu : φ - t ≤ φ' - t') (hv : φ' + t' ≤ φ + t) :
    K₀ P φ' z' t' - K₀ P φ z t ≤ |φ' + z' * sin t' - (φ + z * sin t)| := by
  have hx : faceCoords (φ, z, t) ∈ stoppingFaceDomain := ⟨_, ⟨hφ, hz, ht⟩, rfl⟩
  have hy : faceCoords (φ', z', t') ∈ stoppingFaceDomain := ⟨_, ⟨hφ', hz', ht'⟩, rfl⟩
  have h := cert.K₀_segment (convex_stoppingFaceDomain.segment_subset hx hy) hu hv
  rw [inFaceCoords_eval _ ht', inFaceCoords_eval _ ht] at h
  exact h

theorem W_label_increment (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1)
    (hz' : z' ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap) (h : z ≤ z') :
    0 ≤ W P φ z' t - W P φ z t ∧ W P φ z' t - W P φ z t ≤ z' - z := by
  have h₁ := cert.K₀_face hφ hz ht hφ hz' ht le_rfl le_rfl
  have h₂ := cert.K₀_face hφ hz' ht hφ hz ht le_rfl le_rfl
  have hs := sin_pos_on_cap ht
  have hd := sub_nonneg.mpr (mul_le_mul_of_nonneg_right h hs.le)
  rw [add_sub_add_left_eq_sub, abs_of_nonneg hd] at h₁
  rw [add_sub_add_left_eq_sub, abs_sub_comm, abs_of_nonneg hd] at h₂
  unfold K₀ convertReward at h₁ h₂
  constructor
  · apply nonneg_of_mul_nonneg_left _ hs
    linarith only [h₂]
  · apply le_of_mul_le_mul_right _ hs
    linarith only [h₁]

theorem W_monotone_label (hφ : φ ∈ Icc 0 π) (ht : t ∈ Ioc 0 bCap) :
    MonotoneOn (fun y => W P φ y t) (Icc (-1) 1) :=
  fun _ hz _ hz' h => sub_nonneg.mp (cert.W_label_increment hφ hz hz' ht h).1

theorem lowering_comparisons (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1)
    (hz' : z' ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap) (h : z ≤ z') (g : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    g + D * W P φ z t ≤ g + D * W P φ z' t ∧
    g - D * (z' - z) + D * W P φ z' t ≤ g + D * W P φ z t := by
  obtain ⟨hlo, hhi⟩ := cert.W_label_increment hφ hz hz' ht h
  refine ⟨add_le_add_right (mul_le_mul_of_nonneg_left (sub_nonneg.mp hlo) hD) _, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hhi hD]

theorem W_left (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap)
    (hx : φ ≤ T M) : W P φ z t = 0 := by
  have hu : W P φ z t ≤ W P φ 1 t :=
    cert.W_monotone_label hφ ht hz (right_mem_Icc.mpr (by norm_num)) hz.2
  rw [cert.W_one hφ ht, G_left P hx] at hu
  exact le_antisymm hu ((le_max_left _ _).trans (endpoint_rewards_le_W P hφ hz ht))

theorem W_right (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap)
    (hx : F M ≤ φ) : W P φ z t = z - M.C_circ * cos φ := by
  have h : π - φ ≤ T M := sub_le_comm.mp hx
  rw [W_reflect P hφ hz ht, cert.W_left (reflect_phi hφ) (reflect_label hz) ht h, add_zero]

end EndRegionBounds

theorem W_antitone_trial (P : ProfileBounds M) (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) :
    AntitoneOn (W P φ z) (Ioc 0 bCap) := by
  intro t ht t' ht' h
  obtain ⟨s, hs, he⟩ := (W_isGreatest P hφ hz ht').1
  rw [← he]
  exact trialReward_le_W P hφ hz ht ⟨h.trans hs.1, hs.2⟩

end DelaunayDirect.EndRegions
