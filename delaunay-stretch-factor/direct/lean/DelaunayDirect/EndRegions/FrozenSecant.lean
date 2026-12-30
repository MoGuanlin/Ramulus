import DelaunayDirect.EndRegions.FrozenPath
import DelaunayDirect.EndRegions.FrozenSupport

noncomputable section
namespace DelaunayDirect.EndRegions
open Filter Real Set Topology

variable {M : MatchingRootBounds} {P : ProfileBounds M} {φ z t s v p : ℝ}

def reflectedRaw (P : ProfileBounds M) (v α : ℝ) :=
  rawSupport M (G P) (π - v) 0 (π - α)

lemma reflectedRaw_eval (P : ProfileBounds M) (φ z : ℝ) (ht : t ∈ Ioc 0 bCap) :
    reflectedRaw P (φ + t) (φ + z * sin t) =
      convertReward M φ z t (z - M.C_circ * cos φ + w P (π - φ) (-z) t) := by
  rw [convertReward_reflect, reflectedRaw, ← sub_sub,
    show π - (φ + z * sin t) = π - φ + -z * sin t by ring]
  exact rawSupport_eval M (G P) (π - φ) (-z) ht

lemma reflectedRaw_le_immediate (P : ProfileBounds M) (φ z : ℝ) (ht : t ∈ Ioc 0 bCap) :
    reflectedRaw P (φ + t) (φ + z * sin t) ≤ convertReward M φ z t (trialReward P φ z t) := by
  rw [reflectedRaw_eval P φ z ht, trialReward_reflect]
  exact convertReward_mono M φ z ht (add_le_add_right (w_le_trialReward P (π - φ) (-z) t) _)

theorem EndRegionBounds.reflectedRaw_neg_one (cert : EndRegionBounds M P)
    (hφ : φ ∈ Icc 0 π) (ht : t ∈ Ioc 0 bCap) :
    reflectedRaw P (φ + t) (φ + -1 * sin t) = K₀ P φ (-1) t := by
  rw [reflectedRaw_eval P φ (-1) ht, neg_neg, w_one P _ ht, K₀, cert.W_neg_one hφ ht]

theorem EndRegionBounds.frozenPath_start_le (cert : EndRegionBounds M P)
    (hs : s ≤ bCap) (he : e p ∈ Ioc 0 s) (hφ : v - e p ∈ Icc 0 π) :
    frozenPath P s v p (e p) ≤ reflectedRaw P v (v - p) := by
  have ht := Ioc_subset_Ioc_right hs he
  have hα := secantLabel_alpha v p ht
  rw [secantLabel_left ht] at hα
  have hlo := frozenSupport_le_K₀ P hs hφ (left_mem_Icc.mpr (by norm_num)) he
  rw [← cert.reflectedRaw_neg_one hφ ht, hα, sub_add_cancel,
    show v - e p - e p = v - 2 * e p by ring] at hlo
  rw [frozenPath_eq]
  exact hlo

namespace IsDelayedWinner
variable (h : IsDelayedWinner P φ z t s)
include h

lemma frozenPath_end :
    frozenPath P s (φ + t) (t - z * sin t) t = K₀ P φ z t := by
  simp only [frozenPath_eq, show φ + t - 2 * t = φ - t by ring,
    show φ + t - (t - z * sin t) = φ + z * sin t by ring]
  exact h.frozenSupport_eq

variable (cert : EndRegionBounds M P)
include cert

theorem frozenPath_increase :
    frozenPath P s (φ + t) (t - z * sin t) (e (t - z * sin t)) <
      frozenPath P s (φ + t) (t - z * sin t) t := by
  obtain ⟨he, _, box⟩ := h.secant_box cert (left_mem_Icc.mpr h.secant_start.2.le)
  refine (cert.frozenPath_start_le h.hs.2 he (Ioo_subset_Icc_self box.phi_mem)).trans_lt ?_
  rw [h.frozenPath_end, show φ + t - (t - z * sin t) = φ + z * sin t by ring]
  exact (reflectedRaw_le_immediate P φ z h.ht).trans_lt
    ((immediate_lt_K₀_iff P φ z h.ht).mpr h.improves)

theorem frozenPath_end_deriv :
    HasDerivAt (frozenPath P s (φ + t) (t - z * sin t)) (-2 * frozenU P φ z s t) t := by
  rw [frozenPath_eq]
  have du := ((hasDerivAt_id' t).const_mul 2).const_sub (φ + t)
  have dv := hasDerivAt_const t (φ + t)
  have da := hasDerivAt_const t (φ + t - (t - z * sin t))
  have hd := h.frozenSupport_deriv cert (U := fun x => φ + t - 2 * x)
    (V := fun _ => φ + t) (A := fun _ => φ + t - (t - z * sin t))
    (by ring) rfl (by ring) du dv da
  exact hd.congr_deriv (by ring)

theorem frozenU_neg : frozenU P φ z s t < 0 := by
  have ht := h.secant_start.2
  have hs := (slope_pos_iff_of_le ht.le).mpr (h.frozenPath_increase cert)
  have hd := (h.frozenPath_strictConvexOn cert).convexOn.slope_le_of_hasDerivAt
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht (h.frozenPath_end_deriv cert)
  linarith only [hs.trans_le hd]

theorem frozenU_nonpos : frozenU P φ z s t ≤ 0 := (h.frozenU_neg cert).le

theorem support : HasFaceSupport P φ z t s :=
  h.support_of_frozenU_nonpos cert (h.frozenU_nonpos cert)

end IsDelayedWinner

theorem EndRegionBounds.face_support (cert : EndRegionBounds M P)
    (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap) :
    ∃ τ ∈ Icc t bCap, (τ = bCap ∨ t < τ) ∧ HasFaceSupport P φ z t τ := by
  rcases (trialReward_le_W P hφ hz ht ⟨le_rfl, ht.2⟩).eq_or_lt with he | hi
  · exact ⟨bCap, right_mem_Icc.mpr ht.2, Or.inl rfl, immediate_support P hφ hz ht he.symm⟩
  obtain ⟨s, h | h⟩ := cert.delayed_winner hφ hz ht hi
  · exact ⟨s, Ioc_subset_Icc_self h.hs, Or.inr h.hs.1, h.support cert⟩
  exact ⟨s, Ioc_subset_Icc_self h.hs, Or.inr h.hs.1,
    HasFaceSupport.reflect P hφ hz ht h.hs.2 (h.support cert)⟩

theorem EndRegionBounds.face_support_along (cert : EndRegionBounds M P)
    {x y θ : ℝ → ℝ} {q du dv dα : ℝ}
    (hx : x q ∈ Icc 0 π) (hy : y q ∈ Icc (-1) 1) (ht : θ q ∈ Ioc 0 bCap)
    (hU : HasDerivAt (fun i => x i - θ i) du q)
    (hV : HasDerivAt (fun i => x i + θ i) dv q)
    (hA : HasDerivAt (fun i => x i + y i * sin (θ i)) dα q)
    (hu : 0 ≤ du) (hv : dv ≤ 0) :
    ∃ (f : ℝ → ℝ) (d : ℝ), d ≤ |dα| ∧ HasDerivAt f d q ∧ f q = K₀ P (x q) (y q) (θ q) ∧
      ∀ᶠ i in 𝓝 q, x i ∈ Icc 0 π → y i ∈ Icc (-1) 1 → θ i ∈ Ioc 0 bCap →
        f i ≤ K₀ P (x i) (y i) (θ i) := by
  obtain ⟨τ, _, hτ, h⟩ := cert.face_support hx hy ht
  obtain ⟨f, d, hd, df, he, hlo⟩ := h.along P hU hV hA hu hv
  refine ⟨f, d, hd, df, he, ?_⟩
  rcases hτ with rfl | hlt
  · exact Eventually.of_forall hlo
  have hc : ContinuousAt θ q := by
    have eq : (fun i => (x i + θ i - (x i - θ i)) / 2) = θ := by funext i; ring
    rw [← eq]
    exact ((hV.fun_sub hU).div_const 2).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds hlt)] with i hi
  exact fun h₁ h₂ h₃ => hlo i h₁ h₂ ⟨h₃.1, hi.le⟩

end DelaunayDirect.EndRegions
