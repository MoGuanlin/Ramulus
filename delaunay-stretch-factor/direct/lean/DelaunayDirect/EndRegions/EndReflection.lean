import DelaunayDirect.EndRegions.TiltMinimum

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

def reflectY (s : PhysState) : PhysState := ⟨π - s.φ, s.t, -s.e, -s.h⟩

def reflectZ (s : PhysState) : PhysState := ⟨s.φ, π - s.t, s.e, -s.h⟩

@[simp] lemma reflectY_reflectY (s : PhysState) : reflectY (reflectY s) = s := by
  simp [reflectY]

@[simp] lemma reflectZ_reflectZ (s : PhysState) : reflectZ (reflectZ s) = s := by
  simp [reflectZ]

lemma reflectZ_reflectY (s : PhysState) :
    reflectZ (reflectY s) = reflectY (reflectZ s) := rfl

variable {s : PhysState} {θ : ℝ}

lemma IsClosedState.reflectY (hs : IsClosedState s) : IsClosedState (reflectY s) := by
  refine ⟨reflect_phi hs.hφ, hs.ht, ?_, ?_⟩
  · simpa only [EndRegions.reflectY, abs_neg] using hs.hd
  · dsimp only [EndRegions.reflectY]
    rw [show π - s.φ + s.t = π - (s.φ - s.t) by ring, sub_sub π s.φ s.t,
      cos_pi_sub, cos_pi_sub]
    exact ⟨neg_le_neg hs.hh.2, neg_le_neg hs.hh.1⟩

lemma IsClosedState.reflectZ (hs : IsClosedState s) : IsClosedState (reflectZ s) := by
  refine ⟨hs.hφ, reflect_phi hs.ht, ?_, ?_⟩
  · simpa only [EndRegions.reflectZ, sin_pi_sub] using hs.hd
  · dsimp only [EndRegions.reflectZ]
    rw [show s.φ + (π - s.t) = s.φ - s.t + π by ring,
      show s.φ - (π - s.t) = s.φ + s.t - π by ring, cos_add_pi, cos_sub_pi]
    exact ⟨neg_le_neg hs.hh.2, neg_le_neg hs.hh.1⟩

lemma tiltLeft_reflectY (s : PhysState) : tiltLeft (reflectY s) = -tiltRight s := by
  change 0 ⊓ (π - s.φ + s.t - π) = -(0 ⊔ (s.φ - s.t))
  rw [neg_sup, neg_zero, show π - s.φ + s.t - π = -(s.φ - s.t) by ring]

lemma tiltRight_reflectY (s : PhysState) : tiltRight (reflectY s) = -tiltLeft s := by
  rw [← reflectY_reflectY s, tiltLeft_reflectY, neg_neg, reflectY_reflectY]

lemma neg_mem_tiltInterval_reflectY : -θ ∈ tiltInterval (reflectY s) ↔ θ ∈ tiltInterval s := by
  rw [tiltInterval, tiltInterval, tiltLeft_reflectY, tiltRight_reflectY, mem_Icc, mem_Icc,
    neg_le_neg_iff, neg_le_neg_iff, and_comm]

lemma tiltInterval_reflectY (s : PhysState) :
    tiltInterval (reflectY s) = (fun θ => -θ) '' tiltInterval s := by
  ext θ
  constructor
  · intro hθ
    exact ⟨-θ, neg_mem_tiltInterval_reflectY.mp (by rwa [neg_neg]), neg_neg θ⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact neg_mem_tiltInterval_reflectY.mpr hθ

variable {M : MatchingRootBounds} (P : ProfileBounds M)

theorem tiltObjective_reflectY (hs : IsClosedState s) (ht : s.t ∈ Ioc 0 (T M))
    (hθ : θ ∈ tiltInterval s) :
    tiltObjective P (reflectY s) (-θ) = tiltObjective P s θ := by
  obtain ⟨hφ, hz, ht'⟩ := hs.tilt_mem_stoppingDomain ht hθ
  unfold tiltObjective
  dsimp only [reflectY]
  rw [show π - s.φ - -θ = π - (s.φ - θ) by ring, neg_div, ← K₀_reflect P hφ hz ht',
    sin_neg, mul_neg M.C_circ s.h, neg_mul_neg]

theorem Kminus_reflectY (hs : IsClosedState s) (ht : s.t ≤ T M) :
    Kminus P (reflectY s) = Kminus P s := by
  rcases hs.ht.1.eq_or_lt with hz | hp
  · rw [Kminus_zero P (s := reflectY s) hz.symm, Kminus_zero P hz.symm]
    simp only [reflectY, sin_pi_sub]
  rw [Kminus_eq_sInf P (s := reflectY s) hp, Kminus_eq_sInf P hp, tiltInterval_reflectY,
    image_image]
  exact congrArg sInf (image_congr (fun _ hθ => tiltObjective_reflectY P hs ⟨hp, ht⟩ hθ))

end DelaunayDirect.EndRegions
