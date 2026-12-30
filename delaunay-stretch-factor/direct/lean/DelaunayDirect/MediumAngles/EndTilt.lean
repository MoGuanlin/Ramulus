import DelaunayDirect.MediumAngles.EndMinimum
import DelaunayDirect.MediumAngles.PolynomialFace

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ t h r u : ℝ}

def tiltInterval (φ t : ℝ) : Set ℝ := Icc (min 0 (φ + t - π)) (max 0 (φ - t))

theorem zero_mem_tiltInterval (φ t : ℝ) : 0 ∈ tiltInterval φ t :=
  ⟨min_le_left .., le_max_left ..⟩

theorem tiltInterval_image (φ t : ℝ) :
    (fun θ => φ - θ) '' tiltInterval φ t = Icc (min t φ) (max (π - t) φ) := by
  rw [tiltInterval, image_const_sub_Icc, sub_sup, sub_inf,
    sub_zero, sub_sub_cancel, show φ - (φ + t - π) = π - t by ring,
    min_comm, max_comm]

theorem tilt_shift_mem (hc : ClosedAngles φ t h) {θ : ℝ} (hθ : θ ∈ tiltInterval φ t) :
    φ - θ ∈ Icc 0 π := by
  have hr := mem_image_of_mem (fun y => φ - y) hθ
  rw [tiltInterval_image] at hr
  exact Icc_subset_Icc (le_min hc.2.1.1 hc.1.1)
    (max_le (sub_le_self _ hc.2.1.1) hc.1.2) hr

def endTiltCost (M : MatchingRootBounds) (w : ℝ → ℝ) (φ t h θ : ℝ) : ℝ :=
  untiltedK M.C_circ (φ - θ) 1 t (w (φ - θ)) - M.C_circ * h * sin θ

def endCost (φ t h r : ℝ) : ℝ := k P r t - M.C_circ * h * sin (φ - r)

theorem endTiltCost_image (hc : ClosedAngles φ t h) {w : ℝ → ℝ}
    (hw : EqOn w (G P) (Icc 0 π)) :
    endTiltCost M w φ t h '' tiltInterval φ t =
      endCost P φ t h '' Icc (min t φ) (max (π - t) φ) := by
  rw [← tiltInterval_image, image_image]
  apply image_congr
  intro θ hθ
  rw [endTiltCost, hw (tilt_shift_mem hc hθ), untiltedK_saturation, endCost, sub_sub_cancel]

theorem endCost_hasDerivWithinAt (φ t h : ℝ) {J : Set ℝ} {p : ℝ}
    (hp : HasDerivWithinAt (B P) p J r) :
    HasDerivWithinAt (endCost P φ t h)
      (kR M r t p + M.C_circ * h * cos (φ - r)) J r := by
  have hd := ((hasDerivAt_id' r).const_sub φ).sin.const_mul (M.C_circ * h)
  exact ((k_hasDerivWithinAt_r P hp t).fun_sub hd.hasDerivWithinAt).congr_deriv (by ring)

theorem endCost_left_deriv (φ t h : ℝ) (hr : r ≤ T M) :
    HasDerivWithinAt (endCost P φ t h)
      (M.C_circ * (-cos (r - t) + h * cos (φ - r))) (Iic (T M)) r := by
  refine (endCost_hasDerivWithinAt P φ t h (B_cos_hasDerivWithinAt P hr)).congr_deriv ?_
  rw [kR, cos_add, cos_sub r t]
  ring

theorem endCost_right_deriv (φ t h : ℝ) (hr : F M ≤ r) :
    HasDerivWithinAt (endCost P φ t h)
      (M.C_circ * (-cos (r + t) + h * cos (φ - r))) (Ici (F M)) r := by
  refine (endCost_hasDerivWithinAt P φ t h (B_zero_hasDerivWithinAt P hr)).congr_deriv ?_
  unfold kR
  ring

theorem endCost_left_sign (hc : ClosedAngles φ t h) (ht : t ≤ P_pi2) (hr : r ∈ Icc φ t) :
    -cos (r - t) + h * cos (φ - r) ≤ 0 := by
  obtain ⟨⟨hφ, _⟩, ⟨_, htπ⟩, _, hu⟩ := hc
  obtain ⟨hl, hr⟩ := hr
  unfold P_pi2 at ht
  have hc₁ : 0 ≤ cos (φ - r) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc₂ : 0 ≤ cos (φ - t) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [add_comm, ← sub_eq_add_neg, sub_nonpos]
  calc
    _ ≤ cos (φ - t) * cos (φ - r) := mul_le_mul_of_nonneg_right hu hc₁
    _ ≤ cos (φ - t) := mul_le_of_le_one_right hc₂ (cos_le_one _)
    _ ≤ cos (r - t) := by
      rw [← cos_neg (φ - t), ← cos_neg (r - t), neg_sub, neg_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hr)
        ((sub_le_self _ hφ).trans htπ) (sub_le_sub_left hl _)

theorem endCost_right_sign (hc : ClosedAngles φ t h) (ht : t ≤ P_pi2)
    (hr : r ∈ Icc (π - t) φ) : 0 ≤ -cos (r + t) + h * cos (φ - r) := by
  obtain ⟨⟨_, hφ⟩, ⟨_, htπ⟩, hl, _⟩ := hc
  obtain ⟨ha, hb⟩ := hr
  unfold P_pi2 at ht
  have hc₁ : 0 ≤ cos (φ - r) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc₂ : cos (φ + t) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  rw [add_comm, ← sub_eq_add_neg, sub_nonneg]
  calc
    cos (r + t) ≤ cos (φ + t) := by
      have hm := cos_le_cos_of_nonneg_of_le_pi (x := r + t - π) (y := φ + t - π)
        (by linarith) (by linarith) (by linarith)
      rwa [cos_sub_pi, cos_sub_pi, neg_le_neg_iff] at hm
    _ ≤ cos (φ + t) * cos (φ - r) := le_mul_of_le_one_right hc₂ (cos_le_one _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hl hc₁

theorem endCost_antitone_left (hc : ClosedAngles φ t h) (ht : t ∈ Ioc 0 (T M)) :
    AntitoneOn (endCost P φ t h) (Icc φ t) := by
  have hsub : Icc φ t ⊆ Iic (T M) := fun _ hy => hy.2.trans ht.2
  have hd (r : ℝ) (hr : r ∈ Icc φ t) :=
    (endCost_left_deriv P φ t h (hsub hr)).mono hsub
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
    (f' := fun r => M.C_circ * (-cos (r - t) + h * cos (φ - r)))
    (fun r hr => (hd r hr).continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).mono interior_subset)
    (fun _ hr => mul_nonpos_of_nonneg_of_nonpos (C_pos M).le
      (endCost_left_sign hc (end_acute ht).2.le (interior_subset hr)))

theorem endCost_mono_right (hc : ClosedAngles φ t h) (ht : t ∈ Ioc 0 (T M)) :
    MonotoneOn (endCost P φ t h) (Icc (π - t) φ) := by
  have hsub : Icc (π - t) φ ⊆ Ici (F M) := fun _ hy => (sub_le_sub_left ht.2 π).trans hy.1
  have hd (r : ℝ) (hr : r ∈ Icc (π - t) φ) :=
    (endCost_right_deriv P φ t h (hsub hr)).mono hsub
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (f' := fun r => M.C_circ * (-cos (r + t) + h * cos (φ - r)))
    (fun r hr => (hd r hr).continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).mono interior_subset)
    (fun _ hr => mul_nonneg (C_pos M).le
      (endCost_right_sign hc (end_acute ht).2.le (interior_subset hr)))

theorem KEnd_isLeast_wide (hc : ClosedAngles φ t h) (ht : t ∈ Ioc 0 (T M)) :
    IsLeast (endCost P φ t h '' Icc (min t φ) (max (π - t) φ)) (KEnd P φ t h) := by
  have hm : IsLeast (endCost P φ t h '' Icc t (π - t)) (KEnd P φ t h) :=
    KEnd_isLeast P φ h (end_acute ht).2.le
  have hle {y : ℝ} (hy : y ∈ Icc t (π - t)) : KEnd P φ t h ≤ endCost P φ t h y :=
    hm.2 (mem_image_of_mem _ hy)
  have hne : t ≤ π - t := ht.2.trans ((T_lt_F M).le.trans (sub_le_sub_left ht.2 π))
  refine ⟨image_mono (Icc_subset_Icc (min_le_left ..) (le_max_left ..)) hm.1, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  rcases lt_or_ge r t with hl | hl
  · have hφ := (min_le_iff.mp hr.1).resolve_left hl.not_ge
    exact (hle (left_mem_Icc.mpr hne)).trans (endCost_antitone_left P hc ht
      ⟨hφ, hl.le⟩ (right_mem_Icc.mpr (hφ.trans hl.le)) hl.le)
  rcases le_or_gt r (π - t) with hu | hu
  · exact hle ⟨hl, hu⟩
  have hφ := (le_max_iff.mp hr.2).resolve_left hu.not_ge
  exact (hle (right_mem_Icc.mpr hne)).trans (endCost_mono_right P hc ht
    (left_mem_Icc.mpr (hu.le.trans hφ)) ⟨hu.le, hφ⟩ hu.le)

theorem KEnd_isLeast_tilt (hc : ClosedAngles φ t h) (ht : t ∈ Ioc 0 (T M))
    {w : ℝ → ℝ} (hw : EqOn w (G P) (Icc 0 π)) :
    IsLeast (endTiltCost M w φ t h '' tiltInterval φ t) (KEnd P φ t h) := by
  rw [endTiltCost_image P hc hw]
  exact KEnd_isLeast_wide P hc ht

theorem KEnd_eq_tilt (hc : ClosedAngles φ t h) (ht : t ∈ Ioc 0 (T M)) :
    KEnd P φ t h = sInf (endTiltCost M (G P) φ t h '' tiltInterval φ t) :=
  (KEnd_isLeast_tilt P hc ht (w := G P) (fun _ _ => rfl)).csInf_eq.symm

def trialOmega (φ u : ℝ) : ℝ := u / sin φ

theorem trialOmega_horizontal (u : ℝ) (hφ : φ = 0 ∨ φ = π) : trialOmega φ u = 0 := by
  rcases hφ with rfl | rfl <;> simp [trialOmega]

theorem trialOmega_spec (hu : |u| ≤ sin φ) :
    |trialOmega φ u| ≤ 1 ∧ trialOmega φ u * sin φ = u := by
  rcases ((abs_nonneg _).trans hu).eq_or_lt with hz | hs
  · have hu₀ := abs_nonpos_iff.mp (hu.trans hz.ge)
    simp [trialOmega, hu₀]
  rw [trialOmega, abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul, div_mul_cancel₀ _ hs.ne']
  exact ⟨hu, rfl⟩

theorem trialOmega_height {p : PhysState} (hc : ClosedAngles p.φ p.t p.h) (hs : 0 < sin p.t) :
    p.h = cos p.φ * cos p.t + trialOmega p.φ (trialU p) * sin p.φ * sin p.t := by
  rw [(trialOmega_spec (abs_trialU_le hc hs)).2, mul_comm (cos p.φ), mul_comm (trialU p),
    height_trialU hs.ne']

theorem ClosedTrial.exists_omega {p q : PhysState} (hf : ClosedTrial p q) :
    ∃ ω : ℝ, |ω| ≤ 1 ∧ (p.φ = 0 ∨ p.φ = π → ω = 0) ∧
      p.h = cos p.φ * cos p.t + ω * sin p.φ * sin p.t ∧
      q.h = cos q.φ * cos q.t + ω * sin q.φ * sin q.t := by
  obtain ⟨hp, hq, ht, htq, hπ, hφ, _, hu⟩ := hf
  have sp := sin_pos_of_pos_of_lt_pi ht (htq.trans_lt hπ)
  have sq := sin_pos_of_pos_of_lt_pi (ht.trans_le htq) hπ
  have hc := ((closedPriced_iff p).mp hp).1
  refine ⟨trialOmega p.φ (trialU p), (trialOmega_spec (abs_trialU_le hc sp)).1,
    trialOmega_horizontal _, trialOmega_height hc sp, ?_⟩
  rw [hφ, hu]
  exact trialOmega_height ((closedPriced_iff q).mp hq).1 sq

end

end DelaunayDirect.MediumAngles
