import DelaunayDirect.EndRegions.SaturationCore
import DelaunayDirect.EndRegions.StoppingPrice

noncomputable section
namespace DelaunayDirect.EndRegions
open DirectModel Real Set

variable {M : MatchingRootBounds} {P : ProfileBounds M} {x s z t : ℝ}

lemma returnY_mem_tail (hx : x ∈ Icc P.R_zero (F M)) (hs : s ∈ Icc 0 bCap) :
    returnY x s ∈ Icc (-bCap) (π - P.R_zero) := by
  unfold returnY
  exact ⟨by linarith [hx.2, (cuts M).2.2, (returnWidth_mem_closed hs).2],
    by linarith [hx.1, (returnWidth_mem_closed hs).1]⟩

lemma reflected_raw_convex (P : ProfileBounds M) (hs : s ∈ Icc 0 bCap) :
    ConvexOn ℝ (Icc P.R_zero (F M)) (fun x => p₀ s * G P (returnY x s)) := by
  apply ConvexOn.smul (f := fun x => G P (returnY x s)) (p₀_nonneg hs)
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have he : returnY (a • x + b • y) s = a • returnY x s + b • returnY y s := by
    simp only [returnY, smul_eq_mul]
    linear_combination (returnWidth s - π) * hab
  dsimp only
  rw [he]
  exact (G_convex P).2 (returnY_mem_tail hx hs) (returnY_mem_tail hy hs) ha hb hab

lemma saturation_above_F (P : ProfileBounds M) (hx : F M ≤ x) (hs : s ∈ Icc 0 bCap) :
    p₀ s * G P (returnY x s) = B P x := by
  have hy : returnY x s ≤ T M := by
    unfold F at hx
    unfold returnY
    linarith [(returnWidth_mem_closed hs).1]
  rw [G_left P hy, mul_zero, B_right P hx]

lemma EndRegionBounds.saturation_quad (cert : EndRegionBounds M P)
    (hx : x ∈ Icc P.R_zero (F M)) (hs : s ∈ Icc 0 bCap) :
    p₀ s * G P (returnY x s) ≤ B P x := by
  have hR := cert.saturation_core ⟨(pi_div_two_pos.trans (half_pi_lt_R P)).le, le_rfl⟩ hs
  have hF := saturation_above_F P le_rfl hs
  have h := (reflected_raw_convex P hs).sub (B_concave_quad P)
  exact sub_nonpos.mp ((h.le_on_segment (left_mem_Icc.mpr (R_lt_F P).le)
    (right_mem_Icc.mpr (R_lt_F P).le) (Icc_subset_segment hx)).trans
      (max_le (sub_nonpos.mpr hR) (sub_nonpos.mpr hF.le)))

theorem EndRegionBounds.saturation_raw (cert : EndRegionBounds M P)
    (hx : x ∈ Icc 0 π) (hs : s ∈ Icc 0 bCap) :
    p₀ s * G P (returnY x s) ≤ B P x := by
  rcases le_total x P.R_zero with hr | hr
  · exact cert.saturation_core ⟨hx.1, hr⟩ hs
  rcases le_total x (F M) with hf | hf
  · exact cert.saturation_quad ⟨hr, hf⟩ hs
  exact (saturation_above_F P hf hs).le

private lemma growth_of_slope {a b c : ℝ} {f d : ℝ → ℝ}
    (hd : ∀ y ∈ Icc a b, HasDerivWithinAt f (d y) (Icc a b) y)
    (hc : ∀ y ∈ Icc a b, c ≤ d y) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → c * (y - x) ≤ f y - f x := by
  refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
    (fun y hy => (hd y hy).continuousWithinAt)
    (fun y hy => ((hd y (interior_subset hy)).mono interior_subset).differentiableWithinAt) ?_
  intro y hy
  rw [((hd y (interior_subset hy)).hasDerivAt (mem_interior_iff_mem_nhds.mp hy)).deriv]
  exact hc y (interior_subset hy)

lemma G_lower (P : ProfileBounds M) (hx : x ∈ Icc (T M) (F M)) :
    0.95 * (x - T M) ≤ G P x := by
  have h := growth_of_slope (fun _ hy => G_hasDerivWithinAt P hy)
    (fun _ hy => (G'_bounds P hy).1.le) _ (left_mem_Icc.mpr (cuts M).2.1.le) x hx hx.1
  rwa [G_left P le_rfl, sub_zero] at h

lemma B_quad_upper (P : ProfileBounds M) (hx : x ∈ Icc P.R_zero (F M)) :
    B P x ≤ 0.013 * (F M - x) := by
  have sub := Icc_subset_Icc (T_lt_R P).le (le_refl (F M))
  have h := growth_of_slope (fun _ hy => (B_hasDerivWithinAt P (sub hy)).mono sub)
    (fun _ hy => (B'_quad_bounds P hy).1.le) x hx _ (right_mem_Icc.mpr (R_lt_F P).le) hx.2
  rw [B_right P le_rfl] at h
  linarith

theorem B_reflect_le_G (P : ProfileBounds M) (x : ℝ) : B P (π - x) ≤ G P x := by
  rcases le_total x (T M) with ht | ht
  · rw [G_left P ht, B_right P (show F M ≤ π - x from sub_le_sub le_rfl ht)]
  rcases le_total (F M) x with hf | hf
  · rw [G_right P hf, B_left P (show π - x ≤ T M by unfold F at hf; linarith), cos_pi_sub]
    linarith
  have hg := G_lower P ⟨ht, hf⟩
  have hu : π - x ≤ F M := sub_le_sub le_rfl ht
  rcases le_total x (π - P.R_zero) with hr | hr
  · have hb := B_quad_upper P (x := π - x) ⟨by linarith, hu⟩
    unfold F at hb
    linarith
  have hb := (B_bounds P (x := π - x) ⟨by unfold F at hf; linarith, hu⟩).2
  have hw := quad_width P
  unfold F at hw
  linarith

lemma A₁_reflect (P : ProfileBounds M) (x z : ℝ) :
    z - M.C_circ * cos x + A₁ P (π - x) (-z) = B P (π - x) := by
  rw [A₁, cos_pi_sub]
  ring

theorem EndRegionBounds.trialReward_one (cert : EndRegionBounds M P)
    (hx : x ∈ Icc 0 π) (hs : s ∈ Ioc 0 bCap) : trialReward P x 1 s = G P x := by
  rw [trialReward, b₁_one P x hs, b₁, add_max, A₁_reflect]
  apply max_eq_left
  refine max_le ?_ (B_reflect_le_G P x)
  have h := cert.saturation_raw hx (Ioc_subset_Icc_self hs)
  rw [returnY_eq_r] at h
  exact add_le_add_right h _

theorem EndRegionBounds.trialReward_neg_one (cert : EndRegionBounds M P)
    (hx : x ∈ Icc 0 π) (hs : s ∈ Ioc 0 bCap) :
    trialReward P x (-1) s = -1 - M.C_circ * cos x + G P (π - x) := by
  rw [trialReward_reflect, neg_neg, cert.trialReward_one (reflect_phi hx) hs]

theorem EndRegionBounds.W_one (cert : EndRegionBounds M P)
    (hx : x ∈ Icc 0 π) (ht : t ∈ Ioc 0 bCap) : W P x 1 t = G P x := by
  obtain ⟨s, hs, he⟩ := (W_isGreatest P hx (right_mem_Icc.mpr (by norm_num)) ht).1
  exact he.symm.trans (cert.trialReward_one hx ⟨ht.1.trans_le hs.1, hs.2⟩)

theorem EndRegionBounds.W_neg_one (cert : EndRegionBounds M P)
    (hx : x ∈ Icc 0 π) (ht : t ∈ Ioc 0 bCap) :
    W P x (-1) t = -1 - M.C_circ * cos x + G P (π - x) := by
  rw [W_reflect P hx (left_mem_Icc.mpr (by norm_num)) ht, neg_neg, cert.W_one (reflect_phi hx) ht]

theorem EndRegionBounds.W_eq_trialReward_of_saturated (cert : EndRegionBounds M P)
    (hx : x ∈ Icc 0 π) (hz : z = -1 ∨ z = 1) (ht : t ∈ Ioc 0 bCap) (hs : s ∈ Ioc 0 bCap) :
    W P x z t = trialReward P x z s := by
  rcases hz with rfl | rfl
  · rw [cert.W_neg_one hx ht, cert.trialReward_neg_one hx hs]
  rw [cert.W_one hx ht, cert.trialReward_one hx hs]

theorem endpoint_rewards_le_W (P : ProfileBounds M) (hx : x ∈ Icc 0 π)
    (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap) :
    max 0 (z - M.C_circ * cos x) ≤ W P x z t := by
  have nonneg {y u : ℝ} (hy : y ∈ Icc 0 π) (hu : u ∈ Icc (-1) 1) : 0 ≤ W P y u t :=
    (w_nonneg P hy hu ht).trans ((le_max_left _ _).trans (b₁_le_W P hy hu ht ⟨le_rfl, ht.2⟩))
  refine max_le (nonneg hx hz) ?_
  rw [W_reflect P hx hz ht]
  exact le_add_of_nonneg_right (nonneg (reflect_phi hx) (reflect_label hz))

end DelaunayDirect.EndRegions
