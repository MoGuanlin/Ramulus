import DelaunayDirect.EndRegions.ImmediateSlopes

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z t τ : ℝ}

def HasFaceSupport (φ z t τ : ℝ) : Prop :=
  ∃ (S : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ),
    (∀ x ∈ Icc 0 π, ∀ y ∈ Icc (-1) 1, ∀ s ∈ Ioc 0 τ,
      S (x - s) (x + s) (x + y * sin s) ≤ K₀ P x y s) ∧
    S (φ - t) (φ + t) (φ + z * sin t) = K₀ P φ z t ∧
    HasFaceDerivAt S (φ - t) (φ + t) (φ + z * sin t) a b c ∧
    a ≤ 0 ∧ 0 ≤ b ∧ |c| ≤ 1

lemma HasFaceSupport.reflect (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1)
    (ht : t ∈ Ioc 0 bCap) (hτ : τ ≤ bCap) (h : HasFaceSupport P (π - φ) (-z) t τ) :
    HasFaceSupport P φ z t τ := by
  obtain ⟨S, a, b, c, hlo, he, hd, ha, hb, hc⟩ := h
  have hv (x s : ℝ) : π - x + s = π - (x - s) := by ring
  have hα (x y s : ℝ) : π - x + -y * sin s = π - (x + y * sin s) := by ring
  rw [sub_sub, hv, hα] at he hd
  refine ⟨fun u v α => S (π - v) (π - u) (π - α), -b, -a, -c, ?_,
    he.trans (K₀_reflect P hφ hz ht).symm, hd.reflect, neg_nonpos.mpr hb,
    neg_nonneg.mpr ha, by rwa [abs_neg]⟩
  intro x hx y hy s hs
  have h' := hlo _ (reflect_phi hx) _ (reflect_label hy) _ hs
  rwa [sub_sub, hv, hα, ← K₀_reflect P hx hy ⟨hs.1, hs.2.trans hτ⟩] at h'

private lemma support_of_raw_profile {g : ℝ → ℝ} {d : ℝ}
    (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap) (hw : W P φ z t = w P φ z t)
    (hlo : ∀ x ≤ π, g x ≤ G P x) (he : g (r φ z t) = G P (r φ z t))
    (hd : HasDerivAt g d (r φ z t))
    (hu : 1 - M.C_circ * cos (φ - t) + 2 * sin (j z t) * d -
      2 * massWith P (r φ z t) (j z t) d ≤ 0)
    (hm : massWith P (r φ z t) (j z t) d ∈ Icc 0 1) :
    HasFaceSupport P φ z t bCap := by
  refine ⟨rawSupport M g, _, _, _, ?_, ?_, rawSupport_deriv P hz ht he hd, hu, le_rfl,
    abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
  · intro x hx y hy s hs
    rw [rawSupport_eval M g x y hs]
    apply convertReward_mono M x y hs
    have hp := div_pos (sin_pos_on_cap (j_mem hy hs)) (sin_pos_on_cap hs)
    exact (mul_le_mul_of_nonneg_left (hlo _ (r_mem hx hy hs).2) hp.le).trans
      ((le_max_left _ _).trans (b₁_le_W P hx hy hs ⟨le_rfl, hs.2⟩))
  rw [rawSupport_eval M g φ z ht, he, K₀, hw, w]

lemma raw_immediate_support (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1)
    (ht : t ∈ Ioc 0 bCap) (hw : W P φ z t = w P φ z t)
    (hm : m P (r φ z t) (j z t) ≤ 1) : HasFaceSupport P φ z t bCap := by
  have hj := j_mem hz ht
  have hr := (r_mem hφ hz ht).2
  have hf : r φ z t < F M := lt_of_not_ge fun h => hm.not_gt (one_lt_m_above P ⟨h, hr⟩ hj)
  rcases le_or_gt (r φ z t) (T M) with h | h
  · have hu : φ - t ≤ T M := by unfold r at h; linarith [hj.1]
    have hb := B_pos P (x := φ - t) ⟨by linarith [hφ.1, ht.2], hu.trans_lt (cuts M).2.1⟩
    rw [B_left P hu] at hb
    refine support_of_raw_profile P hz ht hw (g := fun _ => 0) (fun _ hx => G_nonneg P hx)
      (G_left P h).symm (hasDerivAt_const _ (0 : ℝ)) ?_ ?_
    · simp only [massWith, G_left P h, mul_zero, add_zero, zero_div, sub_zero]
      linarith
    simp [massWith, G_left P h]
  refine support_of_raw_profile P hz ht hw (g := G P) (fun _ _ => le_rfl) rfl
    (G_hasDerivAt_of_ne P h.ne' hf.ne) ?_ ⟨m_nonneg P hr hj, hm⟩
  have hx : r φ z t ∈ Icc (T M) (F M) := ⟨h.le, hf.le⟩
  have hu := raw_u_nonpos P hx hj
  rw [show r φ z t - j z t = φ - t by rw [r, add_sub_cancel_right], m, Gslope_middle P hx] at hu
  rwa [Gslope_middle P hx]

lemma added_location (ht : t ∈ Ioc 0 bCap) (hm : 1 ≤ m P φ t) :
    T M < φ ∧ 2.1 < φ + t := by
  have h : T M < φ := by
    apply lt_of_not_ge
    intro hle
    rcases hle.eq_or_lt with he | hl
    · subst φ
      exact (m_T_bounds P ht).2.not_ge hm
    rw [m_below P hl] at hm
    norm_num at hm
  refine ⟨h, lt_of_not_ge fun hv => ?_⟩
  have hf : φ ≤ F M := by unfold F; linarith [ht.1, M.hr0_bounds, pi_gt_d4]
  exact (m_lt_one_of_add_le P ⟨h.le, hf⟩ ht hv).not_ge hm

private lemma support_of_added_profile {f : ℝ → ℝ} {d : ℝ}
    (hw : W P φ z t = A₁ P φ z) (hlo : ∀ x ∈ Icc 0 π, f x ≤ B P x)
    (he : f φ = B P φ) (hd : HasDerivAt f d φ)
    (hu : -cos t * f φ + sin t * d ≤ 0)
    (hv : 0 ≤ -1 - M.C_circ * cos (φ + t) + cos t * f φ + sin t * d) :
    HasFaceSupport P φ z t bCap := by
  refine ⟨addedSupport M f, _, _, _, ?_, ?_, addedSupport_deriv M z t hd, hu, hv, by simp⟩
  · intro x hx y hy s hs
    rw [addedSupport_eval]
    apply convertReward_mono M x y hs
    exact (add_le_add_right (hlo x hx) _).trans
      ((le_max_right _ _).trans (b₁_le_W P hx hy hs ⟨le_rfl, hs.2⟩))
  rw [addedSupport_eval, he, K₀, hw, A₁]

lemma added_immediate_support (hφ : φ ∈ Icc 0 π) (ht : t ∈ Ioc 0 bCap)
    (hw : W P φ z t = A₁ P φ z) (hm : 1 ≤ m P φ t) : HasFaceSupport P φ z t bCap := by
  have hl := (added_location P ht hm).1
  rcases lt_or_ge φ (F M) with hf | hf
  · have hx : φ ∈ Icc (T M) (F M) := ⟨hl.le, hf.le⟩
    have hc := cos_pos_on_cap (Ioc_subset_Icc_self ht)
    refine support_of_added_profile P hw (f := B P) (fun _ _ => le_rfl) rfl
      ((B_hasDerivWithinAt P hx).hasDerivAt (Icc_mem_nhds hl hf)) ?_ ?_
    · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (B_bounds P hx).1)
        (mul_nonpos_of_nonneg_of_nonpos (sin_pos_on_cap ht).le (B'_bounds P hx).2)
    rw [← mass_test_middle P hx ht]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hm)
  refine support_of_added_profile P hw (f := fun _ => 0)
    (fun _ hx => B_nonneg P (by unfold bCap; linarith [hx.1])) (B_right P hf).symm
    (hasDerivAt_const _ (0 : ℝ)) (by simp) ?_
  simp only [mul_zero, add_zero]
  linarith [tail_cos_bound P (x := φ + t)
    ⟨hf.trans (le_add_of_nonneg_right ht.1.le), add_le_add hφ.2 ht.2⟩]

lemma first_immediate_support (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1)
    (ht : t ∈ Ioc 0 bCap) (hw : W P φ z t = b₁ P φ z t) : HasFaceSupport P φ z t bCap := by
  rcases b₁_winner P hφ hz ht with ⟨he, hm⟩ | ⟨he, hm⟩
  · exact raw_immediate_support P hφ hz ht (hw.trans he) hm
  exact added_immediate_support P hφ ht (hw.trans he) hm

theorem immediate_support (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1)
    (ht : t ∈ Ioc 0 bCap) (hw : W P φ z t = trialReward P φ z t) :
    HasFaceSupport P φ z t bCap := by
  rcases le_total (z - M.C_circ * cos φ + b₁ P (π - φ) (-z) t) (b₁ P φ z t) with h | h
  · exact first_immediate_support P hφ hz ht (hw.trans (max_eq_left h))
  rw [W_reflect P hφ hz ht, trialReward, max_eq_right h] at hw
  exact HasFaceSupport.reflect P hφ hz ht le_rfl
    (first_immediate_support P (reflect_phi hφ) (reflect_label hz) ht (add_left_cancel hw))

theorem immediate_support_at_cap (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) :
    HasFaceSupport P φ z bCap bCap := by
  have ht : bCap ∈ Ioc 0 bCap := ⟨by unfold bCap; norm_num, le_rfl⟩
  apply immediate_support P hφ hz ht
  obtain ⟨σ, hσ, he⟩ := (W_isGreatest P hφ hz ht).1
  rw [← he, le_antisymm hσ.2 hσ.1]

theorem HasFaceSupport.along {x y s : ℝ → ℝ} {q du dv dα : ℝ}
    (h : HasFaceSupport P (x q) (y q) (s q) τ)
    (hU : HasDerivAt (fun i => x i - s i) du q)
    (hV : HasDerivAt (fun i => x i + s i) dv q)
    (hA : HasDerivAt (fun i => x i + y i * sin (s i)) dα q)
    (hu : 0 ≤ du) (hv : dv ≤ 0) :
    ∃ (f : ℝ → ℝ) (d : ℝ), d ≤ |dα| ∧ HasDerivAt f d q ∧
      f q = K₀ P (x q) (y q) (s q) ∧
      ∀ i, x i ∈ Icc 0 π → y i ∈ Icc (-1) 1 → s i ∈ Ioc 0 τ →
        f i ≤ K₀ P (x i) (y i) (s i) := by
  obtain ⟨S, a, b, c, hlo, he, hd, ha, hb, hc⟩ := h
  refine ⟨fun i => S (x i - s i) (x i + s i) (x i + y i * sin (s i)),
    a * du + b * dv + c * dα, ?_, hd rfl rfl rfl hU hV hA, he,
    fun _ hx hy hs => hlo _ hx _ hy _ hs⟩
  have hc' : c * dα ≤ |dα| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hc
  exact (add_le_of_nonpos_left (add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hu)
    (mul_nonpos_of_nonneg_of_nonpos hb hv))).trans hc'

end DelaunayDirect.EndRegions
