module

public import DelaunayDirect.InitialReading.Secants

@[expose] public section

noncomputable section

namespace DelaunayDirect.InitialReading

open Set Filter WeakPrice.IntegratedErrors
open scoped Topology

variable {t k z : ℝ}

theorem s_pos (τ : ℝ) : 0 < s τ := by unfold s; positivity

theorem l_eq_tau_div_s (ht : t ≠ 0) : l t = tau t / s (tau t) := by
  rw [eq_div_iff (s_pos _).ne', l, w, s, tau]
  have := lam_pos t
  field_simp
  unfold lam
  ring

theorem c_eq_neg_δ_div_s (ht : t ≠ 0) : c t = -δ (tau t) / s (tau t) := by
  rw [eq_div_iff (s_pos _).ne', c, s, δ, tau]
  have := lam_pos t
  field_simp
  unfold lam
  ring

theorem hasDerivAt_tau (ht : t ≠ 0) : HasDerivAt tau (-1 / t ^ 2) t := by
  have h := hasDerivAt_id' t
  exact ((h.const_sub 1).fun_div h ht).congr_deriv (by ring)

theorem w_mul_deriv_tau (ht : t ≠ 0) : w t * deriv tau t = -tau t := by
  rw [(hasDerivAt_tau ht).deriv, w, tau]
  field_simp

private theorem upper_pos (ht : 1 / 2 < t) : 0 < t := lt_trans (by norm_num) ht

private theorem eventually_upper (ht : 1 / 2 < t) (k z : ℝ) :
    ∀ᶠ q : Params in 𝓝 (t, k, z), 1 / 2 < q.1 :=
  continuousAt_const.eventually_lt continuousAt_fst ht

private theorem continuousAt_switch (ht : t ≠ 0) (k z : ℝ) :
    ContinuousAt (fun q : Params => R (tau q.1) q.2.1) (t, k, z) := by
  have h : ContinuousAt (fun q : Params => tau q.1) (t, k, z) :=
    (hasDerivAt_tau ht).continuousAt.comp' continuousAt_fst
  unfold R bias
  fun_prop

private theorem partials_of_eventuallyEq {g F : Params → ℝ} {T K Z : ℝ}
    (ht : t ∈ Ioo 0 1) (hk : k ∈ Ioo (-1) 1) (hz : z ∈ Ioo 0 1)
    (he : g =ᶠ[𝓝 (t, k, z)] F)
    (hT : HasDerivAt (fun a => F (a, k, z)) T t)
    (hK : HasDerivAt (fun a => F (t, a, z)) K k)
    (hZ : HasDerivAt (fun a => F (t, k, a)) Z z) :
    g (t, k, z) = F (t, k, z) ∧ dt g (t, k, z) = T ∧
      dk g (t, k, z) = K ∧ dz g (t, k, z) = Z := by
  have hd {x v : ℝ} (p : ℝ → Params) (hp : Tendsto p (𝓝 x) (𝓝 (t, k, z)))
      (h : HasDerivAt (F ∘ p) v x) : deriv (g ∘ p) x = v :=
    (h.congr_of_eventuallyEq (he.comp_tendsto hp)).deriv
  simp only [dt, dk, dz, lineDeriv, ite_eq_left (mem_Ioo.mp ht), ite_eq_left (mem_Ioo.mp hk),
    ite_eq_left (mem_Ioo.mp hz)]
  refine ⟨he.eq_of_nhds, hd (fun a => (a, k, z)) ?_ hT,
    hd (fun a => (t, a, z)) ?_ hK, hd (fun a => (t, k, a)) ?_ hZ⟩ <;>
    apply ContinuousAt.tendsto <;> fun_prop

namespace InitialNumericCert

variable (C : InitialNumericCert)

theorem fixed_partials (ht : t ∈ Ioo (1 / 2) 1) (hk : k ∈ Ioo (-1) 1)
    (hz : z ∈ Ioo 0 1) (hs : z < R (tau t) k) :
    let τ := tau t
    let y := z / R τ k
    C.g (t, k, z) = z * C.A τ k y ∧
      dt C.g (t, k, z) = y * C.T τ k y * deriv tau t ∧
      dk C.g (t, k, z) = y * C.K τ k y ∧ dz C.g (t, k, z) = C.u τ k y := by
  have ht₀ := upper_pos ht.1
  have hR := (R_pos (tau_mem (Ioo_subset_Icc_self ht)) (Ioo_subset_Icc_self hk)).ne'
  have he : C.g =ᶠ[𝓝 (t, k, z)] fun q => C.f (tau q.1) q.2.1 q.2.2 := by
    have hr := continuousAt_switch ht₀.ne' k z
    filter_upwards [eventually_upper ht.1 k z, continuousAt_snd.snd.eventually_lt hr hs]
      with ⟨a, b, x⟩ ha hx
    rw [C.g_upper ha.le, C.upper_of_le hx.le]
  exact partials_of_eventuallyEq ⟨ht₀, ht.2⟩ hk hz he
    ((C.hasDerivAt_f_tau hR z).comp t (hasDerivAt_tau ht₀.ne').differentiableAt.hasDerivAt)
    (C.hasDerivAt_f_k hR z) (C.hasDerivAt_f_x (tau t) k z)

theorem moving_partials (ht : t ∈ Ioo (1 / 2) 1) (hk : k ∈ Ioo (-1) 1)
    (hz : z ∈ Ioo 0 1) (hs : R (tau t) k < z) :
    let τ := tau t
    let y := (1 - z) / R τ (-k)
    C.g (t, k, z) = k + (1 - z) * C.A τ (-k) y ∧
      dt C.g (t, k, z) = y * C.T τ (-k) y * deriv tau t ∧
      dk C.g (t, k, z) = 1 - y * C.K τ (-k) y ∧ dz C.g (t, k, z) = -C.u τ (-k) y := by
  have ht₀ := upper_pos ht.1
  have hR := (R_pos (tau_mem (Ioo_subset_Icc_self ht)) (neg_mem (Ioo_subset_Icc_self hk))).ne'
  have he : C.g =ᶠ[𝓝 (t, k, z)] fun q => q.2.1 + C.f (tau q.1) (-q.2.1) (1 - q.2.2) := by
    have hr := continuousAt_switch ht₀.ne' k z
    filter_upwards [eventually_upper ht.1 k z, hr.eventually_lt continuousAt_snd.snd hs]
      with ⟨a, b, x⟩ ha hx
    rw [C.g_upper ha.le, upper, ite_eq_right hx.not_ge]
  have hd := (C.hasDerivAt_f_tau hR (1 - z)).comp t
    (hasDerivAt_tau ht₀.ne').differentiableAt.hasDerivAt
  exact partials_of_eventuallyEq ⟨ht₀, ht.2⟩ hk hz he (hd.const_add k)
    (C.hasDerivAt_rev_k hR z) (C.hasDerivAt_rev_x (tau t) k z)

end InitialNumericCert

private theorem s_mul_B_of_dt {g : Params → ℝ} {D : ℝ} (ht : t ≠ 0)
    (hd : dt g (t, k, z) = D * deriv tau t) :
    s (tau t) * B g (t, k, z) =
      -(tau t * s (tau t)) * D -
        δ (tau t) * (g (t, k, z) - k * dk g (t, k, z) - z * dz g (t, k, z)) +
        s (tau t) * dk g (t, k, z) := by
  have hw : w t * dt g (t, k, z) = -tau t * D := by
    rw [hd, mul_comm D, ← mul_assoc, w_mul_deriv_tau ht]
  simp only [B, angular, hw, c_eq_neg_δ_div_s ht]
  rw [mul_add, mul_add, ← mul_assoc (s _) (-δ _ / _), mul_div_cancel₀ _ (s_pos _).ne']
  ring

namespace InitialNumericCert

variable (C : InitialNumericCert)

theorem s_mul_B_fixed (ht : t ∈ Ioo (1 / 2) 1) (hk : k ∈ Ioo (-1) 1)
    (hz : z ∈ Ioo 0 1) (hs : z < R (tau t) k) :
    let τ := tau t
    let y := z / R τ k
    s τ * B C.g (t, k, z) = τ * y * C.vR τ k y := by
  obtain ⟨hf, hd, hK, hu⟩ := C.fixed_partials ht hk hz hs
  have hR := (R_pos (tau_mem (Ioo_subset_Icc_self ht)) (Ioo_subset_Icc_self hk)).ne'
  dsimp only
  rw [s_mul_B_of_dt (upper_pos ht.1).ne' hd, hf, hK, hu, PolynomialData.vR,
    PolynomialData.u, C.K_eq, C.Ay_eq]
  generalize hy : z / R (tau t) k = y
  rw [(div_eq_iff hR).mp hy]
  ring

theorem s_mul_B_moving (ht : t ∈ Ioo (1 / 2) 1) (hk : k ∈ Ioo (-1) 1)
    (hz : z ∈ Ioo 0 1) (hs : R (tau t) k < z) :
    let τ := tau t
    let y := (1 - z) / R τ (-k)
    s τ * B C.g (t, k, z) = C.W τ (-k) y := by
  obtain ⟨hf, hd, hK, hu⟩ := C.moving_partials ht hk hz hs
  have hR := (R_pos (tau_mem (Ioo_subset_Icc_self ht)) (neg_mem (Ioo_subset_Icc_self hk))).ne'
  dsimp only
  rw [s_mul_B_of_dt (upper_pos ht.1).ne' hd, hf, hK, hu, PolynomialData.W, PolynomialData.u]
  generalize hy : (1 - z) / R (tau t) (-k) = y
  have hx := (div_eq_iff hR).mp hy
  rw [show z = 1 - y * R (tau t) (-k) by linarith only [hx]]
  ring

end InitialNumericCert

theorem InCone.scale {a b r m : ℝ} (h : InCone a b r) (hm : 0 ≤ m) :
    InCone (m * a) (m * b) (m * r) := by
  refine ⟨mul_nonneg hm h.1, ?_⟩
  have he : max (m * b) 0 = m * max b 0 := by rw [mul_max_of_nonneg _ _ hm, mul_zero]
  rw [he, mul_pow, mul_pow, ← mul_add, mul_pow, mul_left_comm ((639 / 400 : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)

theorem InCone.neg_left {a b r : ℝ} (h : InCone a b r) : InCone (-a) b r :=
  ⟨h.1, by rw [neg_sq]; exact h.2⟩

private theorem E_eq_zero_of_cone {g : Params → ℝ} (ht : t ≠ 0)
    (h : InCone (tau t * z * dz g (t, k, z)) (s (tau t) * B g (t, k, z)) (tau t * z)) :
    E g (639 / 400) (t, k, z) = 0 := by
  have hs := s_pos (tau t)
  have hc := h.scale (inv_pos.mpr hs).le
  have he : (s (tau t))⁻¹ * (tau t * z) = l t * z := by
    rw [← mul_assoc, inv_mul_eq_div, l_eq_tau_div_s ht]
  rw [← mul_assoc, he, inv_mul_cancel_left₀ hs.ne'] at hc
  simp only [E]
  apply max_eq_right
  rw [sub_nonpos, Real.sqrt_le_iff, mul_pow (l t * z) (639 / 400), mul_comm ((l t * z) ^ 2)]
  exact ⟨mul_nonneg hc.1 (by norm_num), hc.2⟩

namespace InitialNumericCert

variable (C : InitialNumericCert)

private theorem M_eq_zero_of_dt {a y : ℝ} (ht : t ≠ 0) (hq : (tau t, a, y) ∈ Q)
    (hd : dt C.g (t, k, z) = y * C.T (tau t) a y * deriv tau t) :
    M C.g (t, k, z) = 0 := by
  rw [M, hd, (hasDerivAt_tau ht).deriv]
  have hT := mul_nonpos_of_nonneg_of_nonpos hq.2.2.1 (neg_pos.mp (C.neg_T_pos hq)).le
  have hd' : -1 / t ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  exact max_eq_right (neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos hT hd'))

theorem upper_residuals (ht : t ∈ Ioo (1 / 2) 1) (hk : k ∈ Ioo (-1) 1)
    (hz : z ∈ Ioo 0 1) (hs : z ≠ R (tau t) k) :
    E C.g (639 / 400) (t, k, z) = 0 ∧ M C.g (t, k, z) = 0 := by
  have ht₀ := (upper_pos ht.1).ne'
  have hτ := tau_mem (Ioo_subset_Icc_self ht)
  have hk' := Ioo_subset_Icc_self hk
  rcases hs.lt_or_gt with hs | hs
  · have hq := rescale_mem hτ hk' ⟨hz.1.le, hs.le⟩
    obtain ⟨_, hd, _, hu⟩ := C.fixed_partials ht hk hz hs
    refine ⟨E_eq_zero_of_cone ht₀ ?_, C.M_eq_zero_of_dt ht₀ hq hd⟩
    rw [hu, C.s_mul_B_fixed ht hk hz hs]
    have hc := (C.fixed_cone hq).scale (mul_nonneg hτ.1 hq.2.2.1)
    have he : tau t * (z / R (tau t) k) * R (tau t) k = tau t * z := by
      rw [mul_assoc, div_mul_cancel₀ _ (R_pos hτ hk').ne']
    rwa [← mul_assoc, he] at hc
  · have hq := rescale_rev_mem hτ hk' (Ioo_subset_Icc_self hz) hs.le
    obtain ⟨_, hd, _, hu⟩ := C.moving_partials ht hk hz hs
    refine ⟨E_eq_zero_of_cone ht₀ ?_, C.M_eq_zero_of_dt ht₀ hq hd⟩
    rw [hu, C.s_mul_B_moving ht hk hz hs, mul_neg]
    have hc := (C.moving_cone hq).neg_left
    rwa [d, mul_div_cancel₀ _ (R_pos hτ (neg_mem hk')).ne', sub_sub_cancel] at hc

end InitialNumericCert

end DelaunayDirect.InitialReading
