import DelaunayDirect.EndRegions.ProfileDependence
import DelaunayDirect.EndRegions.ProfileUniform

noncomputable section
namespace DelaunayDirect.EndRegions

open AffineMap DirectModel Function MeasureTheory Real Set

def odeHv (q : ℝ × ℝ × ℝ) := profileHv (odeP q.1 q.2.1 q.2.2)

def odeHc (q : ℝ × ℝ × ℝ) := profileHc q.2.1 (odeP q.1 q.2.1 q.2.2)

lemma odeHv_continuousOn : ContinuousOn odeHv profileRegion :=
  fun _ h => (odeHv_continuousAt h.1 h.2).continuousWithinAt

lemma odeHc_continuousOn : ContinuousOn odeHc profileRegion := by
  rintro ⟨c, r, v⟩ ⟨hv, hb⟩
  apply ContinuousAt.continuousWithinAt
  have hp := (odeP_contDiffAt hv hb).continuousAt
  have hden := (profile_denom_pos (odeP_mem hv hb)).ne'
  unfold odeHc profileHc
  fun_prop (disch := first | exact hden | norm_num)

def profileSegment (V : ℝ → ℝ → ℝ) (c d r s : ℝ) : ℝ × ℝ × ℝ :=
  (lineMap c d s, r, lineMap (V c r) (V d r) s)

def profileAverage (g : ℝ × ℝ × ℝ → ℝ) (V : ℝ → ℝ → ℝ) (c d r : ℝ) :=
  ∫ s in (0 : ℝ)..1, g (profileSegment V c d r s)

variable {V : ℝ → ℝ → ℝ} {c d r s K : ℝ} {g : ℝ × ℝ × ℝ → ℝ}

lemma profileSegment_continuous : Continuous (profileSegment V c d r) := by
  unfold profileSegment
  simp only [lineMap_apply_module, smul_eq_mul]
  fun_prop

lemma profileAverage_self (g : ℝ × ℝ × ℝ → ℝ) (V : ℝ → ℝ → ℝ) (c r : ℝ) :
    profileAverage g V c c r = g (c, r, V c r) := by
  simp [profileAverage, profileSegment, intervalIntegral.integral_const]

lemma abs_profileAverage_le (h : ∀ s ∈ Icc (0 : ℝ) 1, |g (profileSegment V c d r s)| ≤ K) :
    |profileAverage g V c d r| ≤ K := by
  rw [← Real.norm_eq_abs, profileAverage]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) ?_).trans (by simp)
  intro s hs
  rw [Real.norm_eq_abs]
  exact h s (by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hs)

lemma odeRHS_hasDerivAt_segment (h : profileSegment V c d r s ∈ profileRegion) :
    HasDerivAt (fun y : ℝ => odeRHS (lineMap c d y) r (lineMap (V c r) (V d r) y))
      (odeHv (profileSegment V c d r s) * (V d r - V c r) +
       odeHc (profileSegment V c d r s) * (d - c)) s := by
  apply hasDerivWithinAt_univ.mp
  simpa only [profileSegment, odeHv, odeHc, mul_zero, add_zero] using
    odeRHS_hasDerivWithinAt_along (hasDerivWithinAt_lineMap (a := c) (b := d))
      (hasDerivWithinAt_const s univ r) (hasDerivWithinAt_lineMap (a := V c r) (b := V d r))
      h.1 h.2

theorem odeRHS_sub_eq_averages
    (h : MapsTo (profileSegment V c d r) (Icc 0 1) profileRegion) :
    odeRHS d r (V d r) - odeRHS c r (V c r) =
      profileAverage odeHv V c d r * (V d r - V c r) +
      profileAverage odeHc V c d r * (d - c) := by
  have hs : ContinuousOn (profileSegment V c d r) (Icc 0 1) :=
    profileSegment_continuous.continuousOn
  have hv := ((odeHv_continuousOn.comp' hs h).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one).mul_const (V d r - V c r)
  have hc := ((odeHc_continuousOn.comp' hs h).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one).mul_const (d - c)
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => odeRHS_hasDerivAt_segment (h (by rwa [uIcc_of_le zero_le_one] at hs)))
    (hv.add hc)
  rw [intervalIntegral.integral_add hv hc, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const] at hd
  simpa only [lineMap_apply_zero, lineMap_apply_one, profileAverage] using hd.symm

theorem odeRHS_quotient_eq_averages
    (h : MapsTo (profileSegment V c d r) (Icc 0 1) profileRegion) (hne : d ≠ c) :
    (odeRHS d r (V d r) - odeRHS c r (V c r)) / (d - c) =
      profileAverage odeHv V c d r * profileQuotient V c d r + profileAverage odeHc V c d r := by
  rw [odeRHS_sub_eq_averages h, add_div, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne),
    mul_div_assoc, profileQuotient_apply]

private lemma uniformContinuousOn_unitIntegral {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {f : X → ℝ → ℝ}
    (h : UniformContinuousOn (uncurry f) (S ×ˢ Icc 0 1)) :
    UniformContinuousOn (fun x => ∫ s in (0 : ℝ)..1, f x s) S := by
  have hi (x : X) (hx : x ∈ S) : IntervalIntegrable (f x) volume 0 1 :=
    (h.continuousOn.uncurry_left x hx).intervalIntegrable_of_Icc zero_le_one
  refine Metric.uniformContinuousOn_iff_le.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff_le.mp h ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hi x hx) (hi y hy)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans (by simp)
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hs
  rw [← dist_eq_norm]
  exact hu (x, s) ⟨hx, hs'⟩ (y, s) ⟨hy, hs'⟩
    (by rw [Prod.dist_eq, dist_self]; exact max_le hxy hδ.le)

variable {I J : Set ℝ}

lemma profileSegment_continuousOn (hV : ContinuousOn (uncurry V) (I ×ˢ J)) (hc : c ∈ I) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ => profileSegment V c q.1.1 q.1.2 q.2)
      ((I ×ˢ J) ×ˢ Icc 0 1) := by
  let S := (I ×ˢ J) ×ˢ Icc (0 : ℝ) 1
  have h₁ : ContinuousOn (fun q => V c q.1.2) S :=
    (hV.uncurry_left c hc).comp' (s := S) (f := fun q => q.1.2) (by fun_prop) (fun _ h => h.1.2)
  have h₂ : ContinuousOn (fun q => V q.1.1 q.1.2) S :=
    hV.comp' (s := S) (f := Prod.fst) continuous_fst.continuousOn (fun _ h => h.1)
  simp only [profileSegment, lineMap_apply_module, smul_eq_mul]
  have hs : ContinuousOn Prod.snd S := continuous_snd.continuousOn
  refine ContinuousOn.prodMk (by fun_prop) (ContinuousOn.prodMk (by fun_prop) ?_)
  exact ((continuousOn_const.sub hs).mul h₁).add (hs.mul h₂)

theorem profileAverage_uniformContinuousOn (hI : IsCompact I) (hJ : IsCompact J)
    (hV : ContinuousOn (uncurry V) (I ×ˢ J)) (hc : c ∈ I)
    (hreg : ∀ d ∈ I, ∀ r ∈ J, MapsTo (profileSegment V c d r) (Icc 0 1) profileRegion)
    (hg : ContinuousOn g profileRegion) :
    UniformContinuousOn (uncurry (profileAverage g V c)) (I ×ˢ J) := by
  have h := hg.comp' (profileSegment_continuousOn hV hc)
    (fun _ h => hreg _ h.1.1 _ h.1.2 h.2)
  exact uniformContinuousOn_unitIntegral (S := I ×ˢ J)
    (f := fun q s => g (profileSegment V c q.1 q.2 s))
    (((hI.prod hJ).prod isCompact_Icc).uniformContinuousOn_of_continuous h)

end DelaunayDirect.EndRegions
