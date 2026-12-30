import DelaunayDirect.EndRegions.StripMinimum

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Function Real Set

def stripMin (a : ℝ) (V : ℝ → ℝ → ℝ) (c : ℝ) :=
  sInf (uncurry (stripGap a c (V c)) '' stripBox)

def stripJc (Z : ℝ → ℝ) (x s : ℝ) :=
  Z x - p₀ s * (Z (returnY x s) - cos (returnY x s))

variable {a c x s : ℝ} {V Z : ℝ → ℝ → ℝ}

lemma stripMin_eq_of_isMinOn (hp : (x, s) ∈ stripBox)
    (hmin : IsMinOn (uncurry (stripGap a c (V c))) stripBox (x, s)) :
    stripMin a V c = stripGap a c (V c) x s := by
  apply IsLeast.csInf_eq
  refine ⟨⟨(x, s), hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact isMinOn_iff.mp hmin q hq

variable (ha : IsCosineRoot a)
  (hV : ∀ c ∈ boxI, DifferentiableOn ℝ (V c) (Ioo (r0_of a) (135 / 100)))
  (hZ : ∀ c ∈ boxI, ∀ r ∈ Ioo (r0_of a) (135 / 100),
    HasDerivWithinAt (fun b => V b r) (Z c r) boxI c)

include ha

section Attainment

include hV

lemma stripMin_attained (hc : c ∈ boxI) :
    ∃ p ∈ stripBox, IsMinOn (uncurry (stripGap a c (V c))) stripBox p ∧
      stripGap a c (V c) p.1 p.2 = stripMin a V c := by
  obtain ⟨⟨x, s⟩, hp, hm⟩ := stripGap_exists_min ha (hV _ hc) c
  exact ⟨(x, s), hp, hm, (stripMin_eq_of_isMinOn hp hm).symm⟩

lemma stripMin_le (hc : c ∈ boxI) (hp : (x, s) ∈ stripBox) :
    stripMin a V c ≤ stripGap a c (V c) x s := by
  obtain ⟨q, _, hm, he⟩ := stripMin_attained ha hV hc
  exact he.ge.trans (isMinOn_iff.mp hm (x, s) hp)

end Attainment

include hZ

lemma stripGap_level_deriv (hc : c ∈ boxI) (hp : (x, s) ∈ stripBox) :
    HasDerivWithinAt (fun b => stripGap a b (V b) x s) (stripJc (Z c) x s) boxI c := by
  have h := stripBox_core ha hp
  exact stripGap_hasDerivWithinAt_level h (hZ c hc x h.hx) (hZ c hc _ h.hy)

section Continuity

variable (hZb : ∀ c ∈ boxI, ∀ r ∈ Ioo (r0_of a) (135 / 100), |Z c r| < 40)

include hZb

omit hZ in
lemma stripJc_abs_le (hc : c ∈ boxI) (hp : (x, s) ∈ stripBox) :
    |stripJc (Z c) x s| ≤ 81 := by
  have h := stripBox_core ha hp
  have hs := Ioo_subset_Ioc_self h.hs
  have hd := d₀_bounds hs
  have hr : |p₀ s| ≤ 1 := by
    have hpos := sin_pos_on_cap hs
    have hdpos := sin_pos_on_cap ⟨hd.1, hd.2.le.trans hs.2⟩
    rw [p₀, abs_of_pos (div_pos hdpos hpos), div_le_one hpos]
    exact sin_le_sin_of_le_of_le_pi_div_two ((neg_nonpos.mpr pi_div_two_pos.le).trans hd.1.le)
      (hs.2.trans bCap_lt_half_pi.le) hd.2.le
  have hy := abs_sub (Z c (returnY x s)) (cos (returnY x s))
  unfold stripJc
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hmul := mul_le_of_le_one_left (abs_nonneg (Z c (returnY x s) - cos (returnY x s))) hr
  linarith only [hmul, hy, hZb _ hc _ h.hx, hZb _ hc _ h.hy, abs_cos_le_one (returnY x s)]

include hV

theorem stripGap_uniformContinuousOn :
    UniformContinuousOn (fun p : ℝ × ℝ × ℝ => stripGap a p.1 (V p.1) p.2.1 p.2.2)
      (boxI ×ˢ stripBox) := by
  have hk : IsCompact (boxI ×ˢ stripBox) := isCompact_Icc.prod (isCompact_closedBall _ _)
  apply hk.uniformContinuousOn_of_continuous
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ 81
    (fun c hc => stripGap_continuousOn ha (hV c hc) c) ?_
  rintro ⟨x, s⟩ hp
  refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun c => stripJc (Z c) x s) (fun c hc => stripGap_level_deriv ha hZ hc hp) ?_
  intro c hc
  rw [← NNReal.coe_le_coe]
  simpa [Real.norm_eq_abs] using stripJc_abs_le ha hZb hc hp

theorem stripMin_uniformContinuousOn : UniformContinuousOn (stripMin a V) boxI := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (stripGap_uniformContinuousOn ha hV hZ hZb) ε hε
  have upper (c : ℝ) (hc : c ∈ boxI) (d : ℝ) (hd : d ∈ boxI) (hcd : dist c d < δ) :
      stripMin a V c - stripMin a V d < ε := by
    obtain ⟨p, hp, _, he⟩ := stripMin_attained ha hV hd
    have h := hu (c, p) ⟨hc, hp⟩ (d, p) ⟨hd, hp⟩
      (by rw [Prod.dist_eq, dist_self]; exact max_lt hcd hδ)
    rw [Real.dist_eq, abs_sub_lt_iff] at h
    rw [← he]
    exact (sub_le_sub_right (stripMin_le ha hV hc hp) _).trans_lt h.1
  refine ⟨δ, hδ, fun c hc d hd hcd => ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨upper c hc d hd hcd, upper d hd c hc (by rwa [dist_comm])⟩

end Continuity

variable (hj : ∀ c ∈ boxI, ∀ x s, (x, s) ∈ stripBox → 1 < stripJc (Z c) x s)

include hj

theorem stripGap_strictMonoOn_level (hp : (x, s) ∈ stripBox) :
    StrictMonoOn (fun c => stripGap a c (V c) x s) boxI := by
  have hd (c : ℝ) (hc : c ∈ boxI) := stripGap_level_deriv ha hZ hc hp
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun c hc => (hd c hc).continuousWithinAt) (f' := fun c => stripJc (Z c) x s)
    (fun c hc => (hd c (interior_subset hc)).mono interior_subset)
    (fun c hc => zero_lt_one.trans (hj c (interior_subset hc) _ _ hp))

include hV in
theorem stripMin_strictMonoOn : StrictMonoOn (stripMin a V) boxI := by
  intro c hc d hd hcd
  obtain ⟨p, hp, _, he⟩ := stripMin_attained ha hV hd
  exact (stripMin_le ha hV hc hp).trans_lt
    ((stripGap_strictMonoOn_level ha hZ hj hp hc hd hcd).trans_eq he)

end DelaunayDirect.EndRegions
