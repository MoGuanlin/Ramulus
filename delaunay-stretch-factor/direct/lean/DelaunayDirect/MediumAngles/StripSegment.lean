import DelaunayDirect.MediumAngles.StripDerivative
import DelaunayDirect.MediumAngles.TrialSupport

namespace DelaunayDirect.MediumAngles

open AffineMap Asymptotics DirectModel Filter Real Set Topology
open scoped NNReal

noncomputable section

variable {t v : ℝ} {w f : ℝ → ℝ}

theorem comp_hasDerivWithinAt_zero {K : ℝ≥0} {S D : Set ℝ}
    (hf : LipschitzOnWith K f D) (hw : HasDerivWithinAt w 0 S t)
    (hm : MapsTo w S D) (ht : t ∈ S) :
    HasDerivWithinAt (fun z => f (w z)) 0 S t := by
  rw [hasDerivWithinAt_iff_isLittleO] at hw ⊢
  simp only [smul_zero, sub_zero] at hw ⊢
  refine IsBigO.trans_isLittleO (IsBigO.of_bound K ?_) hw
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact lipschitzOnWith_iff_norm_sub_le.mp hf (hm hz) (hm ht)

private theorem incoming_side (c : ℝ) (hw : HasDerivWithinAt w v (Iio t) t) :
    (w t ≤ c ∧ ∀ᶠ z in 𝓝[<] t, w z ≤ c) ∨
    (c ≤ w t ∧ ∀ᶠ z in 𝓝[<] t, c ≤ w z) ∨ (w t = c ∧ v = 0) := by
  rcases lt_trichotomy (w t) c with h | rfl | h
  · exact Or.inl ⟨h.le, hw.continuousWithinAt (Iic_mem_nhds h)⟩
  · have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hw
    rcases lt_trichotomy v 0 with hn | hz | hp
    · refine Or.inr (Or.inl ⟨le_rfl, ?_⟩)
      filter_upwards [self_mem_nhdsWithin, hs.eventually_lt_const hn] with z hz h
      rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hz), zero_mul] at h
      exact (sub_pos.mp h).le
    · exact Or.inr (Or.inr ⟨rfl, hz⟩)
    refine Or.inl ⟨le_rfl, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hs.eventually_const_lt hp] with z hz h
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hz), zero_mul] at h
    exact (sub_neg.mp h).le
  exact Or.inr (Or.inl ⟨h.le, hw.continuousWithinAt (Ici_mem_nhds h)⟩)

private theorem clipped_left_deriv {K : ℝ≥0} {c H : ℝ} {l r : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Iic H))
    (hl : ∀ x ≤ c, HasDerivWithinAt f (l x) (Iic c) x)
    (hr : ∀ x ∈ Icc c H, HasDerivWithinAt f (r x) (Icc c H) x)
    (ht : 0 < t) (hw : HasDerivWithinAt w v (Icc 0 t) t)
    (hm : MapsTo w (Icc 0 t) (Iic H)) :
    ∃ m, ((w t ≤ c ∧ m = l (w t)) ∨ (w t ∈ Icc c H ∧ m = r (w t))) ∧
      HasDerivWithinAt (fun z => f (w z)) (m * v) (Icc 0 t) t := by
  have comp {D : Set ℝ} {m : ℝ} (hd : HasDerivWithinAt f m D (w t))
      (he : ∀ᶠ z in 𝓝[<] t, w z ∈ D) :
      HasDerivWithinAt (fun z => f (w z)) (m * v) (Icc 0 t) t := by
    have h := hd.comp t (hw.mono (inter_subset_left (t := w ⁻¹' D))) (fun _ hz => hz.2)
    have h' : HasDerivWithinAt (f ∘ w) (m * v) (Iio t) t :=
      h.mono_of_mem_nhdsWithin (inter_mem (Icc_mem_nhdsLT ht) he)
    exact h'.Iic_of_Iio.mono Icc_subset_Iic_self
  have hmem := right_mem_Icc.mpr ht.le
  rcases incoming_side c (hw.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT ht)) with
    ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, rfl⟩
  · exact ⟨_, Or.inl ⟨h, rfl⟩, comp (hl _ h) he⟩
  · have hx : w t ∈ Icc c H := ⟨h, hm hmem⟩
    refine ⟨_, Or.inr ⟨hx, rfl⟩, comp (hr _ hx) ?_⟩
    filter_upwards [Icc_mem_nhdsLT ht, he] with z hz hz'
    exact ⟨hz', hm hz⟩
  exact ⟨_, Or.inl ⟨h.le, rfl⟩, by
    rw [mul_zero]
    exact comp_hasDerivWithinAt_zero hf hw hm hmem⟩

variable {M : MatchingRootBounds} (P : ProfileBounds M)

theorem stripM_left_deriv (ht : 0 < t) (hw : HasDerivWithinAt w v (Icc 0 t) t)
    (hm : MapsTo w (Icc 0 t) (Iic (204 / 100))) :
    ∃ m, IsStripMSlope P (w t) m ∧
      HasDerivWithinAt (fun z => stripM P (w z)) (m * v) (Icc 0 t) t :=
  clipped_left_deriv (c := T M) (l := fun x => -M.C_circ * sin x) (r := deriv P.V_ext)
    (stripM_lipschitzOn P) (fun _ => stripM_hasDerivWithinAt_cos P)
    (fun _ => stripM_hasDerivWithinAt_profile P) ht hw hm

theorem stripG_left_deriv (ht : 0 < t) (hw : HasDerivWithinAt w v (Icc 0 t) t)
    (hm : MapsTo w (Icc 0 t) (Iic (204 / 100))) :
    ∃ g, IsStripGSlope P (w t) g ∧
      HasDerivWithinAt (fun z => stripG P (w z)) (g * v) (Icc 0 t) t :=
  clipped_left_deriv (c := T M) (l := fun _ => 0) (r := fun y => M.C_circ * sin y + deriv P.V_ext y)
    (stripG_lipschitzOn P) (fun _ => stripG_hasDerivWithinAt_zero P)
    (fun _ => stripG_hasDerivWithinAt_profile P) ht hw hm

def exteriorSegment (A₀ s₀ A s t : ℝ) : ℝ :=
  exteriorExpr P (lineMap A₀ A t) (lineMap s₀ s t) (stripAngle (lineMap s₀ s t))

variable {A₀ s₀ A s : ℝ}

theorem exteriorSegment_continuous (hA₀ : A₀ ∈ stripBand) (hs₀ : s₀ ∈ Icc 0 stripCap)
    (hA : A ∈ stripBand) (hs : s ∈ Icc 0 stripCap) :
    ContinuousOn (exteriorSegment P A₀ s₀ A s) (Icc 0 1) := by
  have hc (x y : ℝ) : Continuous (lineMap x y : ℝ → ℝ) :=
    continuous_iff_continuousAt.mpr fun _ => hasDerivAt_lineMap.continuousAt
  have path := (hc A₀ A).continuousOn (s := Icc 0 1) |>.prodMk (hc s₀ s).continuousOn
  have h := (exteriorExpr_continuous P).comp' path
    (fun _ hz => ⟨(convex_Icc ..).lineMap_mem hA₀ hA hz, (convex_Icc ..).lineMap_mem hs₀ hs hz⟩)
  exact h

theorem exteriorSegment_left_deriv (hA₀ : A₀ ∈ stripBand) (hs₀ : s₀ ∈ Ioc 0 stripCap)
    (hA : A ∈ stripBand) (hs : s ∈ Ioc 0 stripCap) (ht : t ∈ Ioc 0 1) :
    let a := lineMap A₀ A t
    let r := lineMap s₀ s t
    let d := stripAngle r
    ∃ m g, IsStripMSlope P (a - sin r) m ∧ IsStripGSlope P (π - a - sin d) g ∧
      HasDerivWithinAt (exteriorSegment P A₀ s₀ A s)
        (exteriorDot P a r d m g (A - A₀) (s - s₀)) (Icc 0 t) t := by
  let a : ℝ → ℝ := lineMap A₀ A
  let σ : ℝ → ℝ := lineMap s₀ s
  have sub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have ha : MapsTo a (Icc 0 t) stripBand :=
    fun _ h => (convex_Icc ..).lineMap_mem hA₀ hA (sub h)
  have hσ : MapsTo σ (Icc 0 t) (Icc 0 stripCap) :=
    fun _ h => Ioc_subset_Icc_self ((convex_Ioc ..).lineMap_mem hs₀ hs (sub h))
  have hσt : σ t ∈ Ioc 0 stripCap :=
    (convex_Ioc ..).lineMap_mem hs₀ hs (Ioc_subset_Icc_self ht)
  have args {z : ℝ} (hz : z ∈ Icc 0 t) :=
    strip_arguments_le (ha hz) (hσ hz) (stripAngle_spec (hσ hz)).1
  have da : HasDerivWithinAt a (A - A₀) (Icc 0 t) t := hasDerivWithinAt_lineMap
  have ds : HasDerivWithinAt σ (s - s₀) (Icc 0 t) t := hasDerivWithinAt_lineMap
  have dd := (stripAngle_hasDerivWithinAt (Ioc_subset_Icc_self hσt)).comp t ds hσ
  obtain ⟨m, hm, dm⟩ := stripM_left_deriv P ht.1 (da.fun_sub ds.sin) (fun _ h => (args h).1)
  obtain ⟨g, hg, dg⟩ := stripG_left_deriv P ht.1 ((da.const_sub π).fun_sub dd.sin)
    (fun _ h => (args h).2)
  exact ⟨m, g, hm, hg, exteriorExpr_hasDerivWithinAt P (a := a) (m := m) (g := g)
    (u := A - A₀) ds hσ hσt dm dg⟩

theorem sub_le_of_left_deriv_le {u : ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ m ≤ u, HasDerivWithinAt f m (Icc 0 t) t) :
    f 1 - f 0 ≤ u := by
  refine le_of_forall_gt_imp_ge_of_dense fun k hk => ?_
  have hg : ContinuousOn (fun z => f z - k * z) (Icc 0 1) :=
    hc.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg
  rcases hx.1.eq_or_lt with rfl | h
  · have he : f 1 - k * 1 ≤ f 0 - k * 0 := hmax (right_mem_Icc.mpr zero_le_one)
    linarith only [he]
  have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨h, hx.2⟩
  obtain ⟨m, hm, df⟩ := hd x hx'
  have dg := df.fun_sub ((hasDerivWithinAt_id x _).const_mul k)
  have hmin := left_deriv_nonpos_at_min hx' hmax.neg dg.neg
  linarith only [hm, hk, hmin]

theorem sub_mem_Icc_of_left_deriv {l u : ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ m ∈ Icc l u, HasDerivWithinAt f m (Icc 0 t) t) :
    f 1 - f 0 ∈ Icc l u := by
  constructor
  · have h : -f 1 - -f 0 ≤ -l := by
      apply sub_le_of_left_deriv_le hc.neg
      intro t ht
      obtain ⟨m, hm, df⟩ := hd t ht
      exact ⟨-m, neg_le_neg hm.1, df.neg⟩
    linarith only [h]
  apply sub_le_of_left_deriv_le hc
  intro t ht
  obtain ⟨m, hm, df⟩ := hd t ht
  exact ⟨m, hm.2, df⟩

theorem exteriorExpr_sub_mem_Icc {d₀ d l u : ℝ}
    (hA₀ : A₀ ∈ stripBand) (hs₀ : s₀ ∈ Ioc 0 stripCap)
    (hA : A ∈ stripBand) (hs : s ∈ Ioc 0 stripCap)
    (hd₀ : d₀ ∈ Icc 0 stripCap) (he₀ : d₀ + sin d₀ = s₀ - sin s₀)
    (hd : d ∈ Icc 0 stripCap) (he : d + sin d = s - sin s)
    (hb : ∀ a ∈ uIcc A₀ A, ∀ r ∈ uIcc s₀ s, ∀ δ ∈ Icc 0 stripCap,
      δ + sin δ = r - sin r → ∀ m, IsStripMSlope P (a - sin r) m →
      ∀ g, IsStripGSlope P (π - a - sin δ) g →
        exteriorDot P a r δ m g (A - A₀) (s - s₀) ∈ Icc l u) :
    exteriorExpr P A s d - exteriorExpr P A₀ s₀ d₀ ∈ Icc l u := by
  have hc := exteriorSegment_continuous P hA₀ (Ioc_subset_Icc_self hs₀) hA (Ioc_subset_Icc_self hs)
  have h : exteriorSegment P A₀ s₀ A s 1 - exteriorSegment P A₀ s₀ A s 0 ∈ Icc l u := by
    apply sub_mem_Icc_of_left_deriv hc
    intro t ht
    obtain ⟨m, g, hm, hg, hder⟩ := exteriorSegment_left_deriv P hA₀ hs₀ hA hs ht
    have hbox (x y : ℝ) : lineMap x y t ∈ uIcc x y :=
      (convex_uIcc x y).lineMap_mem left_mem_uIcc right_mem_uIcc (Ioc_subset_Icc_self ht)
    have hr := uIcc_subset_Icc (Ioc_subset_Icc_self hs₀) (Ioc_subset_Icc_self hs) (hbox s₀ s)
    obtain ⟨hδ, eq⟩ := stripAngle_spec hr
    exact ⟨_, hb _ (hbox A₀ A) _ (hbox s₀ s) _ hδ eq m hm g hg, hder⟩
  have h₀ : stripAngle s₀ = d₀ := trialAngle_eq_of stripCap_lt_pi_div_two.le hd₀ he₀
  have h₁ : stripAngle s = d := trialAngle_eq_of stripCap_lt_pi_div_two.le hd he
  simpa only [exteriorSegment, lineMap_apply_one, lineMap_apply_zero, h₀, h₁] using h

end

end DelaunayDirect.MediumAngles
