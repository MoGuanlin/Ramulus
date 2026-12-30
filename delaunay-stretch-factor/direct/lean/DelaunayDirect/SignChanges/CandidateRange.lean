import DelaunayDirect.SignChanges.ActivityGap

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

def frozenX (β : ℝ → ℝ) (T r₁ v r : ℝ) :=
  r + sin (min v (if r ≤ r₁ then β r else T))

def rawK (C : ℝ) (B : ℝ → ℝ) (d r : ℝ) :=
  P_pi2 - d + sin d - C * sin (r + d) + 2 * sin d * B r

theorem rawK_partial (C d : ℝ) {B : ℝ → ℝ} {r b' : ℝ} {J : Set ℝ}
    (hb : HasDerivWithinAt B b' J r) :
    HasDerivWithinAt (rawK C B d) (-C * cos (r + d) + 2 * sin d * b') J r := by
  have hs := (((hasDerivWithinAt_id r J).add_const d).sin.const_mul C).const_sub
    (P_pi2 - d + sin d)
  simpa only [id, mul_one, neg_mul] using! hs.add (hb.const_mul (2 * sin d))

structure Parametrizes (D : Candidates) (T v : ℝ) (x : ℝ → ℝ) : Prop where
  continuous : ContinuousOn x (Icc T (π - T))
  increasing : StrictMonoOn x (Icc T (π - T))
  image : x '' Icc T (π - T) = D.X v

def tiltedSlope (C φ u v z k' : ℝ) :=
  k' + C * (cos v * cos φ + sin v * u) * cos (φ + sin v - z)

theorem Candidates.dW (D : Candidates) (C φ u : ℝ) {v z k' : ℝ}
    (hk : HasDerivWithinAt (D.k v) k' (D.X v) z) :
    HasDerivWithinAt (D.W C φ u v) (tiltedSlope C φ u v z k' / sin v) (D.X v) z := by
  have hθ := (hasDerivWithinAt_id z (D.X v)).const_sub (φ + sin v)
  have ht := hθ.sin.const_mul (C * (cos v * cos φ + sin v * u))
  refine (((hk.const_add (v - P_pi2 + C * cos v * sin φ)).sub ht).div_const (sin v)).congr_deriv ?_
  simp [tiltedSlope]

namespace Parametrizes

variable {D : Candidates} {T v : ℝ} {x : ℝ → ℝ}

theorem mapsTo (h : Parametrizes D T v x) : MapsTo x (Icc T (π - T)) (D.X v) :=
  fun _ hr => h.image ▸ mem_image_of_mem x hr

theorem convex (h : Parametrizes D T v x) : Convex ℝ (D.X v) := by
  rw [← h.image]
  exact (isPreconnected_Icc.image x h.continuous).ordConnected.convex

theorem inward_slopes (h : Parametrizes D T v x) (hT : T < π - T)
    {C : ℝ} {B B' d : ℝ → ℝ}
    (hB : ∀ r ∈ Icc T (π - T), HasDerivWithinAt B (B' r) (Icc T (π - T)) r)
    (h₃ : ∀ r ∈ Icc T (π - T), HasDerivWithinAt (D.k v)
      (derivWithin (rawK C B (d r)) (Icc T (π - T)) r) (D.X v) (x r)) :
    let k' := derivWithin (D.k v) (D.X v)
    (∀ z ∈ D.X v, HasDerivWithinAt (D.k v) (k' z) (D.X v) z) ∧
    ∀ r ∈ Icc T (π - T), k' (x r) = -C * cos (r + d r) + 2 * sin (d r) * B' r := by
  have hu : UniqueDiffOn ℝ (D.X v) := by
    rw [← h.image, h.continuous.image_Icc_of_monotoneOn hT.le h.increasing.monotoneOn]
    exact uniqueDiffOn_Icc (h.increasing (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT)
  constructor
  · intro z hz
    rw [← h.image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact (h₃ r hr).differentiableWithinAt.hasDerivWithinAt
  · intro r hr
    exact ((h₃ r hr).derivWithin (hu _ (h.mapsTo hr))).trans
      ((rawK_partial C (d r) (hB r hr)).derivWithin (uniqueDiffOn_Icc hT _ hr))

theorem exists_min (h : Parametrizes D T v x) (hT : T ≤ π - T) (C φ u : ℝ)
    {k' : ℝ → ℝ} (hk : ∀ z ∈ D.X v, HasDerivWithinAt (D.k v) (k' z) (D.X v) z) :
    ∃ z ∈ D.X v, IsMinOn (D.W C φ u v) (D.X v) z := by
  have hc : IsCompact (D.X v) := h.image ▸ isCompact_Icc.image_of_continuousOn h.continuous
  exact hc.exists_isMinOn ⟨_, h.mapsTo (left_mem_Icc.mpr hT)⟩
    (fun z hz => (D.dW C φ u (hk z hz)).continuousWithinAt)

theorem min_slope (h : Parametrizes D T v x) {C φ u r k' : ℝ} (hs : 0 < sin v)
    (hr : r ∈ Icc T (π - T)) (hk : HasDerivWithinAt (D.k v) k' (D.X v) (x r))
    (hm : IsMinOn (D.W C φ u v) (D.X v) (x r)) :
    (T < r → tiltedSlope C φ u v (x r) k' ≤ 0) ∧
    (r < π - T → 0 ≤ tiltedSlope C φ u v (x r) k') := by
  have toward (s) (hs' : s ∈ Icc T (π - T)) :
      0 ≤ (x s - x r) * tiltedSlope C φ u v (x r) k' := by
    have hd := sub_mem_posTangentConeAt_of_segment_subset
      (h.convex.segment_subset (h.mapsTo hr) (h.mapsTo hs'))
    rw [← zero_mul (sin v), ← le_div_iff₀ hs, mul_div_assoc]
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
      using! hm.isLocalMinOn.hasFDerivWithinAt_nonneg (D.dW C φ u hk) hd
  have hl := left_mem_Icc.mpr (hr.1.trans hr.2)
  have hu := right_mem_Icc.mpr (hr.1.trans hr.2)
  exact ⟨fun ht => nonpos_of_mul_nonneg_right (toward _ hl) (sub_neg.mpr (h.increasing hl hr ht)),
    fun ht => nonneg_of_mul_nonneg_right (toward _ hu) (sub_pos.mpr (h.increasing hr hu ht))⟩

section Profile

variable (M : MatchingRootBounds)
local notation "T₀" => r0_of M.a0
local notation "β" => M.beta_fam M.C_circ

private theorem free_increasing :
    StrictMonoOn (fun r => r + sin (β r)) domR := by
  have hd (r) (hr : r ∈ domR) : HasDerivAt (fun t => t + sin (β t))
      (1 + cos (β r) * deriv β r) r :=
    (hasDerivAt_id' r).add
      (differentiableAt_of_deriv_ne_zero (M.hbeta_deriv r hr).1.ne).hasDerivAt.sin
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun r hr =>
    (hd r hr).continuousAt.continuousWithinAt) ?_
  intro r hr
  have h := interior_subset hr
  rw [(hd r h).deriv]
  exact lt_trans (by norm_num) (M.hbeta_deriv r h).2

private theorem truncated_eq (hv : T₀ ≤ v) {r : ℝ} (hr : r ∈ domR) :
    r + sin (min v (β r)) = min (r + sin (min v P_pi2)) (r + sin (β r)) := by
  have hb := M.hbeta_mem _ M.hmatch.1.1 r hr
  have hv' : min v P_pi2 ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨le_min (by linarith [M.hr0_bounds.1, pi_pos]) (by unfold P_pi2; linarith [pi_pos]),
      min_le_right _ _⟩
  have hb' : β r ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [hb.1, pi_pos], hb.2.le⟩
  rw [← add_min, ← strictMonoOn_sin.monotoneOn.map_min hv' hb', min_assoc, min_eq_right hb.2.le]

theorem of_beta {r₁ : ℝ} (hr₁ : r₁ ∈ Icc T₀ (135 / 100)) (hroot : β r₁ = T₀)
    (hv : T₀ ≤ v)
    (hx : D.X v = Icc (T₀ + sin (min v (β T₀))) (π - T₀ + sin T₀)) :
    Parametrizes D T₀ v (frozenX β T₀ r₁ v) := by
  have hF : r₁ < π - T₀ := by linarith [hr₁.2, M.hr0_bounds.2, pi_gt_three]
  have hsub : Icc T₀ r₁ ⊆ domR :=
    Icc_subset_Icc (by linarith [M.hr0_bounds.1]) hr₁.2
  have hl : EqOn (frozenX β T₀ r₁ v) (fun r => r + sin (min v (β r))) (Icc T₀ r₁) :=
    fun _ hr => by simp [frozenX, hr.2]
  have hr : EqOn (frozenX β T₀ r₁ v) (fun r => r + sin T₀) (Icc r₁ (π - T₀)) := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | h
    · simp [frozenX, hroot, min_eq_right hv]
    · simp [frozenX, h.not_ge, min_eq_right hv]
  have hu := Icc_union_Icc_eq_Icc hr₁.1 hF.le
  have hc : ContinuousOn (frozenX β T₀ r₁ v) (Icc T₀ (π - T₀)) := by
    have hb : ContinuousOn β (Icc T₀ r₁) := fun r h =>
      (differentiableAt_of_deriv_ne_zero
        (M.hbeta_deriv r (hsub h)).1.ne).continuousAt.continuousWithinAt
    rw [← hu]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact (continuousOn_id.add (continuous_sin.comp_continuousOn
        (continuousOn_const.inf hb))).congr hl
    · exact (continuousOn_id.add continuousOn_const).congr hr
  have hleft : StrictMonoOn (frozenX β T₀ r₁ v) (Icc T₀ r₁) := by
    intro a ha b hb hab
    simp only [hl ha, hl hb, truncated_eq M hv (hsub ha), truncated_eq M hv (hsub hb)]
    exact min_lt_min (add_lt_add_left hab _) (free_increasing M (hsub ha) (hsub hb) hab)
  have hright : StrictMonoOn (frozenX β T₀ r₁ v) (Icc r₁ (π - T₀)) := by
    intro a ha b hb hab
    rw [hr ha, hr hb]
    exact add_lt_add_left hab _
  have hm : StrictMonoOn (frozenX β T₀ r₁ v) (Icc T₀ (π - T₀)) := by
    intro a ha b hb hab
    rcases le_or_gt b r₁ with h | h
    · exact hleft ⟨ha.1, hab.le.trans h⟩ ⟨hb.1, h⟩ hab
    rcases le_total r₁ a with h' | h'
    · exact hright ⟨h', ha.2⟩ ⟨h.le, hb.2⟩ hab
    · exact (hleft.monotoneOn ⟨ha.1, h'⟩ (right_mem_Icc.mpr hr₁.1) h').trans_lt
        (hright (left_mem_Icc.mpr hF.le) ⟨h.le, hb.2⟩ h)
  refine ⟨hc, hm, ?_⟩
  rw [hc.image_Icc_of_monotoneOn (hr₁.1.trans hF.le) hm.monotoneOn,
    hl (left_mem_Icc.mpr hr₁.1), hr (right_mem_Icc.mpr hF.le), hx]

end Profile

end Parametrizes

end

end DelaunayDirect.SignChanges
