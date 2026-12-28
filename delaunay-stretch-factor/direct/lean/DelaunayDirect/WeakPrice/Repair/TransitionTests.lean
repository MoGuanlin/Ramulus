module

public import DelaunayDirect.WeakPrice.Repair.TransitionJets

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set

variable {l : Level} {R : Rounding l} {F : Nodal l} {i : Cell l}
variable {V A k r σ τ X c p p' q : ℝ} {J K : Jet} {b : CutoffBranch}

private theorem cone_le_radius {v z : ℝ} (hp : 0 ≤ p) :
    cone v z ≤ p ↔ |v| ≤ p ∧ z ≤ √(p ^ 2 - v ^ 2) := by
  simpa only [one_mul] using (cone_le_iff (v := v) (C := z) one_pos hp)

private theorem cone_sqrt_le {v : ℝ} (hv : |v| ≤ p) :
    cone v √(p ^ 2 - v ^ 2) ≤ p :=
  (cone_le_radius ((abs_nonneg v).trans hv)).mpr ⟨hv, le_rfl⟩

theorem sqrt_sub_sq_mix {a b v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1)
    (hv : |v| ≤ p) (hw : |w| ≤ p) :
    a * √(p ^ 2 - v ^ 2) + b * √(p ^ 2 - w ^ 2) ≤ √(p ^ 2 - (a * v + b * w) ^ 2) := by
  have h := (cone_mix ha hb v √(p ^ 2 - v ^ 2) w √(p ^ 2 - w ^ 2)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (cone_sqrt_le hv) ha)
      (mul_le_mul_of_nonneg_left (cone_sqrt_le hw) hb))
  rw [← add_mul, hs, one_mul] at h
  exact ((cone_le_radius ((abs_nonneg v).trans hv)).mp h).2

theorem sqrt_sub_sq_perturb {v₀ v : ℝ} (hv₀ : |v₀| ≤ p) (hq : 0 ≤ q)
    (h : √((v - v₀) ^ 2 + q ^ 2) ≤ p' - p) :
    |v| ≤ p' ∧ √(p ^ 2 - v₀ ^ 2) + q ≤ √(p' ^ 2 - v ^ 2) := by
  have hp := (abs_nonneg _).trans hv₀
  have hp' := hp.trans (sub_nonneg.mp ((sqrt_nonneg _).trans h))
  have hd : cone (v - v₀) q ≤ p' - p := by rwa [cone, max_eq_left hq]
  have ht := cone_mix zero_le_one zero_le_one v₀ √(p ^ 2 - v₀ ^ 2) (v - v₀) q
  simp only [one_mul] at ht
  rw [add_comm v₀, sub_add_cancel] at ht
  exact (cone_le_radius hp').mp (ht.trans ((add_le_add (cone_sqrt_le hv₀) hd).trans_eq (by ring)))

theorem sqrt_sub_sq_perturb_of_abs_le {v₀ v : ℝ} (hv₀ : |v₀| ≤ p)
    (hv : |v - v₀| ≤ q) (hp : 2 * q ≤ p' - p) :
    |v| ≤ p' ∧ √(p ^ 2 - v₀ ^ 2) + q ≤ √(p' ^ 2 - v ^ 2) := by
  have hq := (abs_nonneg _).trans hv
  refine sqrt_sub_sq_perturb hv₀ hq (le_trans ?_ hp)
  rw [sqrt_le_left (by positivity)]
  nlinarith only [sq_nonneg q, sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2]

theorem IsSign.neg (hτ : IsSign τ) : IsSign (-τ) := by
  rcases hτ with rfl | rfl <;> norm_num [IsSign]

theorem sign_gap_nonneg (hτ : IsSign τ) (hr : |r| ≤ 1) : 0 ≤ 1 - τ * r :=
  (abs_nonneg _).trans_eq (hτ.abs_sub_mul_eq hr)

theorem Level.s_le_sin (l : Level) (ha : A ∈ Icc l.aₛ (π / 2)) : l.s ≤ sin A :=
  (l.s_le_min_sin_S ha).trans (min_le_left _ _)

theorem Level.isSign_of_ζ_le_ζ₁ (l : Level) (ha : A ∈ Icc l.aₛ (π / 2))
    (hz : l.ζ A r ≤ l.ζ₁) (hσr : σ * r = |r|) : IsSign σ := by
  rw [l.eq_sign_of_ζ_le_ζ₁ ha hz hσr]
  exact l.isSign_sign_of_ζ_le_ζ₁ ha hz

theorem signedTest_antitone_price (hτ : IsSign τ) (hx : 0 ≤ X) (hr : |r| ≤ 1)
    (hp : 0 ≤ p) (hle : p ≤ p') (c k : ℝ) (J : Jet) :
    signedTest τ p' X c k r J ≤ signedTest τ p X c k r J :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (sub_le_sub ((sq_le_sq₀ hp (hp.trans hle)).mpr hle) le_rfl))
    (mul_nonneg hx (sign_gap_nonneg hτ hr))) _

theorem CenteredTests.mono_price (h : CenteredTests p X c k r J)
    (hx : 0 ≤ X) (hr : |r| ≤ 1) (hle : p ≤ p') : CenteredTests p' X c k r J := by
  rw [centeredTests_iff_signedTest] at h ⊢
  obtain ⟨hk, ha, hv, ht⟩ := h
  exact ⟨hk, ha, hv.trans hle, fun τ hτ =>
    (signedTest_antitone_price hτ hx hr ((abs_nonneg _).trans hv) hle c k J).trans (ht τ hτ)⟩

theorem N_mix {a b : ℝ} (hs : a + b = 1) (τ X c k r : ℝ) (J K : Jet) :
    N τ X c k r (J.mix K a b) = a * N τ X c k r J + b * N τ X c k r K := by
  simp only [N, Jet.mix]
  linarith only [hs]

theorem signedTest_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1)
    (hτ : IsSign τ) (hx : 0 ≤ X) (hr : |r| ≤ 1) (hJ : |J.d₃| ≤ p) (hK : |K.d₃| ≤ p)
    (c k : ℝ) :
    signedTest τ p X c k r (J.mix K a b) ≤
      a * signedTest τ p X c k r J + b * signedTest τ p X c k r K := by
  unfold signedTest
  rw [N_mix hs]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (sqrt_sub_sq_mix ha hb hs hJ hK)
    (mul_nonneg hx (sign_gap_nonneg hτ hr))) _).trans_eq (by ring)

theorem Feasible.frozenBandJet_tests (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hi : (w A, k, u r) ∈ cellBox i) (hσr : σ * r = |r|) :
    let J := frozenBandJet F V i σ A k r
    CenteredTests (l.W V) (sin A) (cos A) k r J ∧
      signedTest (-σ) (l.W V) (sin A) (cos A) k r J ≤ -9 * l.ω (l.ζ A r) / 10 := by
  obtain rfl := l.eq_sign_of_ζ_le_ζ₁ ha hz.2 hσr
  have hr := l.abs_lt_one_of_ζ₀_le ha hz.1
  have hx := l.s_pos.le.trans (l.s_le_sin ha)
  have hw : V + l.ε ≤ l.W V := le_add_of_nonneg_right (half_pos l.ε_pos).le
  have he := (hF.cellE_tests ha hr hi).mono_price hx hr.le hw
  obtain ⟨_, hd, hfar⟩ := l.endpointD_sign_tests hF.price ha hr.le hz.2 k
  rw [centeredTests_iff_signedTest] at he hd
  have hχ := (l.χ_mem hz).1
  have hω := (l.ω_mem hz).1
  have hmix (τ : ℝ) (hτ : IsSign τ) :
      signedTest τ (l.W V) (sin A) (cos A) k r (frozenBandJet F V i (SignType.sign r) A k r) ≤
        l.ω (l.ζ A r) * signedTest τ (l.W V) (sin A) (cos A) k r
          (jet (l.endpointD V (SignType.sign r)) A k r) :=
    (signedTest_mix hχ hω (l.χ_add_ω _) hτ hx hr.le he.2.2.1 hd.2.2.1 (cos A) k).trans
      (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hχ (he.2.2.2 τ hτ)))
  obtain ⟨hk, ha₀, _, hv⟩ := hF.frozenBandJet_bounds ha hz hi hσr
  refine ⟨(centeredTests_iff_signedTest ..).mpr ⟨hk, ha₀, hv, fun τ hτ =>
    (hmix τ hτ).trans (mul_nonpos_of_nonneg_of_nonpos hω (hd.2.2.2 τ hτ))⟩, ?_⟩
  have hs := l.isSign_sign_of_ζ_le_ζ₁ ha hz.2
  exact (hmix _ hs.neg).trans ((mul_le_mul_of_nonneg_left hfar hω).trans_eq (by ring))

theorem Feasible.bandF_sqrt (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hi : (w A, k, u r) ∈ cellBox i) (hb : b.Active l A) (hσr : σ * r = |r|) :
    let v₀ := (frozenBandJet F V i σ A k r).d₃
    let v := (jet (bandF F V i b σ) A k r).d₃
    |v| ≤ V + 2 * l.ε ∧
      √(l.W V ^ 2 - v₀ ^ 2) + l.ε / 4 ≤ √((V + 2 * l.ε) ^ 2 - v ^ 2) :=
  sqrt_sub_sq_perturb_of_abs_le (hF.frozenBandJet_bounds ha hz hi hσr).2.2.2
    (hF.abs_d₃_bandF_sub_le_quarter ha hz hi hb hσr) (le_of_eq (by rw [Level.W]; ring))

theorem signedTest_nonpos_of_sqrt_add_le (hτ : IsSign τ) (hx : 0 ≤ X) (hr : |r| ≤ 1)
    (hs : √(p ^ 2 - J.d₃ ^ 2) + q ≤ √(p' ^ 2 - K.d₃ ^ 2))
    (hn : signedTest τ p X c k r J + (N τ X c k r K - N τ X c k r J) ≤ X * (1 - τ * r) * q) :
    signedTest τ p' X c k r K ≤ 0 := by
  unfold signedTest at hn ⊢
  linarith only [hn, mul_le_mul_of_nonneg_left hs (mul_nonneg hx (sign_gap_nonneg hτ hr))]

theorem N_bandF_sub (F : Nodal l) (V τ : ℝ) (ha : A ∈ Icc l.aₛ (π / 2))
    (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁) (hi : (w A, k, u r) ∈ cellBox i)
    (hb : b.Active l A) (hσr : σ * r = |r|) :
    let J := jet (bandF F V i b σ) A k r
    let J₀ := frozenBandJet F V i σ A k r
    let t := match b with | .cap => r | .sine => σ
    N τ (sin A) (cos A) k r J - N τ (sin A) (cos A) k r J₀ =
      (t - τ) * cos A * (J.d₃ - J₀.d₃) := by
  have ht := (mem_truncatedCell_of_ζ₀_le ha hz.1 hi).1
  rw [(hasJet_bandF F V i ht hz.1 hb hσr).jet_eq]
  simp only [N, add_sub_cancel_left]
  cases b with
  | cap =>
    rw [(l.hasJet_bandχ_cap ha hz.1 hb hσr k).jet_eq]
    dsimp only
    ring
  | sine =>
    have hσ := l.isSign_of_ζ_le_ζ₁ ha hz.2 hσr
    have hc : -sin A * (jet (l.bandχ .sine σ) A k r).d₁ =
        (σ - r) * cos A * (jet (l.bandχ .sine σ) A k r).d₃ := by
      have hx := l.s_pos.trans_le (l.s_le_sin ha)
      have hy := l.y_pos_of_ζ₀_le ha hz.1
      rw [(l.hasJet_bandχ_sine ha hz.1 hb hσr k).jet_eq]
      dsimp only
      field_simp
      rw [y_eq_of_sign hσr]
      rcases hσ with rfl | rfl <;> ring
    dsimp only
    linarith only [congrArg (fun z => (cellE F i A k r - l.endpointD V σ A k r) * z) hc]

theorem Feasible.abs_N_bandF_cap_sub_le (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hi : (w A, k, u r) ∈ cellBox i) (hx : l.S ≤ sin A)
    (hσr : σ * r = |r|) (hτ : IsSign τ) :
    |N τ (sin A) (cos A) k r (jet (bandF F V i .cap σ) A k r) -
      N τ (sin A) (cos A) k r (frozenBandJet F V i σ A k r)| ≤
        11 * l.j (l.ζ A r) * (1 - τ * r) := by
  have hr := (l.abs_lt_one_of_ζ₀_le ha hz.1).le
  have he : |r - τ| = 1 - τ * r := by simpa only [mul_one] using hτ.abs_sub_mul_eq hr
  rw [N_bandF_sub (b := .cap) F V τ ha hz hi hx hσr, abs_mul, abs_mul, he, mul_comm (11 * _)]
  exact mul_le_mul (mul_le_of_le_one_right (sign_gap_nonneg hτ hr) (abs_cos_le_one A))
    (hF.abs_d₃_bandF_sub_le (b := .cap) ha hz hi hx hσr) (abs_nonneg _) (sign_gap_nonneg hτ hr)

theorem N_bandF_sine_near (F : Nodal l) (V : ℝ) (ha : A ∈ Icc l.aₛ (π / 2))
    (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁) (hi : (w A, k, u r) ∈ cellBox i)
    (hx : sin A ≤ l.S) (hσr : σ * r = |r|) :
    N σ (sin A) (cos A) k r (jet (bandF F V i .sine σ) A k r) =
      N σ (sin A) (cos A) k r (frozenBandJet F V i σ A k r) := by
  rw [← sub_eq_zero, N_bandF_sub (b := .sine) F V σ ha hz hi hx hσr,
    sub_self, zero_mul, zero_mul]

theorem Feasible.abs_N_bandF_sine_far_sub_le (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hi : (w A, k, u r) ∈ cellBox i) (hx : sin A ≤ l.S) (hσr : σ * r = |r|) :
    |N (-σ) (sin A) (cos A) k r (jet (bandF F V i .sine σ) A k r) -
      N (-σ) (sin A) (cos A) k r (frozenBandJet F V i σ A k r)| ≤ 22 * l.j (l.ζ A r) := by
  have hσ := l.isSign_of_ζ_le_ζ₁ ha hz.2 hσr
  rw [N_bandF_sub (b := .sine) F V (-σ) ha hz hi hx hσr, sub_neg_eq_add, ← two_mul,
    abs_mul, abs_mul, abs_mul, hσ.abs_eq_one, abs_of_pos two_pos, mul_one]
  exact (mul_le_mul (mul_le_of_le_one_right zero_le_two (abs_cos_le_one A))
    (hF.abs_d₃_bandF_sub_le (b := .sine) ha hz hi hx hσr) (abs_nonneg _) zero_le_two).trans_eq
      (by ring)

theorem Level.twenty_two_mul_j_le (l : Level) (ha : A ∈ Icc l.aₛ (π / 2))
    (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁) :
    22 * l.j (l.ζ A r) ≤ 9 * l.ω (l.ζ A r) / 10 + sin A * (l.ε / 4) := by
  have hμ : 22 * l.μ ≤ 9 / 10 := by linarith only [l.twenty_two_mul_μ_le_quarter, l.ε_lt_half]
  have hζ : l.ζ₁ ≤ sin A :=
    (div_le_self l.s_pos.le (by norm_num : (1 : ℝ) ≤ 128)).trans (l.s_le_sin ha)
  have hω := mul_le_mul_of_nonneg_right hμ (l.ω_mem hz).1
  have hx := mul_le_mul l.twenty_two_mul_μ_le_quarter hζ l.ζ₁_pos.le
    (div_nonneg l.ε_pos.le (by norm_num))
  rw [j]
  linarith only [hω, hx]

theorem Feasible.bandF_tests (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hi : (w A, k, u r) ∈ cellBox i) (hb : b.Active l A) (hσr : σ * r = |r|) :
    CenteredTests (V + 2 * l.ε) (sin A) (cos A) k r (jet (bandF F V i b σ) A k r) := by
  obtain ⟨hk, ha₀, _⟩ := hF.bandF_bounds ha hz hi hb hσr
  obtain ⟨h₀, hfar⟩ := hF.frozenBandJet_tests ha hz hi hσr
  obtain ⟨hv, hs⟩ := hF.bandF_sqrt ha hz hi hb hσr
  have hx := l.s_pos.le.trans (l.s_le_sin ha)
  have hr := (l.abs_lt_one_of_ζ₀_le ha hz.1).le
  have hq : 0 ≤ l.ε / 4 := div_nonneg l.ε_pos.le (by norm_num)
  rw [centeredTests_iff_signedTest] at h₀ ⊢
  refine ⟨hk, ha₀, hv, fun τ hτ => signedTest_nonpos_of_sqrt_add_le hτ hx hr hs ?_⟩
  have ht := h₀.2.2.2 τ hτ
  have hg := sign_gap_nonneg hτ hr
  cases b with
  | cap =>
    have hn := hF.abs_N_bandF_cap_sub_le ha hz hi hb hσr hτ
    have hj := (l.eleven_mul_j_le hz).trans (l.twenty_two_mul_μ_le.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb l.ε_pos.le) (by norm_num)))
    refine (add_le_of_nonpos_left ht).trans ((le_abs_self _).trans (hn.trans ?_))
    exact (mul_le_mul_of_nonneg_right hj hg).trans_eq (by ring)
  | sine =>
    rcases hτ.eq_or_eq_neg (l.isSign_of_ζ_le_ζ₁ ha hz.2 hσr) with rfl | rfl
    · rw [N_bandF_sine_near F V ha hz hi hb hσr, sub_self, add_zero]
      exact ht.trans (mul_nonneg (mul_nonneg hx hg) hq)
    · have hn := hF.abs_N_bandF_sine_far_sub_le ha hz hi hb hσr
      have hgap : 1 ≤ 1 - -σ * r := by
        rw [neg_mul, hσr, sub_neg_eq_add]
        exact le_add_of_nonneg_right (abs_nonneg _)
      have hgain := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hx hgap) hq
      linarith only [hfar, (le_abs_self _).trans hn, l.twenty_two_mul_j_le ha hz, hgain]

theorem TransitionPiece.formula_tests (p : TransitionPiece l) (hF : Feasible R F V)
    (hp : (A, k, r) ∈ p.region) :
    CenteredTests (V + 2 * l.ε) (sin A) (cos A) k r (jet (p.formula F V) A k r) := by
  have hX := p.region_subset hp
  have hx := l.s_pos.le.trans (l.s_le_sin hX.1)
  have hr := abs_le.mpr hX.2.2
  cases p with
  | endpoint σ =>
    obtain ⟨_, hz, hs⟩ := mem_endpoint_iff.mp hp
    have hd := l.endpointD_tests hF.price hX.1 hr (hz.trans l.ζ₀_lt_ζ₁.le) σ.property hs k
    exact hd.mono_price hx hr (l.W_lt_V₂ V).le
  | band i b σ =>
    obtain ⟨ha, hz, hi, hb, hs⟩ := mem_band_iff.mp hp
    exact hF.bandF_tests ha hz hi hb hs
  | core i =>
    obtain ⟨ha, hz, hi⟩ := mem_core_iff.mp hp
    have he := hF.cellE_tests ha (l.abs_lt_one_of_ζ₀_le ha (l.ζ₀_lt_ζ₁.le.trans hz)) hi
    exact he.mono_price hx hr (by linarith only [l.ε_pos])

end DelaunayDirect.WeakPrice.Repair
