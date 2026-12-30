import DelaunayDirect.EndRegions.StripExterior
import DelaunayDirect.EndRegions.RawReward

noncomputable section
namespace DelaunayDirect.EndRegions
open DirectModel Real Set PriceChecks

variable {M : MatchingRootBounds} {P : ProfileBounds M} {x s : ℝ}

lemma d₀_mem_closed (hs : s ∈ Icc 0 bCap) : d₀ s ∈ Icc 0 s := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h, d₀_zero]
  exact Ioo_subset_Icc_self (d₀_bounds ⟨h, hs.2⟩)

lemma returnWidth_mem_closed (hs : s ∈ Icc 0 bCap) : returnWidth s ∈ Icc 0 bCap :=
  ⟨sub_nonneg.mpr (d₀_mem_closed hs).2, (sub_le_self _ (d₀_mem_closed hs).1).trans hs.2⟩

lemma sin_d₀_nonneg (hs : s ∈ Icc 0 bCap) : 0 ≤ sin (d₀ s) :=
  sin_nonneg_of_nonneg_of_le_pi (d₀_mem_closed hs).1
    (by linarith [(d₀_mem_closed hs).2, hs.2, bCap_lt_half_pi, pi_pos])

lemma p₀_nonneg (hs : s ∈ Icc 0 bCap) : 0 ≤ p₀ s :=
  div_nonneg (sin_d₀_nonneg hs) (sin_nonneg_of_nonneg_of_le_pi hs.1
    (by linarith [hs.2, bCap_lt_half_pi, pi_pos]))

lemma cap_subset_strip : Icc (0 : ℝ) bCap ⊆ Icc 0 1.08 :=
  Icc_subset_Icc le_rfl (by unfold bCap; norm_num)

lemma V_monotone_after_R (P : ProfileBounds M) :
    MonotoneOn P.V_ext (Icc P.R_zero (204 / 100)) := by
  have sub : Icc P.R_zero (204 / 100) ⊆ domExt M.a0 := Icc_subset_Icc (T_lt_R P).le le_rfl
  have hd (y : ℝ) (hy : y ∈ Icc P.R_zero (204 / 100)) := V_hasDerivAt P (sub hy)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
  intro y hy
  have h := interior_subset hy
  exact P.hR_deriv.ge.trans ((deriv_V_strictMono P).monotoneOn
    (mem_ext P ⟨(T_lt_R P).le, le_rfl⟩) (sub h) h.1)

lemma G_eq_stripG {U : ℝ → ℝ} (he : EqOn U P.V_ext (domExt M.a0)) (hx : x ≤ P.R_zero) :
    G P x = stripG M.a0 M.C_circ U x := by
  rcases lt_or_ge x (T M) with h | h
  · rw [G_left P h.le, stripG, ite_eq_left h]
  rw [stripG, ite_eq_right h.not_gt, G, G_of, G_of, B_regular P ⟨h, hx⟩,
    he (mem_ext P ⟨h, hx⟩)]

lemma G_le_stripG {U : ℝ → ℝ} (he : EqOn U P.V_ext (domExt M.a0)) (hx : x ≤ 204 / 100) :
    G P x ≤ stripG M.a0 M.C_circ U x := by
  rcases le_total x P.R_zero with h | h
  · exact (G_eq_stripG he h).le
  have ht := (T_lt_R P).le.trans h
  have hf : x ≤ F M := by unfold F; linarith [M.hr0_bounds, pi_gt_three]
  have hr : P.R_zero ∈ Icc (T M) (F M) := ⟨(T_lt_R P).le, (R_lt_F P).le⟩
  have hb := B_antitone P hr ⟨ht, hf⟩ h
  rw [B_regular P ⟨hr.1, le_rfl⟩] at hb
  rw [stripG, ite_eq_right ht.not_gt, G, G_of, G_of, he ⟨ht, hx⟩]
  exact add_le_add_right (hb.trans (V_monotone_after_R P
    ⟨le_rfl, (R_lt_ext P).le⟩ ⟨h, hx⟩ h)) _

lemma G_sub_one_add_cos (P : ProfileBounds M) (x : ℝ) :
    G P x - 1 + M.C_circ * cos x = B P x := by
  unfold G G_of
  ring

theorem EndRegionBounds.saturation_on_strip (cert : EndRegionBounds M P)
    (hx : x ≤ P.R_zero) (hs : s ∈ Icc 0 bCap) (hw : x + sin s ∈ walls) :
    1 / 10 ^ 4 * ((x - M.x_star) ^ 2 + (s - T_b (π - M.x_star - M.y_star)) ^ 2) ≤
      B P x - p₀ s * G P (returnY x s) := by
  obtain ⟨V, _, contact, _, _, _, he, gap⟩ := cert.closed_strip
  have hy : returnY x s ≤ 204 / 100 := by
    rw [returnY_eq]
    linarith [hw.1, sin_d₀_nonneg hs]
  have h := gap _ contact.mem_boxI le_rfl x s (cap_subset_strip hs) hw
  rw [stripGap, ← G_eq_stripG he hx, G_sub_one_add_cos] at h
  exact h.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (G_le_stripG he hy) (p₀_nonneg hs)))

theorem EndRegionBounds.saturation_contact (cert : EndRegionBounds M P) :
    let s := T_b (π - M.x_star - M.y_star)
    p₀ s * G P (returnY M.x_star s) = B P M.x_star := by
  obtain ⟨V, _, contact, _, _, _, he, _⟩ := cert.closed_strip
  have h := stripBox_core M.ha0_root ((contact.unique_min _).mpr rfl).1
  have hr : 135 / 100 ≤ P.R_zero := by linarith [P.hR_bounds]
  have hz := contact.zero.1
  rw [stripGap, ← G_eq_stripG he (h.hx.2.le.trans hr), ← G_eq_stripG he (h.hy.2.le.trans hr),
    G_sub_one_add_cos] at hz
  exact (sub_eq_zero.mp hz).symm

def PriceChecks.ReadsExt (R : ℕ → ProfileRowData) (P : ProfileBounds M) : Prop :=
  ∀ x ∈ domExt M.a0, ∃ z, Reads R M.a0 M.C_circ x
    ⟨P.V_ext x, deriv P.V_ext x, profileVpp M.C_circ x (P.V_ext x), z⟩

lemma C_mem_boxI (M : MatchingRootBounds) : M.C_circ ∈ boxI :=
  ⟨le_trans (by unfold C_lo15; norm_num) M.hC_lo.le,
    M.hC_hi.le.trans (by unfold C_hi15; norm_num)⟩

theorem ProfileRatRow.TableCheck.readsExt {rows : ℕ → ProfileRatRow} {bits : ℕ}
    (hrows : ProfileRatRow.TableCheck rows 1238 bits) (P : ProfileBounds M) :
    ReadsExt (fun i => (rows i).real) P := by
  have ha := M.ha0_root
  have hc := C_mem_boxI M
  obtain ⟨V, Z, ht, hv⟩ := (hrows.test ha).exists_profile ha
  have he := (hv _ hc).2.1 _ P.hV_ext_reg
  intro y hy
  have hu : UniqueDiffWithinAt ℝ (domExt M.a0) y :=
    uniqueDiffOn_Icc ((T_lt_R P).trans (R_lt_ext P)) _ hy
  have hd := hu.eq_deriv _ (V_hasDerivAt P hy).hasDerivWithinAt (P.hV_ext_reg.2 y hy).2
  refine ⟨Z M.C_circ y, ?_⟩
  rw [hd, ← he hy]
  exact ht.reads hc ⟨hy.1, hy.2.trans (profileTime_last ha).2.le⟩

theorem EndRegionBounds.price_checks (cert : EndRegionBounds M P) :
    ∃ R, ReadsExt R P ∧ Tight R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) ∧
      Exclude R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) ∧ Bends R M.a0 M.C_circ := by
  obtain ⟨rows, bits, hrows, _, bends, tests, _⟩ := cert.checks
  have read := hrows.readsExt P
  obtain ⟨_, hr⟩ := read _ (mem_ext P ⟨(T_lt_R P).le, le_rfl⟩)
  exact ⟨_, read, (tests _ hr).1, (tests _ hr).2, bends _ (C_mem_boxI M)⟩

variable {R : ℕ → ProfileRowData}

lemma PriceChecks.ReadsExt.piece_middle (h : ReadsExt R P) (hx : x ∈ Icc (T M) (F M)) :
    Piece R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) x (B P x) (B' P x) := by
  rcases le_total x P.R_zero with hr | hr
  · obtain ⟨_, hv⟩ := h x (mem_ext P ⟨hx.1, hr⟩)
    exact Or.inr (Or.inl ⟨⟨hx.1, hr⟩, _, hv, B_regular P ⟨hx.1, hr⟩, ite_eq_left hr⟩)
  refine Or.inr (Or.inr (Or.inl ⟨⟨hr, hx.2⟩, ?_, ?_⟩))
  · rw [B_quad P ⟨hr, hx.2⟩, quad, div_pow]; rfl
  rw [B'_quad P hr, curvature, F]
  ring

lemma PriceChecks.ReadsExt.piece (h : ReadsExt R P) (x : ℝ) :
    Piece R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) x (B P x)
      (Gslope P x - M.C_circ * sin x) := by
  rcases lt_or_ge x (T M) with ht | ht
  · exact Or.inl ⟨ht.le, B_left P ht.le, by rw [Gslope, ite_eq_left ht, zero_sub, neg_mul]⟩
  rcases le_or_gt x (F M) with hf | hf
  · rw [Gslope_middle P ⟨ht, hf⟩, G', add_sub_cancel_left]
    exact h.piece_middle ⟨ht, hf⟩
  exact Or.inr (Or.inr (Or.inr ⟨hf.le, B_right P hf.le, by
    rw [Gslope, ite_eq_right ht.not_gt, ite_eq_right hf.not_ge, sub_self]⟩))

lemma PriceChecks.ReadsExt.endG (h : ReadsExt R P) (x : ℝ) :
    EndG R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) x (G P x) (Gslope P x) := by
  rw [EndG, G_sub_one_add_cos]
  exact h.piece x

theorem EndRegionBounds.saturation_off_strip (cert : EndRegionBounds M P)
    (hx : x ∈ Icc 0 P.R_zero) (hs : s ∈ Icc 0 bCap) (hw : x + sin s ∉ walls) :
    p₀ s * G P (returnY x s) < B P x := by
  obtain ⟨R, read, tight, _⟩ := cert.price_checks
  rw [returnY_eq, ← ratio_eq_p₀ (cap_subset_strip hs)]
  exact tight x hx s hs hw _ _ _ _ (read.piece x) (read.endG _)

theorem EndRegionBounds.saturation_core (cert : EndRegionBounds M P)
    (hx : x ∈ Icc 0 P.R_zero) (hs : s ∈ Icc 0 bCap) :
    p₀ s * G P (returnY x s) ≤ B P x := by
  by_cases hw : x + sin s ∈ walls
  · exact sub_nonneg.mp (le_trans (by positivity) (cert.saturation_on_strip hx.2 hs hw))
  exact (cert.saturation_off_strip hx hs hw).le

end DelaunayDirect.EndRegions
