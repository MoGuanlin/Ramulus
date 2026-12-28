module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.SemicircleSupport

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set

abbrev StripPoint := ℝ × ℝ × ℝ

def stripBox (b : ℕ) : Set StripPoint :=
  Icc (s b) 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-(T b + 1)) (T b + 1)

def stripT (w : ℝ) : ℝ := 1 / (1 + w)

def stripZ (u : ℝ) : ℝ := (1 + tanh u) / 2

def d_r (r : ℝ) : ℝ := 1 - r ^ 2

def stripCenter (p : StripPoint) : Center := (stripT p.1, p.2.1, stripZ p.2.2)

def signedStripCenter (τ : ℝ) (p : StripPoint) : Center :=
  (stripT p.1, -τ * p.2.1, (1 - τ * tanh p.2.2) / 2)

variable {b : ℕ} {V w k u τ : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p : StripPoint}

theorem stripT_mem_Icc (hw : w ∈ Icc (s b) 1) :
    stripT w ∈ Icc (s b / (1 + s b)) (1 / (1 + s b)) := by
  have hs := s_pos b
  have hw' := hs.trans_le hw.1
  refine ⟨?_, one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl hw.1)⟩
  calc
    _ ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith only [s_le_one b])
    _ ≤ 1 / (1 + w) := one_div_le_one_div_of_le (by positivity) (by linarith only [hw.2])

theorem stripZ_neg (u : ℝ) : stripZ (-u) = 1 - stripZ u := by
  rw [stripZ, tanh_neg, stripZ]
  ring

theorem stripZ_eq_inv_exp (u : ℝ) : stripZ u = (1 + exp (2 * (-u)))⁻¹ := by
  rw [stripZ, tanh_eq, two_mul, exp_add, exp_neg]
  field_simp
  ring

theorem stripZ_monotone : Monotone stripZ := by
  intro u v huv
  rw [stripZ_eq_inv_exp, stripZ_eq_inv_exp, inv_le_inv₀ (by positivity) (by positivity)]
  exact add_le_add le_rfl (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg huv) zero_le_two))

theorem stripZ_endpoints (b : ℕ) :
    stripZ (-(T b + 1)) = z₀ b ∧ stripZ (T b + 1) = 1 - z₀ b := by
  have h : stripZ (-(T b + 1)) = z₀ b := by rw [stripZ_eq_inv_exp, neg_neg, z₀]
  exact ⟨h, by rw [← h, stripZ_neg, sub_sub_cancel]⟩

theorem stripZ_mem_Icc (hu : u ∈ Icc (-(T b + 1)) (T b + 1)) :
    stripZ u ∈ Icc (z₀ b) (1 - z₀ b) := by
  obtain ⟨hl, hr⟩ := stripZ_endpoints b
  exact ⟨hl.ge.trans (stripZ_monotone hu.1), (stripZ_monotone hu.2).trans hr.le⟩

theorem d_r_tanh_pos (u : ℝ) : 0 < d_r (tanh u) := sub_pos.mpr (tanh_sq_lt_one u)

theorem stripCenter_mapsTo (b : ℕ) : MapsTo stripCenter (stripBox b) (recoveryBox b) :=
  fun _ hp => ⟨stripT_mem_Icc hp.1, hp.2.1, stripZ_mem_Icc hp.2.2⟩

theorem signedStripCenter_neg_one (p : StripPoint) : signedStripCenter (-1) p = stripCenter p := by
  simp [signedStripCenter, stripCenter, stripZ]

theorem signedStripCenter_one (p : StripPoint) :
    signedStripCenter 1 p = (stripT p.1, -p.2.1, 1 - stripZ p.2.2) := by
  rw [← stripZ_neg]
  simp [signedStripCenter, stripZ, sub_eq_add_neg]

theorem signedStripCenter_mapsTo (b : ℕ) (hτ : |τ| = 1) :
    MapsTo (signedStripCenter τ) (stripBox b) (recoveryBox b) := by
  intro p hp
  rcases (abs_eq zero_le_one).mp hτ with rfl | rfl
  · rw [signedStripCenter_one]
    exact reverse_mem_recoveryBox (stripCenter_mapsTo b hp)
  · rw [signedStripCenter_neg_one]
    exact stripCenter_mapsTo b hp

def stripH (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : StripPoint) : ℝ :=
  2 * recoveredValue b Q (stripCenter p) - p.2.1

def normalizedValue (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : StripPoint) : ℝ :=
  (stripH b Q p - tanh p.2.2 * p.2.1) / d_r (tanh p.2.2)

theorem stripH_eq (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : StripPoint) :
    stripH b Q p = tanh p.2.2 * p.2.1 + d_r (tanh p.2.2) * normalizedValue b Q p := by
  rw [normalizedValue, mul_div_cancel₀ _ (d_r_tanh_pos _).ne', add_sub_cancel]

theorem stripH_reverse (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : (w, k, u) ∈ stripBox b) : stripH b Q (w, -k, -u) = stripH b Q (w, k, u) := by
  simp only [stripH, stripCenter, stripZ_neg]
  rw [recoveredValue_reverse hq hb (stripCenter_mapsTo b hp)]
  ring

theorem two_mul_recoveredValue_signedStripCenter (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    2 * recoveredValue b Q (signedStripCenter τ p) =
      stripH b Q p + (signedStripCenter τ p).2.1 := by
  rcases (abs_eq zero_le_one).mp hτ with rfl | rfl
  · rw [signedStripCenter_one, ← stripZ_neg]
    exact sub_eq_iff_eq_add.mp (stripH_reverse hq hb hp)
  · simp only [signedStripCenter_neg_one, stripH, stripCenter, sub_add_cancel]

theorem normalizedValue_reverse (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : (w, k, u) ∈ stripBox b) :
    normalizedValue b Q (w, -k, -u) = normalizedValue b Q (w, k, u) := by
  simp only [normalizedValue, stripH_reverse hq hb hp, tanh_neg, neg_mul_neg, d_r, neg_sq]

theorem stripH_reflect_one (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (k u : ℝ) :
    stripH b Q (1, -k, u) = -stripH b Q (1, k, u) := by
  have he : reflectCenter (stripCenter (1, k, u)) = stripCenter (1, -k, u) := by
    norm_num [reflectCenter, stripCenter, stripT]
  rw [stripH, stripH, recoveredValue_reflect b Q (stripCenter (1, k, u)), he]
  ring

theorem normalizedValue_reflect_one (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (k u : ℝ) :
    normalizedValue b Q (1, -k, u) = -normalizedValue b Q (1, k, u) := by
  simp only [normalizedValue, stripH_reflect_one, mul_neg, neg_sub_neg, ← neg_div, neg_sub]

theorem abs_stripH_sub_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b) (hV : 3 / 2 ≤ V)
    (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    |stripH b Q p - τ * p.2.1| ≤ V * (1 - τ * tanh p.2.2) := by
  have hf := abs_recoveredValue_le hq hb hV (signedStripCenter_mapsTo b hτ hp)
  have he : stripH b Q p - τ * p.2.1 = 2 * recoveredValue b Q (signedStripCenter τ p) := by
    rw [two_mul_recoveredValue_signedStripCenter hq hb hp hτ]
    simp only [signedStripCenter, neg_mul, sub_eq_add_neg]
  rw [he, abs_mul, abs_two]
  refine (mul_le_mul_of_nonneg_left hf zero_le_two).trans (le_of_eq ?_)
  simp only [signedStripCenter]
  ring

theorem exists_sign_mul_eq_abs (r : ℝ) : ∃ τ : ℝ, |τ| = 1 ∧ τ * r = |r| := by
  rcases le_total 0 r with hr | hr
  · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg hr]⟩
  · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos hr]⟩

private theorem abs_div_d_r_le {r H : ℝ} (hr : |r| < 1) (hk : |k| ≤ 1)
    (he : ∀ τ : ℝ, |τ| = 1 → |H - τ * k| ≤ V * (1 - τ * r)) :
    |(H - r * k) / d_r r| ≤ (V + 1) / (1 + |r|) := by
  obtain ⟨τ, hτ, hnear⟩ := exists_sign_mul_eq_abs r
  have hpos := sub_pos.mpr hr
  have hdist : |τ - r| = 1 - |r| := by
    calc
      _ = |τ * (τ - r)| := by rw [abs_mul, hτ, one_mul]
      _ = _ := by rw [mul_sub, ← sq, ← sq_abs τ, hτ, one_pow, hnear, abs_of_pos hpos]
  have hk' : |τ * k - r * k| ≤ 1 - |r| := by
    rw [← sub_mul, abs_mul, hdist]
    exact mul_le_of_le_one_right hpos.le hk
  have hH := he τ hτ
  rw [hnear] at hH
  have hd : d_r r = (1 + |r|) * (1 - |r|) := by rw [← sq_sub_sq, one_pow, sq_abs, d_r]
  rw [abs_div, hd, abs_of_pos (mul_pos (by positivity) hpos)]
  calc
    _ ≤ (V + 1) * (1 - |r|) / ((1 + |r|) * (1 - |r|)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [add_mul, one_mul]
      exact (abs_sub_le _ _ _).trans (add_le_add hH hk')
    _ = _ := mul_div_mul_right _ _ hpos.ne'

theorem abs_normalizedValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : 3 / 2 ≤ V) (hp : p ∈ stripBox b) :
    |normalizedValue b Q p| ≤ (V + 1) / (1 + |tanh p.2.2|) :=
  abs_div_d_r_le (abs_tanh_lt_one _) (abs_le.mpr hp.2.1)
    (fun _ hτ => abs_stripH_sub_le hq hb hV hp hτ)

theorem abs_normalizedValue_le_three (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ stripBox b) :
    |normalizedValue b Q p| ≤ 3 := by
  refine (abs_normalizedValue_le hq hb hV₀ hp).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [hV, abs_nonneg (tanh p.2.2)]

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
