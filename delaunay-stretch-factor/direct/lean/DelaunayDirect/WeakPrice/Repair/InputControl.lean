module

public import DelaunayDirect.WeakPrice.Repair.Residuals

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set

variable {f g : Reading} {p T k Z W R σ : ℝ} {J K : Jet}

def reflectPoint (y : Triple) : Triple := (1 - y.1, -y.2.1, y.2.2)

def sharp (f : Reading) : Reading := fun T k Z => -f (1 - T) (-k) Z

theorem reflectPoint_involutive : Function.Involutive reflectPoint := by
  intro y
  simp [reflectPoint]

theorem reflectPoint_isometry : Isometry reflectPoint := by
  refine Isometry.of_dist_eq fun y y' => ?_
  simp only [reflectPoint, Prod.dist_eq, dist_sub_left, dist_neg_neg]

private theorem flip_mem (ht : T ∈ Icc (0 : ℝ) 1) : 1 - T ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private theorem neg_label (hk : k ∈ Icc (-1 : ℝ) 1) : -k ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp ((abs_neg k).trans_le (abs_le.mpr hk))

theorem reflectPoint_mapsTo_Q : MapsTo reflectPoint Q Q :=
  fun _ hy => ⟨flip_mem hy.1, neg_label hy.2.1, hy.2.2⟩

theorem Input.sharp (hf : Input f p) : Input (sharp f) p := by
  refine ⟨hf.price, ?_, ?_, ?_, ?_, ?_⟩
  · intro T ht k hk
    obtain ⟨h₀, h₁⟩ := hf.ends _ (flip_mem ht) _ (neg_label hk)
    simp [Repair.sharp, h₀, h₁]
  · intro T ht k hk Z hz
    unfold Repair.sharp
    rw [hf.reverse _ (flip_mem ht) _ (neg_label hk) _ hz]
    ring
  · intro T ht Z hz k hk l hl
    have h := hf.label _ (flip_mem ht) _ hz (-l) (neg_label ⟨hk.1.trans hl.1, hl.2⟩)
      (-k) ⟨neg_le_neg hl.1, (neg_label hk).2⟩
    unfold Repair.sharp
    constructor <;> linarith [h.1, h.2]
  · intro T ht k hk y hy Z hz
    unfold Repair.sharp
    rw [neg_sub_neg, abs_sub_comm]
    exact hf.position _ (flip_mem ht) _ (neg_label hk) _ hy _ hz
  · let S : Set Triple := Ioo 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1
    have hm : MapsTo reflectPoint S S := fun _ hy =>
      ⟨⟨sub_pos.mpr hy.1.2, sub_lt_self _ hy.1.1⟩, neg_label hy.2.1, hy.2.2⟩
    have hL := reflectPoint_isometry.lipschitzWith.lipschitzOnWith.mapsToRestrict hm
    exact locallyLipschitzOn_iff_restrict.mpr (hf.regular.restrict.comp hL.locallyLipschitz).neg

theorem Input.midpoint (hf : Input f p) (hg : Input g p) :
    Input (fun T k Z => (f T k Z + g T k Z) / 2) p := by
  refine ⟨hf.price, ?_, ?_, ?_, ?_, ?_⟩
  · intro T ht k hk
    rw [(hf.ends _ ht _ hk).1, (hf.ends _ ht _ hk).2,
      (hg.ends _ ht _ hk).1, (hg.ends _ ht _ hk).2]
    constructor <;> ring
  · intro T ht k hk Z hz
    rw [hf.reverse _ ht _ hk _ hz, hg.reverse _ ht _ hk _ hz]
    ring
  · intro T ht Z hz k hk l hl
    obtain ⟨ha, hb⟩ := hf.label _ ht _ hz _ hk _ hl
    obtain ⟨hc, hd⟩ := hg.label _ ht _ hz _ hk _ hl
    constructor <;> linarith
  · intro T ht k hk y hy Z hz
    obtain ⟨ha, hb⟩ := abs_le.mp (hf.position _ ht _ hk _ hy _ hz)
    obtain ⟨hc, hd⟩ := abs_le.mp (hg.position _ ht _ hk _ hy _ hz)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have half : LocallyLipschitz (fun q : ℝ => q / 2) := by
      simpa only [smul_eq_mul, div_eq_inv_mul] using
        (lipschitzWith_smul (β := ℝ) (2 : ℝ)⁻¹).locallyLipschitz
    exact locallyLipschitzOn_iff_restrict.mpr (half.comp (hf.regular.add hg.regular).restrict)

theorem Input.symmReading (hf : Input f p) : Input (symmReading f) p :=
  hf.midpoint hf.sharp

theorem z_mem (hR : |R| ≤ 1) : z R ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hR
  unfold z
  constructor <;> linarith

theorem Input.H_reverse (hf : Input f p) (ht : T ∈ Icc 0 1) (hk : |k| ≤ 1) (hR : |R| ≤ 1) :
    H f T (-k) (-R) = H f T k R := by
  unfold H
  rw [hf.reverse _ ht _ (abs_le.mp hk) _ (z_mem hR), show z (-R) = 1 - z R by unfold z; ring]
  ring

theorem H_symm_reflect (f : Reading) (T k R : ℝ) :
    H (symmReading f) (1 - T) (-k) R = -H (symmReading f) T k R := by
  simp only [H, symmReading, sub_sub_cancel, neg_neg]
  ring

theorem Input.P_reverse (hf : Input f p) (hW : 0 < W) (hk : |k| ≤ 1) (U : ℝ) :
    P f W (-k) (-U) = P f W k U := by
  unfold P
  rw [tanh_neg, hf.H_reverse (Ioo_subset_Icc_self (t_mem hW)) hk (abs_tanh_lt_one U).le,
    neg_mul_neg, d, neg_sq, d]

theorem P_symm_reflect (f : Reading) (hW : 0 < W) (k U : ℝ) :
    P (symmReading f) W⁻¹ (-k) U = -P (symmReading f) W k U := by
  have ht : t W⁻¹ = 1 - t W := by unfold t; field_simp; ring
  unfold P
  rw [ht, H_symm_reflect]
  ring

theorem P_symm_odd (f : Reading) (k U : ℝ) :
    P (symmReading f) 1 (-k) U = -P (symmReading f) 1 k U := by
  simpa only [inv_one] using P_symm_reflect f zero_lt_one k U

theorem Input.H_endpoint (hf : Input f p) (ht : T ∈ Icc 0 1) (hk : |k| ≤ 1)
    (hR : |R| ≤ 1) (hσ : IsSign σ) : |H f T k R - σ * k| ≤ p * (1 - σ * R) := by
  have hz := z_mem hR
  have hp := hf.position _ ht _ (abs_le.mp hk) _ hz
  obtain ⟨h₀, h₁⟩ := hf.ends _ ht _ (abs_le.mp hk)
  unfold H
  rcases hσ with rfl | rfl
  · have he := hp 0 (left_mem_Icc.mpr zero_le_one)
    rw [h₀, sub_zero, sub_zero, abs_of_nonneg hz.1] at he
    obtain ⟨hl, hu⟩ := abs_le.mp he
    unfold z at hl hu ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have he := hp 1 (right_mem_Icc.mpr zero_le_one)
    rw [h₁, abs_of_nonpos (sub_nonpos.mpr hz.2)] at he
    obtain ⟨hl, hu⟩ := abs_le.mp he
    unfold z at hl hu ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Input.H_sub_rk (hf : Input f p) (ht : T ∈ Icc 0 1) (hk : |k| ≤ 1) (hR : |R| ≤ 1) :
    |H f T k R - R * k| ≤ (p + 1) * (1 - |R|) := by
  obtain ⟨σ, hs, he, hd⟩ : ∃ σ, IsSign σ ∧ σ * R = |R| ∧ |σ - R| = 1 - |R| := by
    rcases le_total 0 R with hr | hr
    · exact ⟨1, Or.inr rfl, by rw [one_mul, abs_of_nonneg hr],
        by rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hR).2), abs_of_nonneg hr]⟩
    · refine ⟨-1, Or.inl rfl, by rw [neg_one_mul, abs_of_nonpos hr], ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr (abs_le.mp hR).1), abs_of_nonpos hr]
      ring
  calc
    _ ≤ |H f T k R - σ * k| + |σ * k - R * k| := abs_sub_le _ _ _
    _ ≤ p * (1 - σ * R) + (1 - |R|) := by
      refine add_le_add (hf.H_endpoint ht hk hR hs) ?_
      rw [← sub_mul, abs_mul, hd]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hR) hk
    _ = _ := by rw [he]; ring

theorem Input.abs_P_le (hf : Input f p) (hW : 0 < W) (hk : |k| ≤ 1) (U : ℝ) :
    |P f W k U| ≤ (p + 1) / (1 + |tanh U|) := by
  have hr := abs_tanh_lt_one U
  rw [P, abs_div, abs_of_pos (d_pos hr), div_le_iff₀ (d_pos hr),
    show d (tanh U) = (1 + |tanh U|) * (1 - |tanh U|) by rw [d, ← sq_abs]; ring,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact hf.H_sub_rk (Ioo_subset_Icc_self (t_mem hW)) hk hr.le

theorem Input.abs_P_le_three (hf : Input f p) (hW : 0 < W) (hk : |k| ≤ 1) (U : ℝ) :
    |P f W k U| ≤ 3 := by
  refine (hf.abs_P_le hW hk U).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  linarith [hf.price.2, abs_nonneg (tanh U)]

def UpperUnit (l m : ℝ) : Prop := 0 ≤ m ∧ l ^ 2 + m ^ 2 = 1

theorem UpperUnit.dot_le_cone {l m : ℝ} (hl : UpperUnit l m) (a b : ℝ) :
    l * a + m * b ≤ cone a b := by
  calc
    _ ≤ l * a + m * max b 0 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hl.1)
    _ ≤ cone a b := by
      apply le_sqrt_of_sq_le
      have he := congrArg (fun q => q * (a ^ 2 + (max b 0) ^ 2)) hl.2
      nlinarith only [he, sq_nonneg (l * max b 0 - m * a)]

theorem cone_attained (a b : ℝ) :
    ∃ l m : ℝ, UpperUnit l m ∧ l * a + m * b = cone a b := by
  rcases le_or_gt b 0 with hb | hb
  · have he : cone a b = |a| := by simp [cone, max_eq_right hb, sqrt_sq_eq_abs]
    rw [he]
    rcases le_total 0 a with ha | ha
    · exact ⟨1, 0, by norm_num [UpperUnit], by simp [abs_of_nonneg ha]⟩
    · exact ⟨-1, 0, by norm_num [UpperUnit], by simp [abs_of_nonpos ha]⟩
  · have hp : 0 < cone a b := by unfold cone; rw [max_eq_left hb.le]; positivity
    have hsq : cone a b ^ 2 = a ^ 2 + b ^ 2 := by
      rw [cone, max_eq_left hb.le, sq_sqrt (by positivity)]
    refine ⟨a / cone a b, b / cone a b, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← hsq, div_self (by positivity)]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hp.ne']
      nlinarith only [hsq]

theorem cone_le_iff_forall {a b q : ℝ} :
    cone a b ≤ q ↔ ∀ l m, UpperUnit l m → l * a + m * b ≤ q := by
  constructor
  · exact fun h _ _ hl => (hl.dot_le_cone a b).trans h
  · intro h
    obtain ⟨l, m, hl, he⟩ := cone_attained a b
    exact he.symm.trans_le (h l m hl)

variable {α β : ℝ}

theorem cone_mix (ha : 0 ≤ α) (hb : 0 ≤ β) (a b a' b' : ℝ) :
    cone (α * a + β * a') (α * b + β * b') ≤ α * cone a b + β * cone a' b' := by
  refine cone_le_iff_forall.mpr fun l m hl => ?_
  calc
    _ = α * (l * a + m * b) + β * (l * a' + m * b') := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hl.dot_le_cone a b) ha)
      (mul_le_mul_of_nonneg_left (hl.dot_le_cone a' b') hb)

def Jet.mix (J K : Jet) (α β : ℝ) : Jet :=
  ⟨α * J.val + β * K.val, α * J.d₁ + β * K.d₁, α * J.d₂ + β * K.d₂, α * J.d₃ + β * K.d₃⟩

private theorem posPart_mix {a b q : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hq : q ≤ α * a + β * b) :
    max q 0 ≤ α * max a 0 + β * max b 0 :=
  max_le (hq.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))

theorem M_mix (ha : 0 ≤ α) (hb : 0 ≤ β) (J K : Jet) :
    M (J.mix K α β) ≤ α * M J + β * M K := by
  unfold M
  apply posPart_mix ha hb
  exact le_of_eq (by simp only [Jet.mix]; ring)

theorem E_mix (ha : 0 ≤ α) (hb : 0 ≤ β) (hs : α + β = 1) (p T k Z : ℝ) (J K : Jet) :
    E p T k Z (J.mix K α β) ≤ α * E p T k Z J + β * E p T k Z K := by
  have hB : Bf T k Z (J.mix K α β) = α * Bf T k Z J + β * Bf T k Z K := by
    simp only [Bf, Jet.mix]; ring
  have hz : ell T * Z * (J.mix K α β).d₃ = α * (ell T * Z * J.d₃) + β * (ell T * Z * K.d₃) := by
    simp only [Jet.mix]; ring
  unfold E
  apply posPart_mix ha hb
  rw [hB, hz]
  have hp := congrArg (fun q => q * (ell T * Z * p)) hs
  linarith only [hp, cone_mix ha hb (ell T * Z * J.d₃) (Bf T k Z J)
    (ell T * Z * K.d₃) (Bf T k Z K)]

def Jet.sharp (J : Jet) : Jet := ⟨-J.val, J.d₁, J.d₂, -J.d₃⟩

theorem HasJet.sharp (h : HasJet f (1 - T) (-k) Z J) :
    HasJet (sharp f) T k Z J.sharp := by
  refine ⟨congrArg Neg.neg h.value, ?_, ?_, h.third.fun_neg⟩
  · exact (h.first.comp T ((hasDerivAt_id' T).const_sub 1)).fun_neg.congr_deriv
      (by simp [Jet.sharp])
  · exact (h.second.comp k (hasDerivAt_id' k).fun_neg).fun_neg.congr_deriv
      (by simp [Jet.sharp])

theorem HasJet.symmReading (h : HasJet f T k Z J) (h' : HasJet f (1 - T) (-k) Z K) :
    HasJet (symmReading f) T k Z (J.mix K.sharp (1/2) (1/2)) := by
  have hs := h'.sharp
  refine ⟨?_, ((h.first.fun_add hs.first).div_const 2).congr_deriv ?_,
    ((h.second.fun_add hs.second).div_const 2).congr_deriv ?_,
    ((h.third.fun_add hs.third).div_const 2).congr_deriv ?_⟩
  · change (f T k Z + Repair.sharp f T k Z) / 2 = _
    rw [h.value, hs.value]
    simp only [Jet.mix]; ring
  all_goals simp only [Jet.mix]; ring

theorem lambda_reflect (T : ℝ) : lambda (1 - T) = lambda T := by
  simp only [lambda, sub_sub_cancel, add_comm]

theorem ell_reflect (T : ℝ) : ell (1 - T) = ell T := by
  simp only [ell, lambda_reflect, sub_sub_cancel]; ring

theorem cosPhi_reflect (T : ℝ) : cosPhi (1 - T) = -cosPhi T := by
  simp only [cosPhi, lambda_reflect]; ring

theorem Bf_sharp (T k Z : ℝ) (J : Jet) : Bf T k Z J.sharp = Bf (1 - T) (-k) Z J := by
  simp only [Bf, cosPhi_reflect, sub_sub_cancel, Jet.sharp]; ring

theorem E_sharp (p T k Z : ℝ) (J : Jet) : E p T k Z J.sharp = E p (1 - T) (-k) Z J := by
  rw [E, E, Bf_sharp, ell_reflect]
  simp [cone, Jet.sharp]

theorem M_sharp (J : Jet) : M J.sharp = M J := rfl

def residual (f : Reading) (p : ℝ) (y : Triple) :=
  E p y.1 y.2.1 y.2.2 (jet f y.1 y.2.1 y.2.2) + M (jet f y.1 y.2.1 y.2.2)

theorem residual_nonneg (f : Reading) (p : ℝ) (y : Triple) : 0 ≤ residual f p y :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem HasJet.symmReading_residual_le (h : HasJet f T k Z J) (h' : HasJet f (1 - T) (-k) Z K)
    (p : ℝ) : residual (Repair.symmReading f) p (T, k, Z) ≤
      (residual f p (T, k, Z) + residual f p (reflectPoint (T, k, Z))) / 2 := by
  simp only [residual, reflectPoint, h.jet_eq, h'.jet_eq, (h.symmReading h').jet_eq]
  have ha : (0 : ℝ) ≤ 1/2 := by norm_num
  have hE := E_mix ha ha (by norm_num) p T k Z J K.sharp
  have hM := M_mix ha ha J K.sharp
  rw [E_sharp] at hE
  rw [M_sharp] at hM
  linarith only [hE, hM]

end DelaunayDirect.WeakPrice.Repair
