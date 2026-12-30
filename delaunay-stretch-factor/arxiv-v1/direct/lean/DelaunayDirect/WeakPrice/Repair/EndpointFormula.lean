module

public import DelaunayDirect.WeakPrice.Repair.EndpointScales
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped ContDiff

variable {V A k r σ τ : ℝ}

def signedTest (τ p X C k r : ℝ) (J : Jet) : ℝ :=
  N τ X C k r J - X * (1 - τ * r) * √(p ^ 2 - J.d₃ ^ 2)

theorem centeredTests_iff_signedTest (p X C k r : ℝ) (J : Jet) :
    CenteredTests p X C k r J ↔
      |J.d₂| ≤ 1 ∧ J.d₁ ≤ 0 ∧ |J.d₃| ≤ p ∧
        ∀ τ, IsSign τ → signedTest τ p X C k r J ≤ 0 := by
  simp only [CenteredTests, signedTest, sub_nonpos]

theorem IsSign.mul_self (hσ : IsSign σ) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem IsSign.eq_or_eq_neg (hτ : IsSign τ) (hσ : IsSign σ) : τ = σ ∨ τ = -σ := by
  rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num

namespace Level

variable (l : Level)

def W (V : ℝ) : ℝ := V + l.ε + l.ε / 2
def b₀ (V : ℝ) : ℝ := V + l.ε + l.ε / 4

def endpointRate (V : ℝ) : ℝ := arcsin (l.b₀ V / l.W V) / (π / 2)

def A₀ (V A : ℝ) : ℝ := l.W V * sin (l.endpointRate V * (π / 2 - A))
def d_A (V A : ℝ) : ℝ := √(l.W V ^ 2 - l.A₀ V A ^ 2)

theorem three_halves_lt_b₀ (hV : V ∈ Icc (3/2) (8/5)) : 3 / 2 < l.b₀ V := by
  rw [b₀]
  linarith only [hV.1, l.ε_pos]

theorem b₀_lt_W (V : ℝ) : l.b₀ V < l.W V := by
  rw [b₀, W]
  linarith only [l.ε_pos]

theorem W_lt_V₂ (V : ℝ) : l.W V < V + 2 * l.ε := by
  rw [W]
  linarith only [l.ε_pos]

theorem V₂_lt_V₃ (V : ℝ) : V + 2 * l.ε < V + 3 * l.ε := by
  linarith only [l.ε_pos]

theorem V₃_lt_two (hV : V ∈ Icc (3/2) (8/5)) : V + 3 * l.ε < 2 := by
  linarith only [hV.2, l.ε_le]

theorem W_pos (hV : V ∈ Icc (3/2) (8/5)) : 0 < l.W V :=
  (lt_trans (by norm_num) (l.three_halves_lt_b₀ hV)).trans (l.b₀_lt_W V)

theorem W_lt_two (hV : V ∈ Icc (3/2) (8/5)) : l.W V < 2 :=
  (l.W_lt_V₂ V).trans ((l.V₂_lt_V₃ V).trans (l.V₃_lt_two hV))

theorem b₀_div_W_mem (hV : V ∈ Icc (3/2) (8/5)) : l.b₀ V / l.W V ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (lt_trans (by norm_num) (l.three_halves_lt_b₀ hV)) (l.W_pos hV),
    (div_lt_one (l.W_pos hV)).mpr (l.b₀_lt_W V)⟩

theorem endpointRate_mem (hV : V ∈ Icc (3/2) (8/5)) : l.endpointRate V ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (arcsin_pos.mpr (l.b₀_div_W_mem hV).1) pi_div_two_pos,
    (div_lt_one pi_div_two_pos).mpr (arcsin_lt_pi_div_two.mpr (l.b₀_div_W_mem hV).2)⟩

theorem endpointAngle_mem (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2)) :
    l.endpointRate V * (π / 2 - A) ∈ Icc 0 (π / 2) := by
  have h := l.endpointRate_mem hV
  have hd := sub_nonneg.mpr ha.2
  exact ⟨mul_nonneg h.1.le hd, (mul_le_of_le_one_left hd h.2.le).trans (sub_le_self _ ha.1)⟩

theorem A₀_zero (hV : V ∈ Icc (3/2) (8/5)) : l.A₀ V 0 = l.b₀ V := by
  have h := l.b₀_div_W_mem hV
  rw [A₀, sub_zero, endpointRate, div_mul_cancel₀ _ pi_div_two_pos.ne',
    sin_arcsin ((neg_nonpos.mpr zero_le_one).trans h.1.le) h.2.le,
    mul_div_cancel₀ _ (l.W_pos hV).ne']

theorem A₀_pi_div_two (V : ℝ) : l.A₀ V (π / 2) = 0 := by simp [A₀]

theorem A₀_nonneg (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2)) : 0 ≤ l.A₀ V A := by
  have h := l.endpointAngle_mem hV ha
  exact mul_nonneg (l.W_pos hV).le
    (sin_nonneg_of_nonneg_of_le_pi h.1 (h.2.trans (half_le_self pi_pos.le)))

theorem A₀_le_W (hV : V ∈ Icc (3/2) (8/5)) (A : ℝ) : l.A₀ V A ≤ l.W V :=
  mul_le_of_le_one_right (l.W_pos hV).le (sin_le_one _)

theorem d_A_nonneg (V A : ℝ) : 0 ≤ l.d_A V A := sqrt_nonneg _

theorem d_A_le_W (hV : V ∈ Icc (3/2) (8/5)) (A : ℝ) : l.d_A V A ≤ l.W V :=
  (sqrt_le_left (l.W_pos hV).le).mpr (sub_le_self _ (sq_nonneg _))

theorem d_A_eq_cos (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2)) :
    l.d_A V A = l.W V * cos (l.endpointRate V * (π / 2 - A)) := by
  have h := l.endpointAngle_mem hV ha
  rw [cos_eq_sqrt_one_sub_sin_sq ((neg_nonpos.mpr pi_div_two_pos.le).trans h.1) h.2,
    d_A, A₀, mul_pow, ← mul_one_sub, sqrt_mul (sq_nonneg _), sqrt_sq (l.W_pos hV).le]

theorem hasDerivAt_A₀ (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2)) :
    HasDerivAt (l.A₀ V) (-l.endpointRate V * l.d_A V A) A := by
  have h := ((hasDerivAt_id' A).const_sub (π / 2)).const_mul (l.endpointRate V)
  refine (h.sin.const_mul (l.W V)).congr_deriv ?_
  rw [l.d_A_eq_cos hV ha]
  ring

theorem cos_mul_A₀_add_sin_mul_d_A (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2)) :
    cos A * l.A₀ V A + sin A * l.d_A V A =
      l.W V * sin (l.endpointRate V * (π / 2) + (1 - l.endpointRate V) * A) := by
  rw [l.d_A_eq_cos hV ha, A₀, show l.endpointRate V * (π / 2) + (1 - l.endpointRate V) * A =
    l.endpointRate V * (π / 2 - A) + A by ring, sin_add]
  ring

theorem b₀_le_cos_mul_A₀_add_sin_mul_d_A (hV : V ∈ Icc (3/2) (8/5))
    (ha : A ∈ Icc 0 (π / 2)) : l.b₀ V ≤ cos A * l.A₀ V A + sin A * l.d_A V A := by
  have h := l.endpointRate_mem hV
  have hd := sub_nonneg.mpr h.2.le
  rw [l.cos_mul_A₀_add_sin_mul_d_A hV ha, ← l.A₀_zero hV, A₀, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (l.W_pos hV).le
  refine sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans (mul_nonneg h.1.le pi_div_two_pos.le)) ?_
    (le_add_of_nonneg_right (mul_nonneg hd ha.1))
  linarith only [mul_le_mul_of_nonneg_left ha.2 hd]

def endpointD (V σ : ℝ) : Reading :=
  fun A k r => σ * k + (1 - σ * r) * l.A₀ V A

theorem endpointD_eq (V A k : ℝ) (hσr : σ * r = |r|) :
    l.endpointD V σ A k r = σ * k + y r * l.A₀ V A := by
  rw [endpointD, y_eq_of_sign hσr]

theorem contDiff_endpointD (V σ : ℝ) : ContDiff ℝ ∞ (onTriple (l.endpointD V σ)) := by
  unfold onTriple endpointD A₀
  fun_prop

theorem endpointD_endpoint (V A k : ℝ) (hσ : IsSign σ) :
    l.endpointD V σ A k σ = σ * k := by simp [endpointD, hσ.mul_self]

theorem endpointD_pi_div_two (V σ k r : ℝ) : l.endpointD V σ (π / 2) k r = σ * k := by
  simp [endpointD, l.A₀_pi_div_two]

theorem endpointD_odd (V σ k r : ℝ) :
    l.endpointD V σ (π / 2) (-k) r = -l.endpointD V σ (π / 2) k r := by
  rw [l.endpointD_pi_div_two, l.endpointD_pi_div_two, mul_neg]

theorem endpointD_reverse (V σ A k r : ℝ) :
    l.endpointD V (-σ) A (-k) (-r) = l.endpointD V σ A k r := by
  simp only [endpointD, neg_mul_neg]

theorem endpointD_sign_reverse (V A k r : ℝ) :
    l.endpointD V (SignType.sign (-r)) A (-k) (-r) = l.endpointD V (SignType.sign r) A k r := by
  rw [Left.sign_neg, SignType.coe_neg, l.endpointD_reverse]

theorem hasJet_endpointD (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2)) (σ k r : ℝ) :
    HasJet (l.endpointD V σ) A k r
      ⟨l.endpointD V σ A k r, (1 - σ * r) * (-l.endpointRate V * l.d_A V A), σ, -σ * l.A₀ V A⟩ := by
  refine ⟨rfl, ((l.hasDerivAt_A₀ hV ha).const_mul _).const_add _, ?_, ?_⟩
  · exact (((hasDerivAt_id' k).const_mul σ).add_const ((1 - σ * r) * l.A₀ V A)).congr_deriv
      (mul_one σ)
  · have h := ((hasDerivAt_id' r).const_mul σ).const_sub 1
    exact ((h.mul_const (l.A₀ V A)).const_add (σ * k)).congr_deriv (by simp)

theorem d₁_endpointD_mem (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2))
    (hr : |r| ≤ 1) (hσr : σ * r = |r|) (k : ℝ) :
    (jet (l.endpointD V σ) A k r).d₁ ∈ Icc (-2) 0 := by
  have h := l.endpointRate_mem hV
  have hd := l.d_A_nonneg V A
  have hm := mul_nonneg h.1.le hd
  rw [(l.hasJet_endpointD hV ha σ k r).jet_eq]
  simp only [mem_Icc, ← y_eq_of_sign hσr, neg_mul, mul_neg, neg_le_neg_iff, neg_nonpos]
  exact ⟨(mul_le_of_le_one_left hm (y_le_one r)).trans
    ((mul_le_of_le_one_left hd h.2.le).trans ((l.d_A_le_W hV A).trans (l.W_lt_two hV).le)),
    mul_nonneg (y_nonneg hr) hm⟩

theorem abs_d₃_endpointD (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2))
    (hσ : IsSign σ) (k r : ℝ) : |(jet (l.endpointD V σ) A k r).d₃| = l.A₀ V A := by
  rw [(l.hasJet_endpointD hV ha σ k r).jet_eq]
  exact (hσ.abs_neg_mul _).trans (abs_of_nonneg (l.A₀_nonneg hV ha))

theorem signedTest_endpointD (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2))
    (hσ : IsSign σ) (hσr : σ * r = |r|) (τ k : ℝ) :
    signedTest τ (l.W V) (sin A) (cos A) k r (jet (l.endpointD V σ) A k r) =
      (1 - τ * σ) * (1 - cos A * l.A₀ V A) + sin A * l.endpointRate V * y r * l.d_A V A -
        sin A * (1 - τ * r) * l.d_A V A := by
  have hs : (-σ * l.A₀ V A) ^ 2 = l.A₀ V A ^ 2 := by
    rw [mul_pow, neg_sq, sq σ, hσ.mul_self, one_mul]
  rw [signedTest, (l.hasJet_endpointD hV ha σ k r).jet_eq]
  simp only [N, hs, d_A, endpointD, y_eq_of_sign hσr]
  ring

theorem signedTest_endpointD_near (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2))
    (hσ : IsSign σ) (hσr : σ * r = |r|) (k : ℝ) :
    signedTest σ (l.W V) (sin A) (cos A) k r (jet (l.endpointD V σ) A k r) =
      sin A * y r * (l.endpointRate V - 1) * l.d_A V A := by
  rw [l.signedTest_endpointD hV ha hσ hσr, hσ.mul_self, y_eq_of_sign hσr]
  ring

theorem signedTest_endpointD_near_nonpos (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2))
    (hr : |r| ≤ 1) (hσ : IsSign σ) (hσr : σ * r = |r|) (k : ℝ) :
    signedTest σ (l.W V) (sin A) (cos A) k r (jet (l.endpointD V σ) A k r) ≤ 0 := by
  have hx := sin_nonneg_of_nonneg_of_le_pi ha.1 (ha.2.trans (half_le_self pi_pos.le))
  rw [l.signedTest_endpointD_near hV ha hσ hσr]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx (y_nonneg hr))
    (sub_nonpos.mpr (l.endpointRate_mem hV).2.le)) (l.d_A_nonneg V A)

theorem signedTest_endpointD_far_sub_near (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2))
    (hσ : IsSign σ) (hσr : σ * r = |r|) (k : ℝ) :
    signedTest (-σ) (l.W V) (sin A) (cos A) k r (jet (l.endpointD V σ) A k r) -
      signedTest σ (l.W V) (sin A) (cos A) k r (jet (l.endpointD V σ) A k r) =
      2 * (1 - cos A * l.A₀ V A - sin A * l.d_A V A + sin A * y r * l.d_A V A) := by
  rw [l.signedTest_endpointD hV ha hσ hσr, l.signedTest_endpointD hV ha hσ hσr,
    neg_mul σ σ, hσ.mul_self, y_eq_of_sign hσr]
  ring

theorem truncatedAngle_subset : Icc l.aₛ (π / 2) ⊆ Icc 0 (π / 2) :=
  Icc_subset_Icc_left l.aₛ_pos.le

theorem signedTest_endpointD_far_sub_near_le (hV : V ∈ Icc (3/2) (8/5))
    (ha : A ∈ Icc l.aₛ (π / 2)) (hr : |r| ≤ 1) (hz : l.ζ A r ≤ l.ζ₁)
    (hσ : IsSign σ) (hσr : σ * r = |r|) (k : ℝ) :
    signedTest (-σ) (l.W V) (sin A) (cos A) k r (jet (l.endpointD V σ) A k r) -
      signedTest σ (l.W V) (sin A) (cos A) k r (jet (l.endpointD V σ) A k r) ≤ -9 / 10 := by
  have ha' := l.truncatedAngle_subset ha
  have hxy := (mul_le_of_le_one_left (y_nonneg hr) (sin_le_one A)).trans (l.y_le_of_ζ_le_ζ₁ ha hz)
  have hd := (l.d_A_le_W hV A).trans (l.W_lt_two hV).le
  have hcost := mul_le_mul hxy hd (l.d_A_nonneg V A) (by norm_num)
  rw [l.signedTest_endpointD_far_sub_near hV ha' hσ hσr]
  linarith only [l.three_halves_lt_b₀ hV, l.b₀_le_cos_mul_A₀_add_sin_mul_d_A hV ha', hcost]

theorem signedTest_endpointD_far_le (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc l.aₛ (π / 2))
    (hr : |r| ≤ 1) (hz : l.ζ A r ≤ l.ζ₁) (hσ : IsSign σ) (hσr : σ * r = |r|) (k : ℝ) :
    signedTest (-σ) (l.W V) (sin A) (cos A) k r (jet (l.endpointD V σ) A k r) ≤ -9 / 10 := by
  have hn := l.signedTest_endpointD_near_nonpos hV (l.truncatedAngle_subset ha) hr hσ hσr k
  have hd := l.signedTest_endpointD_far_sub_near_le hV ha hr hz hσ hσr k
  exact (sub_le_iff_le_add.mp hd).trans (add_le_of_nonpos_right hn)

theorem endpointD_tests (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc l.aₛ (π / 2))
    (hr : |r| ≤ 1) (hz : l.ζ A r ≤ l.ζ₁) (hσ : IsSign σ) (hσr : σ * r = |r|) (k : ℝ) :
    CenteredTests (l.W V) (sin A) (cos A) k r (jet (l.endpointD V σ) A k r) := by
  have ha' := l.truncatedAngle_subset ha
  rw [centeredTests_iff_signedTest, l.abs_d₃_endpointD hV ha' hσ]
  refine ⟨?_, (l.d₁_endpointD_mem hV ha' hr hσr k).2, l.A₀_le_W hV A, fun τ hτ => ?_⟩
  · rw [(l.hasJet_endpointD hV ha' σ k r).jet_eq]
    exact hσ.abs_eq_one.le
  · rcases hτ.eq_or_eq_neg hσ with rfl | rfl
    · exact l.signedTest_endpointD_near_nonpos hV ha' hr hσ hσr k
    · exact (l.signedTest_endpointD_far_le hV ha hr hz hσ hσr k).trans (by norm_num)

theorem endpointD_sign_tests (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc l.aₛ (π / 2))
    (hr : |r| ≤ 1) (hz : l.ζ A r ≤ l.ζ₁) (k : ℝ) :
    let σ : ℝ := SignType.sign r
    let J := jet (l.endpointD V σ) A k r
    HasJet (l.endpointD V σ) A k r J ∧ CenteredTests (l.W V) (sin A) (cos A) k r J ∧
      signedTest (-σ) (l.W V) (sin A) (cos A) k r J ≤ -9 / 10 := by
  have hσ := l.isSign_sign_of_ζ_le_ζ₁ ha hz
  refine ⟨?_, l.endpointD_tests hV ha hr hz hσ (sign_mul_self r) k,
    l.signedTest_endpointD_far_le hV ha hr hz hσ (sign_mul_self r) k⟩
  have hj := l.hasJet_endpointD hV (l.truncatedAngle_subset ha) (SignType.sign r) k r
  rwa [hj.jet_eq]

end Level

end DelaunayDirect.WeakPrice.Repair
