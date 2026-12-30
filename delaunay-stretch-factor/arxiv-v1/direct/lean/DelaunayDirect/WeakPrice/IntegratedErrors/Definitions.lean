module

public import DelaunayDirect.WeakPrice.IntegratedErrors.Coordinates
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Real Set MeasureTheory Filter

abbrev Params := ℝ × ℝ × ℝ

def Q : Set Params := Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1

theorem measurableSet_Q : MeasurableSet Q :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

def angularStrip : Set Params := Ioo 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1

def Secants (g : ℝ → ℝ) (a b lo hi : ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
    g y - g x ∈ Icc (lo * (y - x)) (hi * (y - x))

structure ReadingLaws (f : Params → ℝ) (V : ℝ) : Prop where
  price : V ∈ Icc 1 2
  left : ∀ ⦃t k⦄, t ∈ Icc 0 1 → k ∈ Icc (-1) 1 → f (t, k, 0) = 0
  right : ∀ ⦃t k⦄, t ∈ Icc 0 1 → k ∈ Icc (-1) 1 → f (t, k, 1) = k
  reverse : ∀ ⦃t k z⦄, (t, k, z) ∈ Q → f (t, k, z) = k + f (t, -k, 1 - z)
  k_secants : ∀ ⦃t z⦄, t ∈ Icc 0 1 → z ∈ Icc 0 1 →
    Secants (fun k => f (t, k, z)) (-1) 1 0 1
  z_secants : ∀ ⦃t k⦄, t ∈ Icc 0 1 → k ∈ Icc (-1) 1 →
    Secants (fun z => f (t, k, z)) 0 1 (-V) V

def lineDeriv (g : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  if a < x ∧ x < b then deriv g x else 0

theorem Secants.lineDeriv_mem {g : ℝ → ℝ} {a b lo hi : ℝ} (hs : Secants g a b lo hi)
    (h0 : 0 ∈ Icc lo hi) (x : ℝ) : lineDeriv g a b x ∈ Icc lo hi := by
  unfold lineDeriv
  split
  · rename_i hx
    by_cases hd : DifferentiableAt ℝ g x
    · apply isClosed_Icc.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
        with y hxy hy
      have h : 0 < y - x := sub_pos.mpr hxy
      rw [slope_def_field, mem_Icc, le_div_iff₀ h, div_le_iff₀ h]
      exact hs ⟨hx.1.le, hx.2.le⟩ hy (le_of_lt hxy)
    · rwa [deriv_zero_of_not_differentiableAt hd]
  · exact h0

def dt (f : Params → ℝ) (P : Params) := lineDeriv (fun t => f (t, P.2)) 0 1 P.1
def dk (f : Params → ℝ) (P : Params) := lineDeriv (fun k => f (P.1, k, P.2.2)) (-1) 1 P.2.1
def dz (f : Params → ℝ) (P : Params) := lineDeriv (fun z => f (P.1, P.2.1, z)) 0 1 P.2.2

def angular (P : Params) (F T K Z : ℝ) : ℝ :=
  w P.1 * T + c P.1 * (F - P.2.1 * K - P.2.2 * Z) + K

def H (v : ℝ × ℝ) (P : Params) (F T K Z V : ℝ) : ℝ :=
  l P.1 * P.2.2 * Z * v.1 + angular P F T K Z * v.2 - l P.1 * P.2.2 * V

def B (f : Params → ℝ) (P : Params) := angular P (f P) (dt f P) (dk f P) (dz f P)

def E (f : Params → ℝ) (V : ℝ) (P : Params) : ℝ :=
  max (√((l P.1 * P.2.2 * dz f P) ^ 2 + (max (B f P) 0) ^ 2) - l P.1 * P.2.2 * V) 0

def M (f : Params → ℝ) (P : Params) : ℝ := max (-dt f P) 0

def A (f : Params → ℝ) (V : ℝ) : ℝ := ∫ P in Q, E f V P + M f P

structure IsWeakReading (f : Params → ℝ) (V : ℝ) : Prop extends ReadingLaws f V where
  locallyLipschitz : LocallyLipschitzOn angularStrip f
  residuals : ∀ᵐ P ∂volume.restrict Q, E f V P = 0 ∧ M f P = 0

def weakPrices : Set ℝ := {V | ∃ f, IsWeakReading f V}

def V_W : ℝ := sInf weakPrices

def upperSemicircle : Set (ℝ × ℝ) := {v | v.1 ^ 2 + v.2 ^ 2 = 1 ∧ 0 ≤ v.2}

theorem isGreatest_semicircle (a b : ℝ) :
    IsGreatest ((fun v : ℝ × ℝ => a * v.1 + b * v.2) '' upperSemicircle)
      (√(a ^ 2 + (max b 0) ^ 2)) := by
  constructor
  · let r := √(a ^ 2 + (max b 0) ^ 2)
    have hs : r ^ 2 = a ^ 2 + (max b 0) ^ 2 := sq_sqrt (by positivity)
    rcases (show 0 ≤ r from sqrt_nonneg _).eq_or_lt with hr | hr
    · have ha : a = 0 := by nlinarith [sq_nonneg (max b 0)]
      refine ⟨(1, 0), by norm_num [upperSemicircle], ?_⟩
      change a * 1 + b * 0 = r
      simpa only [ha, mul_one, mul_zero, add_zero] using hr
    have hb : b * max b 0 = (max b 0) ^ 2 := by
      rcases le_total b 0 with h | h
      · simp [max_eq_right h]
      · rw [max_eq_left h, sq]
    refine ⟨(a / r, max b 0 / r), ⟨?_, div_nonneg (le_max_right _ _) hr.le⟩, ?_⟩
    · dsimp only
      rw [div_pow, div_pow, ← add_div, ← hs, div_self (pow_ne_zero _ hr.ne')]
    · change a * (a / r) + b * (max b 0 / r) = r
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← sq, hb, ← hs, sq,
        mul_div_cancel_right₀ _ hr.ne']
  · rintro _ ⟨v, hv, rfl⟩
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left b 0) hv.2)).trans ?_
    apply le_sqrt_of_sq_le
    calc
      _ ≤ (a ^ 2 + (max b 0) ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
        nlinarith only [sq_nonneg (a * v.2 - max b 0 * v.1)]
      _ = _ := by rw [hv.1, mul_one]

theorem isGreatest_H (P : Params) (F T K Z V : ℝ) :
    IsGreatest ((fun v => H v P F T K Z V) '' upperSemicircle)
      (√((l P.1 * P.2.2 * Z) ^ 2 + (max (angular P F T K Z) 0) ^ 2) - l P.1 * P.2.2 * V) := by
  obtain ⟨⟨v, hv, he⟩, hmax⟩ := isGreatest_semicircle (l P.1 * P.2.2 * Z) (angular P F T K Z)
  refine ⟨⟨v, hv, congrArg (· - l P.1 * P.2.2 * V) he⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact sub_le_sub (hmax ⟨u, hu, rfl⟩) le_rfl

variable {f : Params → ℝ} {V : ℝ} {P : Params}

theorem E_nonneg (f : Params → ℝ) (V : ℝ) (P : Params) : 0 ≤ E f V P := le_max_right _ _
theorem M_nonneg (f : Params → ℝ) (P : Params) : 0 ≤ M f P := le_max_right _ _

theorem A_nonneg (f : Params → ℝ) (V : ℝ) : 0 ≤ A f V :=
  integral_nonneg fun P => add_nonneg (E_nonneg f V P) (M_nonneg f P)

theorem E_le_iff {s : ℝ} (hs : 0 ≤ s) :
    E f V P ≤ s ↔ ∀ v ∈ upperSemicircle, H v P (f P) (dt f P) (dk f P) (dz f P) V ≤ s := by
  obtain ⟨⟨v, hv, he⟩, hmax⟩ := isGreatest_H P (f P) (dt f P) (dk f P) (dz f P) V
  rw [E, B, max_le_iff, and_iff_left hs]
  exact ⟨fun h u hu => (hmax ⟨u, hu, rfl⟩).trans h, fun h => he ▸ h v hv⟩

theorem H_le_E (f : Params → ℝ) (V : ℝ) (P : Params) {v : ℝ × ℝ} (hv : v ∈ upperSemicircle) :
    H v P (f P) (dt f P) (dk f P) (dz f P) V ≤ E f V P :=
  (E_le_iff (E_nonneg f V P)).mp le_rfl v hv

theorem B_le (f : Params → ℝ) (V : ℝ) (P : Params) :
    B f P ≤ l P.1 * P.2.2 * V + E f V P := by
  have h := H_le_E f V P (v := (0, 1)) (by norm_num [upperSemicircle])
  simpa only [H, mul_zero, zero_add, mul_one, B] using sub_le_iff_le_add'.mp h

namespace ReadingLaws

theorem price_nonneg (hf : ReadingLaws f V) : 0 ≤ V := zero_le_one.trans hf.price.1

theorem abs_le_two (hf : ReadingLaws f V) (hP : P ∈ Q) : |f P| ≤ 2 := by
  have hz := hf.z_secants hP.1 hP.2.1 (left_mem_Icc.mpr zero_le_one) hP.2.2 hP.2.2.1
  simp only [hf.left hP.1 hP.2.1, sub_zero, neg_mul] at hz
  exact (abs_le.mpr hz).trans ((mul_le_of_le_one_right hf.price_nonneg hP.2.2.2).trans hf.price.2)

theorem dk_mem (hf : ReadingLaws f V) (hP : P ∈ Q) : dk f P ∈ Icc 0 1 :=
  (hf.k_secants hP.1 hP.2.2).lineDeriv_mem ⟨le_rfl, zero_le_one⟩ _

theorem abs_dz_le (hf : ReadingLaws f V) (hP : P ∈ Q) : |dz f P| ≤ V :=
  abs_le.mpr ((hf.z_secants hP.1 hP.2.1).lineDeriv_mem
    ⟨neg_nonpos.mpr hf.price_nonneg, hf.price_nonneg⟩ _)

theorem abs_remainder_le (hf : ReadingLaws f V) (hP : P ∈ Q) :
    |f P - P.2.1 * dk f P - P.2.2 * dz f P| ≤ 5 := by
  have hk : |P.2.1 * dk f P| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (hf.dk_mem hP).1]
    exact (mul_le_of_le_one_left (hf.dk_mem hP).1 (abs_le.mpr hP.2.1)).trans (hf.dk_mem hP).2
  have hz : |P.2.2 * dz f P| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hP.2.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hP.2.2.2).trans ((hf.abs_dz_le hP).trans hf.price.2)
  refine (abs_sub _ _).trans ?_
  linarith only [abs_sub (f P) (P.2.1 * dk f P), hf.abs_le_two hP, hk, hz]

theorem weighted_abs_dt_le (hf : ReadingLaws f V) (hP : P ∈ Q) :
    w P.1 * |dt f P| ≤ 8 + E f V P + M f P := by
  rcases le_total 0 (dt f P) with ht | ht
  · rw [abs_of_nonneg ht]
    have hv : l P.1 * P.2.2 * V ≤ 2 := by
      have hl : l P.1 * P.2.2 ≤ 1 :=
        (mul_le_of_le_one_left hP.2.2.1 ((le_abs_self _).trans (abs_l_le _))).trans hP.2.2.2
      exact (mul_le_of_le_one_left hf.price_nonneg hl).trans hf.price.2
    have hc : |c P.1 * (f P - P.2.1 * dk f P - P.2.2 * dz f P)| ≤ 5 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_c_le _)).trans (hf.abs_remainder_le hP)
    have hb := B_le f V P
    unfold B angular at hb
    linarith only [hb, hv, (hf.dk_mem hP).1, (abs_le.mp hc).1, M_nonneg f P]
  · rw [abs_of_nonpos ht]
    have hw : w P.1 ≤ 1 := (w_le_quarter _).trans (by norm_num)
    refine (mul_le_of_le_one_left (neg_nonneg.mpr ht) hw).trans ?_
    exact (le_max_left _ _).trans (le_add_of_nonneg_left (by linarith [E_nonneg f V P]))

end ReadingLaws

theorem one_mem_lowerBounds_weakPrices : 1 ∈ lowerBounds weakPrices := by
  rintro V ⟨f, hf⟩
  exact hf.price.1

namespace IsWeakReading

theorem ae_H_nonpos (hf : IsWeakReading f V) :
    ∀ᵐ P ∂volume.restrict Q, ∀ v ∈ upperSemicircle,
      H v P (f P) (dt f P) (dk f P) (dz f P) V ≤ 0 := by
  filter_upwards [hf.residuals] with P h
  exact (E_le_iff le_rfl).mp h.1.le

theorem ae_weighted_dt (hf : IsWeakReading f V) :
    ∀ᵐ P ∂volume.restrict Q, w P.1 * dt f P ∈ Icc 0 8 := by
  filter_upwards [ae_restrict_mem measurableSet_Q, hf.residuals] with P hP h
  have ht : 0 ≤ dt f P := neg_nonpos.mp ((le_max_left _ _).trans_eq h.2)
  have hb := hf.toReadingLaws.weighted_abs_dt_le hP
  rw [abs_of_nonneg ht, h.1, h.2, add_zero, add_zero] at hb
  exact ⟨mul_nonneg (w_nonneg hP.1) ht, hb⟩

theorem V_W_le (hf : IsWeakReading f V) : V_W ≤ V :=
  csInf_le (s := weakPrices) ⟨1, one_mem_lowerBounds_weakPrices⟩ ⟨f, hf⟩

end IsWeakReading

end DelaunayDirect.WeakPrice.IntegratedErrors
