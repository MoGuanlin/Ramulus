module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Real Set

def ε (b : ℕ) : ℝ := (2 : ℝ) ^ (-(b : ℤ))
def s (b : ℕ) : ℝ := ε b ^ 5
def T (b : ℕ) : ℝ := (ε b)⁻¹ ^ 3
def M (b : ℕ) : ℝ := (ε b)⁻¹ ^ 10
def R (b : ℕ) : ℝ := (2 : ℝ) ^ M b
def N (b : ℕ) : ℝ := R b ^ 9
def H₀ (b : ℕ) : ℝ := R b ^ 8
def h₀ (b : ℕ) : ℝ := ε b ^ 48
def B (b : ℕ) : ℝ := (ε b)⁻¹ ^ 11
def ρ (b : ℕ) : ℝ := ε b ^ 7
def α (b : ℕ) : ℝ := ε b ^ 21

def vertexLimit (b : ℕ) : ℕ := (2 ^ (2 ^ (b * 10) : ℕ)) ^ 9
def stepLimit (b : ℕ) : ℕ := (2 ^ (2 ^ (b * 10) : ℕ)) ^ 8

theorem ε_eq_inv_pow (b : ℕ) : ε b = ((2 : ℝ) ^ b)⁻¹ := by
  rw [ε, zpow_neg, zpow_natCast]

theorem ε_pos (b : ℕ) : 0 < ε b := by rw [ε_eq_inv_pow]; positivity

theorem ε_le_one (b : ℕ) : ε b ≤ 1 := by
  rw [ε_eq_inv_pow]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem s_pos (b : ℕ) : 0 < s b := pow_pos (ε_pos b) _

theorem s_le_one (b : ℕ) : s b ≤ 1 := pow_le_one₀ (ε_pos b).le (ε_le_one b)

theorem R_pos (b : ℕ) : 0 < R b := rpow_pos_of_pos zero_lt_two _

theorem H₀_pos (b : ℕ) : 0 < H₀ b := pow_pos (R_pos b) _

theorem R_eq_pow (b : ℕ) : R b = (2 : ℝ) ^ (2 ^ (b * 10) : ℕ) := by
  have hm : M b = ((2 ^ (b * 10) : ℕ) : ℝ) := by
    rw [M, ε_eq_inv_pow, inv_inv, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [R, hm, rpow_natCast]

@[simp] theorem cast_vertexLimit (b : ℕ) : (vertexLimit b : ℝ) = N b := by
  rw [vertexLimit, N, R_eq_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

@[simp] theorem cast_stepLimit (b : ℕ) : (stepLimit b : ℝ) = H₀ b := by
  rw [stepLimit, H₀, R_eq_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

variable {b : ℕ} {σ t a L : ℝ}

def σRange (b : ℕ) : Set ℝ := Icc (M b * log 2) (5 * M b * log 2)

theorem mem_σRange_iff : σ ∈ σRange b ↔ exp σ ∈ Icc (R b) (R b ^ 5) := by
  have hR : log (R b) = M b * log 2 := log_rpow zero_lt_two _
  have h5 : log (R b ^ 5) = 5 * M b * log 2 := by
    rw [log_pow, hR, mul_assoc]
    norm_num
  rw [σRange, ← h5, ← hR, mem_Icc, mem_Icc, log_le_iff_le_exp (R_pos b),
    le_log_iff_exp_le (pow_pos (R_pos b) _)]

theorem scale_lt_R (hb : 32 ≤ b) : 1024 / s b < R b := by
  rw [s, ε_eq_inv_pow, inv_pow, div_inv_eq_mul, ← pow_mul,
    show (1024 : ℝ) = 2 ^ 10 by norm_num, ← pow_add, R_eq_pow]
  exact pow_lt_pow_right₀ one_lt_two ((show 10 + b * 5 ≤ b * 10 by omega).trans_lt
    Nat.lt_two_pow_self)

theorem large_R (hb : 32 ≤ b) : 1024 < R b :=
  lt_of_le_of_lt ((le_div_iff₀ (s_pos b)).mpr
    (mul_le_of_le_one_right (by norm_num) (s_le_one b))) (scale_lt_R hb)

theorem two_div_R_lt (hb : 32 ≤ b) : 2 / R b < s b / 16 := by
  rw [div_lt_iff₀ (R_pos b)]
  linarith only [(div_lt_iff₀ (s_pos b)).mp (scale_lt_R hb)]

theorem capped_count_lt (hb : 32 ≤ b) :
    2 + R b ^ 8 + 2 * (256 * R b ^ 5 / s b + 1) < N b := by
  have hr : 7 < R b := lt_trans (by norm_num) (large_R hb)
  have hr₁ : 1 ≤ R b := le_trans (by norm_num) hr.le
  have hfan : 256 * R b ^ 5 / s b ≤ R b ^ 6 := by
    have h : 256 / s b ≤ R b :=
      (div_le_div_of_nonneg_right (by norm_num) (s_pos b).le).trans (scale_lt_R hb).le
    rw [← div_mul_eq_mul_div, pow_succ' (R b) 5]
    exact mul_le_mul_of_nonneg_right h (pow_nonneg (R_pos b).le _)
  have hlast : 7 * R b ^ 8 < N b := by
    rw [N, pow_succ' (R b) 8]
    exact mul_lt_mul_of_pos_right hr (pow_pos (R_pos b) _)
  linarith only [hfan, hlast, one_le_pow₀ hr₁ (n := 8),
    pow_le_pow_right₀ hr₁ (show 6 ≤ 8 by decide)]

def φ (t : ℝ) : ℝ := if t = 1 then π else 2 * arctan (t / (1 - t))
def lam (t : ℝ) : ℝ := (1 - t) ^ 2 + t ^ 2
def w₀ (t : ℝ) : ℝ := t * (1 - t)
def ℓ (t : ℝ) : ℝ := 2 * w₀ t / lam t
def c₀ (t : ℝ) : ℝ := (1 - 2 * t) / lam t
def tInv (a : ℝ) : ℝ := if a = π then 1 else tan (a / 2) / (1 + tan (a / 2))

@[simp] theorem φ_zero : φ 0 = 0 := by simp [φ]
@[simp] theorem φ_one : φ 1 = π := by simp [φ]

theorem φ_lt_pi (ht : t < 1) : φ t < π := by
  rw [φ, ite_eq_right ht.ne]
  linarith only [arctan_lt_pi_div_two (t / (1 - t))]

theorem strictMonoOn_φ : StrictMonoOn φ (Icc 0 1) := by
  intro t ht u hu htu
  have ht' := htu.trans_le hu.2
  rcases hu.2.eq_or_lt with rfl | hu'
  · exact (φ_lt_pi ht').trans_eq φ_one.symm
  rw [φ, ite_eq_right ht'.ne, φ, ite_eq_right hu'.ne]
  exact mul_lt_mul_of_pos_left (arctan_strictMono
    ((div_lt_div_iff₀ (sub_pos.mpr ht') (sub_pos.mpr hu')).mpr (by linarith))) zero_lt_two

theorem φ_mem_Icc (ht : t ∈ Icc 0 1) : φ t ∈ Icc 0 π := by
  simpa only [φ_zero, φ_one] using strictMonoOn_φ.monotoneOn.mapsTo_Icc ht

theorem tInv_spec (ha : a ∈ Icc 0 π) : tInv a ∈ Icc 0 1 ∧ φ (tInv a) = a := by
  rcases ha.2.eq_or_lt with rfl | h
  · simp [tInv]
  have hx := tan_nonneg_of_nonneg_of_le_pi_div_two (div_nonneg ha.1 zero_le_two) (by linarith)
  have hp : 0 < 1 + tan (a / 2) := by positivity
  have ht : tInv a < 1 := by rw [tInv, ite_eq_right h.ne, div_lt_one hp]; linarith
  refine ⟨⟨by rw [tInv, ite_eq_right h.ne]; positivity, ht.le⟩, ?_⟩
  rw [φ, ite_eq_right ht.ne, tInv, ite_eq_right h.ne, one_sub_div hp.ne', add_sub_cancel_right,
    div_div_div_cancel_right₀ hp.ne', div_one, arctan_tan (x := a / 2) (by linarith [pi_pos, ha.1])
      (by linarith), mul_div_cancel₀ _ two_ne_zero]

theorem tInv_φ (ht : t ∈ Icc 0 1) : tInv (φ t) = t := by
  obtain ⟨hm, he⟩ := tInv_spec (φ_mem_Icc ht)
  exact strictMonoOn_φ.injOn hm ht he

theorem lam_pos (t : ℝ) : 0 < lam t := by
  unfold lam
  nlinarith [sq_nonneg (1 - 2 * t)]

private theorem cos_sq_chart (ht : t ≠ 1) :
    cos (arctan (t / (1 - t))) ^ 2 = (1 - t) ^ 2 / lam t := by
  rw [cos_sq_arctan, div_pow, one_add_div (pow_ne_zero 2 (sub_ne_zero.mpr ht.symm)),
    div_div_eq_mul_div, one_mul, lam]

theorem sin_φ (t : ℝ) : sin (φ t) = ℓ t := by
  by_cases ht : t = 1
  · simp [ht, ℓ, w₀]
  rw [φ, ite_eq_right ht, sin_two_mul, ← tan_mul_cos (cos_arctan_pos _).ne', tan_arctan,
    mul_assoc, mul_assoc, ← sq, cos_sq_chart ht, ℓ, w₀]
  have := sub_ne_zero.mpr (Ne.symm ht)
  field_simp

theorem cos_φ (t : ℝ) : cos (φ t) = c₀ t := by
  by_cases ht : t = 1
  · norm_num [ht, c₀, lam]
  rw [φ, ite_eq_right ht, cos_two_mul, cos_sq_chart ht, c₀]
  have := lam_pos t
  field_simp
  unfold lam
  ring

theorem ℓ_pos (ht : t ∈ Ioo 0 1) : 0 < ℓ t :=
  div_pos (mul_pos zero_lt_two (mul_pos ht.1 (sub_pos.mpr ht.2))) (lam_pos t)

theorem ℓ_le_one (t : ℝ) : ℓ t ≤ 1 := (sin_φ t).symm.trans_le (sin_le_one _)

theorem φ_one_sub (ht : t ∈ Ioo 0 1) : φ (1 - t) = π - φ t := by
  rw [φ, ite_eq_right (show 1 - t ≠ 1 by linarith [ht.1]), sub_sub_cancel,
    ← inv_div, arctan_inv_of_pos (div_pos ht.1 (sub_pos.mpr ht.2)), φ, ite_eq_right ht.2.ne]
  ring

theorem two_mul_le_φ (ht : t ∈ Ioo 0 1) : 2 * t ≤ φ t := by
  have h := sub_pos.mpr ht.2
  have hx := div_pos ht.1 h
  rw [φ, ite_eq_right ht.2.ne]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  calc
    t = t / (1 - t) / (1 + t / (1 - t)) := by
      rw [one_add_div h.ne', sub_add_cancel, div_div_div_cancel_right₀ h.ne', div_one]
    _ ≤ sin (arctan (t / (1 - t))) := by
      rw [sin_arctan]
      exact div_le_div_of_nonneg_left hx.le (by positivity)
        (sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    _ ≤ _ := sin_le (arctan_nonneg.mpr hx.le)

def d (h t : ℝ) : ℝ := arcsin (h * ℓ t)

theorem d_bounds {h : ℝ} (hh : h ∈ Ioc 0 1) (ht : t ∈ Ioo 0 1) :
    0 < d h t ∧ d h t ≤ 2 * h := by
  have hx := mul_pos hh.1 (ℓ_pos ht)
  have hu := mul_le_of_le_one_right hh.1.le (ℓ_le_one t)
  have hd : 0 < d h t := arcsin_pos.mpr hx
  have hs := mul_le_sin hd.le (arcsin_le_pi_div_two _)
  rw [d, sin_arcsin (by linarith only [hx]) (hu.trans hh.2)] at hs
  have hπ : 1 / 2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
  refine ⟨hd, ?_⟩
  linarith only [(mul_le_mul_of_nonneg_right hπ hd.le).trans (hs.trans hu)]

theorem core_angle_bounds (hb : 32 ≤ b) (hL : R b ≤ L)
    (ht : t ∈ Icc (s b / 8) (1 - s b / 8)) :
    s b / 4 ≤ φ t ∧ s b / 4 ≤ π - φ t ∧
      0 < d L⁻¹ t ∧ d L⁻¹ t ≤ 2 / R b ∧ 2 / R b < s b / 16 := by
  have hu : t ∈ Ioo 0 1 := by constructor <;> linarith [ht.1, ht.2, s_pos b]
  have hv : 1 - t ∈ Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩
  have hl : 1 ≤ L := by linarith only [large_R hb, hL]
  obtain ⟨hd, hd'⟩ := d_bounds ⟨inv_pos.mpr (zero_lt_one.trans_le hl),
    inv_le_one_of_one_le₀ hl⟩ hu
  refine ⟨?_, ?_, hd, ?_, two_div_R_lt hb⟩
  · linarith only [ht.1, two_mul_le_φ hu]
  · rw [← φ_one_sub hu]
    linarith only [ht.2, two_mul_le_φ hv]
  · rw [← div_eq_mul_inv] at hd'
    exact hd'.trans (div_le_div_of_nonneg_left zero_le_two (R_pos b) hL)

abbrev State := ℝ × ℝ × ℝ × ℝ

def valueBox (b : ℕ) : Set State :=
  σRange b ×ˢ Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1

def valueAt (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : State) : ℝ :=
  Q p.1 p.2.1 p.2.2.1 p.2.2.2

def stepSize (σ : ℝ) : ℝ := exp (-σ)

def Aplus (σ t : ℝ) : ℝ := cos (d (stepSize σ) t) + c₀ t * stepSize σ

def tPlus (σ t : ℝ) : ℝ := tInv (φ t + d (stepSize σ) t)

def Φ (y σ t k z : ℝ) : State :=
  (σ + log (Aplus σ t), tPlus σ t, (k + stepSize σ) / Aplus σ t,
    (z + y * stepSize σ) / Aplus σ t)

def firstTravel (y σ t z : ℝ) : ℝ :=
  let r := exp σ * z
  let δ := d (stepSize σ) t
  √(((r + y) * cos δ - r) ^ 2 + ((r + y) * sin δ) ^ 2)

def travelBound (y σ t z : ℝ) : ℝ :=
  √(y ^ 2 + (ℓ t * z) ^ 2) + 2 * stepSize σ * (1 + |y|)

theorem firstTravel_le {y z : ℝ} (hh : stepSize σ ≤ 1) (hz : z ∈ Icc 0 1) :
    firstTravel y σ t z ≤ travelBound y σ t z := by
  let h := stepSize σ
  let r := exp σ * z
  let δ := d h t
  have hp : 0 < h := exp_pos _
  have ha : |h * ℓ t| ≤ h := by
    rw [abs_mul, abs_of_pos hp, ← sin_φ]
    exact mul_le_of_le_one_right hp.le (abs_sin_le_one _)
  have hs : sin δ = h * ℓ t := sin_arcsin' (abs_le.mp (ha.trans hh))
  have hr : 0 ≤ r := mul_nonneg (exp_pos _).le hz.1
  have he : r * sin δ = ℓ t * z := by
    rw [hs, show h = (exp σ)⁻¹ from exp_neg _]
    unfold r
    field_simp
  let x := r * (1 - cos δ)
  have hx : 0 ≤ x := mul_nonneg hr (sub_nonneg.mpr (cos_le_one _))
  have hx' : x ≤ h := by
    have hsq : sin δ ^ 2 ≤ h ^ 2 := by rwa [sq_le_sq, hs, abs_of_pos hp]
    have hc : 0 ≤ cos δ := cos_arcsin_nonneg _
    have hδ : 1 - cos δ ≤ h ^ 2 := by
      nlinarith only [hsq, sin_sq_add_cos_sq δ, mul_le_of_le_one_right hc (cos_le_one δ)]
    calc
      x ≤ r * h ^ 2 := mul_le_mul_of_nonneg_left hδ hr
      _ = h * z := by unfold r h stepSize; rw [exp_neg]; field_simp
      _ ≤ h := mul_le_of_le_one_right hp.le hz.2
  let v := √(y ^ 2 + (ℓ t * z) ^ 2)
  have hv : y ≤ v := le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  refine le_trans ((sqrt_le_left (add_nonneg (show 0 ≤ v from sqrt_nonneg _) hx)).mpr ?_)
    (add_le_add le_rfl (hx'.trans ?_))
  · change ((r + y) * cos δ - r) ^ 2 + ((r + y) * sin δ) ^ 2 ≤ (v + x) ^ 2
    have hv₂ : v ^ 2 = y ^ 2 + (r * sin δ) ^ 2 := by rw [he]; exact sq_sqrt (by positivity)
    have hxy := mul_le_mul_of_nonneg_right hv hx
    unfold x at *
    linear_combination (2 * r * y + y ^ 2) * sin_sq_add_cos_sq δ - hv₂ + 2 * hxy
  · change h ≤ 2 * h * (1 + |y|)
    nlinarith only [hp, mul_nonneg hp.le (abs_nonneg y)]

structure CoreValueSpec (b : ℕ) (V : ℝ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  measurable : Measurable (fun p : valueBox b => valueAt Q p.val)
  bound : ∀ ⦃σ t k z : ℝ⦄, σ ∈ σRange b → t ∈ Icc 0 1 → k ∈ Icc (-1) 1 →
    z ∈ Icc 0 1 → |Q σ t k z| ≤ 2
  mono_t : ∀ ⦃σ k z : ℝ⦄, σ ∈ σRange b → k ∈ Icc (-1) 1 → z ∈ Icc 0 1 →
    MonotoneOn (fun t => Q σ t k z) (Icc 0 1)
  k_secant : ∀ ⦃σ t k₁ k₂ z : ℝ⦄, σ ∈ σRange b → t ∈ Icc 0 1 →
    k₁ ∈ Icc (-1) 1 → k₂ ∈ Icc (-1) 1 → z ∈ Icc 0 1 → k₁ ≤ k₂ →
    Q σ t k₂ z - Q σ t k₁ z ∈ Icc 0 (k₂ - k₁)
  z_lipschitz : ∀ ⦃σ t k z₁ z₂ : ℝ⦄, σ ∈ σRange b → t ∈ Icc 0 1 → k ∈ Icc (-1) 1 →
    z₁ ∈ Icc 0 1 → z₂ ∈ Icc 0 1 → |Q σ t k z₂ - Q σ t k z₁| ≤ V * |z₂ - z₁|
  reverse : ∀ ⦃σ t k z : ℝ⦄, σ ∈ σRange b → t ∈ Icc 0 1 → k ∈ Icc (-1) 1 →
    z ∈ Icc 0 1 → Q σ t k z = k + Q σ t (-k) (1 - z)
  endpoints : ∀ ⦃σ t k z : ℝ⦄, σ ∈ σRange b → t ∈ Icc 0 1 → k ∈ Icc (-1) 1 →
    z ∈ Icc 0 1 → |Q σ t k z| ≤ V * z ∧ |Q σ t k z - k| ≤ V * (1 - z)
  one_triangle : ∀ ⦃σ t k z y : ℝ⦄, σ ∈ Icc (M b - 1) (2 * M b + 1) →
    t ∈ Icc (s b / 4) (1 - s b / 4) → k ∈ Icc (-1) 1 → z ∈ Icc 0 1 →
    |y| ≤ (2 : ℝ) ^ (20 * T b) → |exp σ * k + 1| ≤ exp σ * Aplus σ t →
    exp σ * z + y ∈ Ioo 0 (exp σ * Aplus σ t) →
    (stepSize σ)⁻¹ * (Aplus σ t * valueAt Q (Φ y σ t k z) - Q σ t k z) ≤
      V * travelBound y σ t z + 4 * exp σ / H₀ b

end DelaunayDirect.WeakPrice.UnitPolygon
