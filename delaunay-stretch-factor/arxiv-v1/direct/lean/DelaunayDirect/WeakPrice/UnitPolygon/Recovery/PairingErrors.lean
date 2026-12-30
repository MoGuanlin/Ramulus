module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.CoefficientBounds
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Function MeasureTheory

variable {b : ℕ} {p : Center} {V : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {a d : State → ℝ}

theorem testDerivative_sub_mul_Ψ (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (ha : ContDiff ℝ 1 a) (hd : ContDiff ℝ 1 d) (v : State) :
    testDerivative Q v (fun x => (a x - d x) * Ψ b p x) =
      testDerivative Q v (fun x => a x * Ψ b p x) -
      testDerivative Q v (fun x => d x * Ψ b p x) := by
  have hΨ : ContDiff ℝ 1 (Ψ b p) := (Ψ_contDiff b p).of_le (by norm_num)
  have hi := integrable_valueAt_mul_fderiv_mul_Ψ hq hb hp ha v
  have hj := integrable_valueAt_mul_fderiv_mul_Ψ hq hb hp hd v
  simp only [testDerivative, sub_mul, neg_sub_neg]
  rw [← neg_sub, ← integral_sub hi hj]
  refine congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  dsimp only
  rw [fderiv_fun_sub ((ha.mul hΨ).differentiable one_ne_zero x)
    ((hd.mul hΨ).differentiable one_ne_zero x), ← mul_sub]
  rfl

theorem testDerivative_const_mul_Ψ (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (v : Center) (c : ℝ) :
    testDerivative Q (0, v) (fun x => c * Ψ b p x) =
      c * fderiv ℝ (smoothedValue b Q) p v := by
  rw [← testDerivative_Ψ hq hb hp, testDerivative, testDerivative, mul_neg, ← integral_const_mul]
  refine congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  dsimp only
  rw [fderiv_const_mul ((Ψ_contDiff b p).differentiable (by norm_num) x), mul_left_comm c]
  rfl

theorem testDerivative_sub_const_mul_Ψ (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (ha : ContDiff ℝ 1 a) (v : Center) (c : ℝ) :
    testDerivative Q (0, v) (fun x => (a x - c) * Ψ b p x) =
      testDerivative Q (0, v) (fun x => a x * Ψ b p x) -
      c * fderiv ℝ (smoothedValue b Q) p v := by
  rw [testDerivative_sub_mul_Ψ hq hb hp ha contDiff_const, testDerivative_const_mul_Ψ hq hb hp]

theorem testDerivative_t_mul_Ψ_mono (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (ha : ContDiff ℝ 1 a) (hd : ContDiff ℝ 1 d)
    (h : ∀ x ∈ support (Ψ b p), a x ≤ d x) :
    testDerivative Q (0, 1, 0, 0) (fun x => a x * Ψ b p x) ≤
      testDerivative Q (0, 1, 0, 0) (fun x => d x * Ψ b p x) := by
  rw [← sub_nonneg, ← testDerivative_sub_mul_Ψ hq hb hp hd ha]
  refine testDerivative_t_nonneg hq ((hd.sub ha).mul ((Ψ_contDiff b p).of_le (by norm_num)))
    (tsupport_mul_subset_right.trans (tsupport_Ψ_subset_interior_valueBox hb hp)) ?_
  intro x
  by_cases hx : Ψ b p x = 0
  · simp only [hx, mul_zero, le_refl]
  exact mul_nonneg (sub_nonneg.mpr (h x hx)) (Ψ_nonneg b p x)

theorem abs_testDerivative_t_sub_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) :
    |testDerivative Q (0, 1, 0, 0) (fun x => w₀ x.2.1 * Ψ b p x) -
      w₀ p.1 * fderiv ℝ (smoothedValue b Q) p (1, 0, 0)| ≤
      η b * fderiv ℝ (smoothedValue b Q) p (1, 0, 0) := by
  have hw : ContDiff ℝ 1 (fun x : State => w₀ x.2.1) := (contDiff_drift 0).snd.fst
  have hlo := testDerivative_t_mul_Ψ_mono hq hb hp (a := fun _ => w₀ p.1 - η b)
    contDiff_const hw (fun _ hx => sub_le_comm.mpr
      (abs_sub_le_iff.mp (abs_w₀_sub_le_on_support hb hp hx)).2)
  have hhi := testDerivative_t_mul_Ψ_mono hq hb hp (d := fun _ => w₀ p.1 + η b)
    hw contDiff_const (fun _ hx => sub_le_iff_le_add'.mp
      (abs_sub_le_iff.mp (abs_w₀_sub_le_on_support hb hp hx)).1)
  rw [testDerivative_const_mul_Ψ hq hb hp] at hlo hhi
  rw [abs_le]
  constructor <;> linarith only [hlo, hhi]

theorem integral_abs_mul_Ψ_le_of_support (ha : Continuous a) {C : ℝ}
    (h : ∀ x ∈ support (Ψ b p), |a x| ≤ C) :
    (∫ x, |a x * Ψ b p x|) ≤ C := by
  have hi : Integrable (fun x => a x * Ψ b p x) :=
    (ha.mul (Ψ_contDiff b p).continuous).integrable_of_hasCompactSupport
      ((Ψ_compact b p).mul_left (f := a))
  calc
    _ ≤ ∫ x, C * Ψ b p x := by
      apply integral_mono hi.abs ((integrable_of_integral_eq_one (integral_Ψ b p)).const_mul C)
      intro x
      dsimp only
      rw [abs_mul, abs_of_nonneg (Ψ_nonneg b p x)]
      by_cases hx : Ψ b p x = 0
      · simp only [hx, mul_zero, le_refl]
      exact mul_le_mul_of_nonneg_right (h x hx) (Ψ_nonneg b p x)
    _ = C := by rw [integral_const_mul, integral_Ψ, mul_one]

theorem abs_testDerivative_k_sub_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) :
    |testDerivative Q (0, 0, 1, 0) (fun x => (1 - c₀ x.2.1 * x.2.2.1) * Ψ b p x) -
      (1 - c₀ p.1 * p.2.1) * fderiv ℝ (smoothedValue b Q) p (0, 1, 0)| ≤ 5 * η b := by
  have ha : ContDiff ℝ 1 (fun x : State => 1 - c₀ x.2.1 * x.2.2.1) :=
    (contDiff_drift 0).snd.snd.fst
  have hd := ha.sub (contDiff_const (c := 1 - c₀ p.1 * p.2.1))
  rw [← testDerivative_sub_const_mul_Ψ hq hb hp ha]
  exact (abs_testDerivative_k_le hq (hd.mul ((Ψ_contDiff b p).of_le (by norm_num)))
    (tsupport_mul_subset_right.trans (tsupport_Ψ_subset_interior_valueBox hb hp))).trans
      (integral_abs_mul_Ψ_le_of_support hd.continuous
        fun _ hx => abs_k_coeff_sub_le_on_support hb hp hx)

theorem abs_testDerivative_z_sub_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : V ≤ 2) (hp : p ∈ centerBox b) (y : ℝ) :
    |testDerivative Q (0, 0, 0, 1) (fun x => (y - c₀ x.2.1 * x.2.2.2) * Ψ b p x) -
      (y - c₀ p.1 * p.2.2) * fderiv ℝ (smoothedValue b Q) p (0, 0, 1)| ≤ 10 * η b := by
  have ha : ContDiff ℝ 1 (fun x : State => y - c₀ x.2.1 * x.2.2.2) :=
    (contDiff_drift y).snd.snd.snd
  have hd := ha.sub (contDiff_const (c := y - c₀ p.1 * p.2.2))
  rw [← testDerivative_sub_const_mul_Ψ hq hb hp ha]
  refine (abs_testDerivative_z_le hq (hd.mul ((Ψ_contDiff b p).of_le (by norm_num)))
    (tsupport_mul_subset_right.trans (tsupport_Ψ_subset_interior_valueBox hb hp))).trans ?_
  calc
    _ ≤ 2 * (5 * η b) := mul_le_mul hV (integral_abs_mul_Ψ_le_of_support hd.continuous
      (fun _ hx => abs_z_coeff_sub_le_on_support hb hp hx y))
      (integral_nonneg fun _ => abs_nonneg _) zero_le_two
    _ = _ := by ring

def B_f (f : Center → ℝ) (p : Center) : ℝ :=
  w₀ p.1 * fderiv ℝ f p (1, 0, 0) +
    c₀ p.1 * (f p - p.2.1 * fderiv ℝ f p (0, 1, 0) - p.2.2 * fderiv ℝ f p (0, 0, 1)) +
    fderiv ℝ f p (0, 1, 0)

theorem B_f_add_mul_fderiv_z (f : Center → ℝ) (p : Center) (y : ℝ) :
    B_f f p + y * fderiv ℝ f p (0, 0, 1) =
      c₀ p.1 * f p + w₀ p.1 * fderiv ℝ f p (1, 0, 0) +
      (1 - c₀ p.1 * p.2.1) * fderiv ℝ f p (0, 1, 0) +
      (y - c₀ p.1 * p.2.2) * fderiv ℝ f p (0, 0, 1) := by
  unfold B_f
  ring

theorem B_f_smoothedValue_le_with_t_error (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : V ≤ 2) (hp : p ∈ centerBox b) {y : ℝ} (hy : |y| ≤ Y b) :
    B_f (smoothedValue b Q) p + y * fderiv ℝ (smoothedValue b Q) p (0, 0, 1) ≤
      V * √(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2) + 10 * p.2.2 / M b + 34 * η b +
      η b * fderiv ℝ (smoothedValue b Q) p (1, 0, 0) := by
  have hη : η b ^ 2 ≤ η b := by
    rw [sq]
    exact mul_le_of_le_one_right (η_pos b).le (by linarith only [η_lt_s hb, s_le_one b])
  rw [B_f_add_mul_fderiv_z]
  linarith only [smoothedValue_add_testDerivatives_le hq hb hV hp hy, hη,
    (abs_le.mp (abs_testDerivative_t_sub_le hq hb hp)).1,
    (abs_le.mp (abs_testDerivative_k_sub_le hq hb hp)).1,
    (abs_le.mp (abs_testDerivative_z_sub_le hq hb hV hp y)).1]

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
