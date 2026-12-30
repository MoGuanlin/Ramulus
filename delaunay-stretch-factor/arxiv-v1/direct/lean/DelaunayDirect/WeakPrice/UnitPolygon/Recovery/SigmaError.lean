module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.IntegratedBound
public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.CenterEndpoints
public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.TestDerivatives
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Function MeasureTheory

variable {b : ℕ} {p : Center} {V y : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}

theorem contDiff_drift (y : ℝ) : ContDiff ℝ 1 (drift y) := by
  unfold drift c₀ w₀ lam
  fun_prop (disch := intro x; exact (lam_pos _).ne')

theorem fderiv_sigma_eq_deriv {a : State → ℝ} (ha : Differentiable ℝ a) (x : State) :
    fderiv ℝ a x (1, 0, 0, 0) = deriv (fun σ => a (σ, x.2)) x.1 :=
  ((ha x).hasFDerivAt.comp_hasDerivAt_of_eq x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)) rfl).deriv.symm

theorem coordDiv_eq_sum_fderiv {F : State → State} (hF : Differentiable ℝ F) (x : State) :
    coordDiv F x =
      fderiv ℝ (fun u => (F u).1) x (1, 0, 0, 0) +
      fderiv ℝ (fun u => (F u).2.1) x (0, 1, 0, 0) +
      fderiv ℝ (fun u => (F u).2.2.1) x (0, 0, 1, 0) +
      fderiv ℝ (fun u => (F u).2.2.2) x (0, 0, 0, 1) := by
  obtain ⟨σ, t, k, z⟩ := x
  have ht := (hasDerivAt_const t σ).prodMk
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (k, z)))
  have hk := (hasDerivAt_const k σ).prodMk ((hasDerivAt_const k t).prodMk
    ((hasDerivAt_id' k).prodMk (hasDerivAt_const k z)))
  have hz := (hasDerivAt_const z σ).prodMk ((hasDerivAt_const z t).prodMk
    ((hasDerivAt_const z k).prodMk (hasDerivAt_id' z)))
  unfold coordDiv
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (fderiv_sigma_eq_deriv hF.fst _).symm ?_) ?_) ?_
  · exact ((hF.snd.fst _).hasFDerivAt.comp_hasDerivAt t ht).deriv
  · exact ((hF.snd.snd.fst _).hasFDerivAt.comp_hasDerivAt k hk).deriv
  · exact ((hF.snd.snd.snd _).hasFDerivAt.comp_hasDerivAt z hz).deriv

private theorem apply_state (L : State →L[ℝ] ℝ) (v : State) :
    L v = v.1 * L (1, 0, 0, 0) + v.2.1 * L (0, 1, 0, 0) +
      v.2.2.1 * L (0, 0, 1, 0) + v.2.2.2 * L (0, 0, 0, 1) := by
  have hv : v = v.1 • ((1, 0, 0, 0) : State) + v.2.1 • ((0, 1, 0, 0) : State) +
      v.2.2.1 • ((0, 0, 1, 0) : State) + v.2.2.2 • ((0, 0, 0, 1) : State) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

theorem firstVariation_eq_sub_fderiv (b : ℕ) (p : Center) (y : ℝ) (x : State) :
    firstVariation b p y x = c₀ x.2.1 * Ψ b p x -
      fderiv ℝ (fun u => (drift y u).1 * Ψ b p u) x (1, 0, 0, 0) -
      fderiv ℝ (fun u => (drift y u).2.1 * Ψ b p u) x (0, 1, 0, 0) -
      fderiv ℝ (fun u => (drift y u).2.2.1 * Ψ b p u) x (0, 0, 1, 0) -
      fderiv ℝ (fun u => (drift y u).2.2.2 * Ψ b p u) x (0, 0, 0, 1) := by
  have hd := (contDiff_drift y).differentiable one_ne_zero
  have prod {a : State → ℝ} (ha : Differentiable ℝ a) (v : State) :
      fderiv ℝ (fun u => a u * Ψ b p u) x v =
        a x * fderiv ℝ (Ψ b p) x v + Ψ b p x * fderiv ℝ a x v := by
    rw [fderiv_fun_mul (ha x) ((Ψ_contDiff b p).differentiable (by norm_num) x)]
    rfl
  rw [firstVariation, coordDiv_eq_sum_fderiv hd, apply_state _ (drift y x),
    prod hd.fst, prod hd.snd.fst, prod hd.snd.snd.fst, prod hd.snd.snd.snd]
  ring

theorem integrable_valueAt_mul_fderiv_mul_Ψ (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) {a : State → ℝ} (ha : ContDiff ℝ 1 a) (v : State) :
    Integrable (fun x => valueAt Q x * fderiv ℝ (fun u => a u * Ψ b p u) x v) :=
  integrable_valueAt_mul_fderiv_of_tsupport hq (ha.mul ((Ψ_contDiff b p).of_le (by norm_num)))
    (tsupport_mul_subset_right.trans ((tsupport_Ψ_subset_interior_valueBox hb hp).trans
      interior_subset)) v

theorem integrable_c₀_mul_valueAt_mul_Ψ (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) :
    Integrable (fun x : State => c₀ x.2.1 * valueAt Q x * Ψ b p x) := by
  have hc : Continuous (fun x : State => c₀ x.2.1) := (continuous_drift 0).fst
  have hi := integrable_valueAt_mul_of_support hq (hc.mul (Ψ_contDiff b p).continuous)
    ((support_mul_subset_right _ _).trans (Ψ_support_subset_valueBox hb hp))
  simpa only [Pi.mul_apply, mul_assoc, mul_left_comm] using hi

theorem integral_firstVariation_eq (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (y : ℝ) :
    (∫ x, valueAt Q x * firstVariation b p y x) =
      (∫ x : State, c₀ x.2.1 * valueAt Q x * Ψ b p x) +
      testDerivative Q (1, 0, 0, 0) (fun x => (drift y x).1 * Ψ b p x) +
      testDerivative Q (0, 1, 0, 0) (fun x => (drift y x).2.1 * Ψ b p x) +
      testDerivative Q (0, 0, 1, 0) (fun x => (drift y x).2.2.1 * Ψ b p x) +
      testDerivative Q (0, 0, 0, 1) (fun x => (drift y x).2.2.2 * Ψ b p x) := by
  have hd := contDiff_drift y
  have hc := integrable_c₀_mul_valueAt_mul_Ψ hq hb hp
  have hσ := integrable_valueAt_mul_fderiv_mul_Ψ hq hb hp hd.fst (1, 0, 0, 0)
  have ht := integrable_valueAt_mul_fderiv_mul_Ψ hq hb hp hd.snd.fst (0, 1, 0, 0)
  have hk := integrable_valueAt_mul_fderiv_mul_Ψ hq hb hp hd.snd.snd.fst (0, 0, 1, 0)
  have hz := integrable_valueAt_mul_fderiv_mul_Ψ hq hb hp hd.snd.snd.snd (0, 0, 0, 1)
  simp only [testDerivative, ← sub_eq_add_neg]
  rw [← integral_sub hc hσ, ← integral_sub (hc.sub' hσ) ht,
    ← integral_sub ((hc.sub' hσ).sub' ht) hk, ← integral_sub (((hc.sub' hσ).sub' ht).sub' hk) hz]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [firstVariation_eq_sub_fderiv]
  ring

theorem spatialKernel_nonneg (b : ℕ) (p q : Center) : 0 ≤ spatialKernel b p q := by
  have h := η_pos b
  unfold spatialKernel β_η scaledβ β
  positivity

theorem fderiv_Ψ_sigma (b : ℕ) (p : Center) (x : State) :
    fderiv ℝ (Ψ b p) x (1, 0, 0, 0) = deriv (χ_M b) x.1 * spatialKernel b p x.2 := by
  rw [fderiv_sigma_eq_deriv ((Ψ_contDiff b p).differentiable (by norm_num))]
  exact deriv_mul_const_field (u := χ_M b) (spatialKernel b p x.2)

theorem fderiv_c₀_mul_Ψ_sigma (b : ℕ) (p : Center) (x : State) :
    fderiv ℝ (fun u : State => c₀ u.2.1 * Ψ b p u) x (1, 0, 0, 0) =
      c₀ x.2.1 * fderiv ℝ (Ψ b p) x (1, 0, 0, 0) := by
  have hc : ContDiff ℝ 1 (fun u : State => c₀ u.2.1) := (contDiff_drift 0).fst
  have hd : ContDiff ℝ 1 (Ψ b p) := (Ψ_contDiff b p).of_le (by norm_num)
  rw [fderiv_sigma_eq_deriv ((hc.mul hd).differentiable one_ne_zero),
    fderiv_sigma_eq_deriv (hd.differentiable one_ne_zero)]
  exact deriv_const_mul_field (v := fun σ => Ψ b p (σ, x.2)) (c₀ x.2.1)

theorem integrable_z_mul_abs_fderiv_Ψ (b : ℕ) (p : Center) (v : State) :
    Integrable (fun x : State => x.2.2.2 * |fderiv ℝ (Ψ b p) x v|) := by
  have hz : Continuous (fun x : State => x.2.2.2) := continuous_snd.snd.snd
  have hd : Continuous (fun x => fderiv ℝ (Ψ b p) x v) :=
    ((Ψ_contDiff b p).continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact (hz.mul hd.abs).integrable_of_hasCompactSupport
    (((Ψ_compact b p).fderiv_apply ℝ v).abs.mul_left (f := fun x : State => x.2.2.2))

theorem integral_z_mul_abs_fderiv_Ψ_sigma (b : ℕ) (p : Center) :
    (∫ x : State, x.2.2.2 * |fderiv ℝ (Ψ b p) x (1, 0, 0, 0)|) =
      (∫ σ, |deriv (χ_M b) σ|) * p.2.2 := by
  simp_rw [fderiv_Ψ_sigma, abs_mul, fun q => abs_of_nonneg (spatialKernel_nonneg b p q)]
  exact integral_z_mul_weighted_spatialKernel b p (fun σ => |deriv (χ_M b) σ|)

theorem abs_testDerivative_sigma_le_integral (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) :
    |testDerivative Q (1, 0, 0, 0) (fun x => c₀ x.2.1 * Ψ b p x)| ≤
      V * p.2.2 * (∫ σ, |deriv (χ_M b) σ|) := by
  rw [testDerivative, abs_neg, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x : State, V * (x.2.2.2 * |fderiv ℝ (Ψ b p) x (1, 0, 0, 0)|) := by
      refine norm_integral_le_of_norm_le
        ((integrable_z_mul_abs_fderiv_Ψ b p (1, 0, 0, 0)).const_mul V)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, fderiv_c₀_mul_Ψ_sigma, abs_mul, abs_mul, ← mul_assoc, ← mul_assoc]
      by_cases hx : fderiv ℝ (Ψ b p) x (1, 0, 0, 0) = 0
      · simp only [hx, abs_zero, mul_zero, le_refl]
      have hm := Ψ_support_subset_valueBox hb hp (fderiv_Ψ_support (1, 0, 0, 0) hx)
      have hc : |c₀ x.2.1| ≤ 1 := by rw [← cos_φ]; exact abs_cos_le_one _
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) hc).trans
        (hq.endpoints hm.1 hm.2.1 hm.2.2.1 hm.2.2.2).1) (abs_nonneg _)
    _ = _ := by rw [integral_const_mul, integral_z_mul_abs_fderiv_Ψ_sigma]; ring

theorem mul_integral_abs_deriv_χ_M_le (b : ℕ) (hV : V ≤ 2) {z : ℝ} (hz : 0 ≤ z) :
    V * z * (∫ σ, |deriv (χ_M b) σ|) ≤ 10 * z / M b := by
  calc
    _ ≤ 2 * z * (5 / M b) := mul_le_mul (mul_le_mul_of_nonneg_right hV hz)
      (integral_abs_deriv_χ_M_le b) (integral_nonneg fun _ => abs_nonneg _)
      (mul_nonneg zero_le_two hz)
    _ = _ := by ring

theorem abs_testDerivative_sigma_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : V ≤ 2) (hp : p ∈ centerBox b) :
    |testDerivative Q (1, 0, 0, 0) (fun x => c₀ x.2.1 * Ψ b p x)| ≤
      10 * p.2.2 / M b := by
  have hz : 0 ≤ p.2.2 := (show 0 ≤ z₀ b by unfold z₀; positivity).trans hp.2.2.1
  exact (abs_testDerivative_sigma_le_integral hq hb hp).trans (mul_integral_abs_deriv_χ_M_le b hV hz)

theorem integral_add_testDerivatives_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : V ≤ 2) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) :
    (∫ x : State, c₀ x.2.1 * valueAt Q x * Ψ b p x) +
      testDerivative Q (0, 1, 0, 0) (fun x => w₀ x.2.1 * Ψ b p x) +
      testDerivative Q (0, 0, 1, 0) (fun x => (1 - c₀ x.2.1 * x.2.2.1) * Ψ b p x) +
      testDerivative Q (0, 0, 0, 1) (fun x => (y - c₀ x.2.1 * x.2.2.2) * Ψ b p x) ≤
      V * (∫ x : State, √(y ^ 2 + (ℓ x.2.1 * x.2.2.2) ^ 2) * Ψ b p x) +
        η b ^ 2 + 10 * p.2.2 / M b := by
  have h := integral_firstVariation_le hq hb hV hp hy
  rw [integral_firstVariation_eq hq hb hp y] at h
  simp only [drift] at h
  linarith only [h, (abs_le.mp (abs_testDerivative_sigma_le hq hb hV hp)).1]

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
