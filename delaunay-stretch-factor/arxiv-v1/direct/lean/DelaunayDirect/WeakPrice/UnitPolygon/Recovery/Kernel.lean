module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.Scales
public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.Beta
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set Function MeasureTheory

def scaledβ (a d x : ℝ) : ℝ := a * β (a * x - d)
def β_η (b : ℕ) := scaledβ (η b)⁻¹ 0
def χ_M (b : ℕ) := scaledβ (2 / M b) 3

def Ψ (b : ℕ) (p : Center) (x : State) : ℝ :=
  χ_M b x.1 * (β_η b (x.2.1 - p.1) * (β_η b (x.2.2.1 - p.2.1) * β_η b (x.2.2.2 - p.2.2)))

theorem β_η_eq (b : ℕ) (v : ℝ) : β_η b v = β (v / η b) / η b := by
  simp only [β_η, scaledβ, sub_zero, div_eq_inv_mul]

theorem β_η_even (b : ℕ) : Function.Even (β_η b) := by
  intro v
  rw [β_η_eq, β_η_eq, neg_div, β_even]

@[fun_prop] theorem scaledβ_contDiff (a d : ℝ) : ContDiff ℝ 2 (scaledβ a d) := by
  unfold scaledβ
  fun_prop

@[fun_prop] theorem β_η_contDiff (b : ℕ) : ContDiff ℝ 2 (β_η b) := scaledβ_contDiff ..
@[fun_prop] theorem χ_M_contDiff (b : ℕ) : ContDiff ℝ 2 (χ_M b) := scaledβ_contDiff ..

@[fun_prop] theorem Ψ_contDiff (b : ℕ) (p : Center) : ContDiff ℝ 2 (Ψ b p) := by
  unfold Ψ
  fun_prop

theorem Ψ_nonneg (b : ℕ) (p : Center) (x : State) : 0 ≤ Ψ b p x := by
  have h := η_pos b
  have hm := M_pos b
  unfold Ψ χ_M β_η scaledβ β
  positivity

variable {b : ℕ} {p : Center} {v σ : ℝ}

theorem β_η_support (hv : β_η b v ≠ 0) : v ∈ Ioo (-η b) (η b) := by
  rw [β_η_eq, div_ne_zero_iff] at hv
  rw [mem_Ioo, ← abs_lt]
  have h := abs_lt.mpr (β_support hv.1)
  rwa [abs_div, abs_of_pos (η_pos b), div_lt_one (η_pos b)] at h

theorem χ_M_support (hσ : χ_M b σ ≠ 0) : σ ∈ Ioo (M b) (2 * M b) := by
  obtain ⟨hl, hr⟩ := β_support (mul_ne_zero_iff.mp hσ).2
  rw [div_mul_eq_mul_div] at hl hr
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (M_pos b)] at hl
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (M_pos b)] at hr
  constructor <;> linarith

def testBox (b : ℕ) (p : Center) : Set State :=
  Icc (M b) (2 * M b) ×ˢ Icc (p.1 - η b) (p.1 + η b) ×ˢ
    Icc (p.2.1 - η b) (p.2.1 + η b) ×ˢ Icc (p.2.2 - η b) (p.2.2 + η b)

theorem Ψ_support : support (Ψ b p) ⊆ testBox b p := by
  intro x hx
  simp only [mem_support, Ψ, mul_ne_zero_iff] at hx
  have shift {u c : ℝ} (h : β_η b (u - c) ≠ 0) : u ∈ Icc (c - η b) (c + η b) := by
    obtain ⟨hl, hr⟩ := β_η_support h
    constructor <;> linarith
  exact ⟨Ioo_subset_Icc_self (χ_M_support hx.1), shift hx.2.1, shift hx.2.2.1, shift hx.2.2.2⟩

theorem testBox_subset_enlargedBox : testBox b p ⊆ enlargedBox b p := by
  intro x hx
  rcases hx with ⟨⟨h, h'⟩, ⟨i, i'⟩, ⟨j, j'⟩, k, k'⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [η_pos b]

theorem Ψ_compact (b : ℕ) (p : Center) : HasCompactSupport (Ψ b p) :=
  .of_support_subset_isCompact (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc))) Ψ_support

theorem integral_scaledβ {a : ℝ} (ha : 0 < a) (d : ℝ) : ∫ x, scaledβ a d x = 1 := by
  unfold scaledβ
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y => β (y - d)),
    integral_sub_right_eq_self β, integral_β, abs_of_pos (inv_pos.mpr ha), smul_eq_mul,
    mul_one, mul_inv_cancel₀ ha.ne']

theorem integral_β_η (b : ℕ) : ∫ v, β_η b v = 1 := integral_scaledβ (inv_pos.mpr (η_pos b)) _
theorem integral_χ_M (b : ℕ) : ∫ σ, χ_M b σ = 1 := integral_scaledβ (div_pos zero_lt_two (M_pos b)) _

theorem integral_Ψ (b : ℕ) (p : Center) : ∫ x, Ψ b p x = 1 := by
  let K (c x : ℝ) := β_η b (x - c)
  let kz (x : ℝ × ℝ) := K p.2.1 x.1 * K p.2.2 x.2
  let tkz (x : Center) := K p.1 x.1 * kz x.2
  have h (c) : ∫ x, K c x = 1 := (integral_sub_right_eq_self (β_η b) c).trans (integral_β_η b)
  simp only [Measure.volume_eq_prod]
  erw [integral_prod_mul (χ_M b) tkz, integral_prod_mul (K p.1) kz,
    integral_prod_mul (K p.2.1) (K p.2.2), integral_χ_M, h, h, h, one_mul, one_mul, one_mul]

theorem integral_abs_deriv_χ_M (b : ℕ) : (∫ σ, |deriv (χ_M b) σ|) = 4 * β 0 / M b := by
  have ha := div_pos zero_lt_two (M_pos b)
  have hd (x : ℝ) : deriv (χ_M b) x =
      2 / M b * (deriv β (2 / M b * x - 3) * (2 / M b)) :=
    ((((hasDerivAt_β _).differentiableAt.hasDerivAt).comp x
      ((hasDerivAt_const_mul (2 / M b)).sub_const 3)).const_mul (2 / M b)).deriv
  simp_rw [hd, abs_mul, abs_of_pos ha, integral_const_mul, integral_mul_const]
  rw [Measure.integral_comp_mul_left (fun x => |deriv β (x - 3)|),
    integral_sub_right_eq_self (fun x => |deriv β x|), integral_abs_deriv_β,
    abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  field_simp [M_pos b]; ring

theorem integral_abs_deriv_χ_M_le (b : ℕ) : (∫ σ, |deriv (χ_M b) σ|) ≤ 5 / M b := by
  rw [integral_abs_deriv_χ_M]
  exact div_le_div_of_nonneg_right (by norm_num [β]) (M_pos b).le

theorem scaledβ_bound {a : ℝ} (ha : 0 < a) (hu : a ≤ (η b)⁻¹)
    {n : ℕ} (hn : n ≤ 2) (d x : ℝ) :
    |iteratedDeriv n (scaledβ a d) x| ≤ 2 * a * (5 * (η b)⁻¹) ^ n := by
  have := η_pos b
  have hc : ContDiff ℝ 2 (fun y => β (y - d)) := by fun_prop
  have h (v : ℝ) : |iteratedDeriv n β v| ≤ 2 * 5 ^ n := by
    obtain ⟨h₀, h₁, h₂⟩ := β_bounds v
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    all_goals norm_num [iteratedDeriv_succ, iteratedDeriv_zero]; linarith
  unfold scaledβ
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (n := n) (hc.of_le (by exact_mod_cast hn)),
    iteratedDeriv_comp_sub_const, abs_mul, abs_mul, abs_pow, abs_of_pos ha]
  calc
    _ ≤ a * ((η b)⁻¹ ^ n * (2 * 5 ^ n)) := by gcongr; apply h
    _ = _ := by rw [mul_pow]; ring

theorem one_le_inv_η (b : ℕ) : 1 ≤ (η b)⁻¹ := by
  rw [η, Real.rpow_neg zero_le_two, inv_inv]
  exact Real.one_le_rpow one_le_two (mul_nonneg (by norm_num) (T_pos b).le)

theorem two_div_M_le_inv_η (hb : 32 ≤ b) : 2 / M b ≤ (η b)⁻¹ :=
  ((div_le_one (M_pos b)).mpr (by linarith only [M_gt hb, T_large hb])).trans (one_le_inv_η b)

theorem Ψ_scale_bound (b : ℕ) {n : ℕ} (hn : n ≤ 2) :
    32 * (η b)⁻¹ ^ 3 / M b * (5 * (η b)⁻¹) ^ n ≤ 10 ^ 6 * (η b)⁻¹ ^ 5 / M b := by
  have he := η_pos b
  have hm := M_pos b
  calc
    _ ≤ 32 * (η b)⁻¹ ^ 3 / M b * (5 * (η b)⁻¹) ^ 2 := by
      gcongr
      linarith only [one_le_inv_η b]
    _ = 800 * (η b)⁻¹ ^ 5 / M b := by ring
    _ ≤ _ := by gcongr; norm_num

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
