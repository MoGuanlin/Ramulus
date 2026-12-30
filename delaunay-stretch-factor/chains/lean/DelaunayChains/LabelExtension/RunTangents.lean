module

public import DelaunayChains.LabelExtension.RunFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

theorem hasDerivAt_normal (s : ℝ) : HasDerivAt normal (tangent s) s := by
  have he : normal = fun t => cos t • (!₂[1, 0] : Pt) + sin t • (!₂[0, 1] : Pt) := by
    ext t i
    fin_cases i <;> simp [normal]
  rw [he]
  refine (((hasDerivAt_cos s).smul_const _).fun_add
    ((hasDerivAt_sin s).smul_const _)).congr_deriv ?_
  ext i
  fin_cases i <;> simp [tangent]

namespace PositiveRun

variable (R : PositiveRun) {x d : ℝ}

def angle (i : RunSite) (x : ℝ) : ℝ := i.angle x (arcsin (R.t x))

def forward : RunSite → ℝ → Pt
  | .short => fun x => -tangent (R.angle .short x)
  | .long => tangent ∘ R.angle .long

theorem norm_forward (i : RunSite) (x : ℝ) : ‖R.forward i x‖ = 1 := by
  cases i <;> simp [forward, norm_tangent]

theorem forward_short (hx : x ∈ Icc R.a R.g) :
    R.forward .short x = R.t x • normal x - √(1 - R.t x ^ 2) • tangent x := by
  ext k
  fin_cases k <;> simp [forward, angle, RunSite.angle, tangent, normal, sin_add, cos_add,
    R.sin_angle hx, cos_arcsin] <;> ring

theorem forward_long (hx : x ∈ Icc R.a R.g) :
    R.forward .long x = R.t x • normal x + √(1 - R.t x ^ 2) • tangent x := by
  ext k
  fin_cases k <;> simp [forward, angle, RunSite.angle, tangent, normal, sin_sub, cos_sub,
    R.sin_angle hx, cos_arcsin] <;> ring

private theorem turn_bound :
    456 / 1000 * (1 + (78 / 100) / √(1 - (88 / 100 : ℝ) ^ 2)) < 2 := by
  have hc : 4 / 10 < √(1 - (88 / 100 : ℝ) ^ 2) := lt_sqrt_of_sq_lt (by norm_num)
  have hu : (78 / 100) / √(1 - (88 / 100 : ℝ) ^ 2) < 2 :=
    (div_lt_iff₀ (lt_trans (by norm_num) hc)).mpr (by linarith only [hc])
  linarith only [hu]

theorem angle_deriv (i : RunSite) (hx : x ∈ Icc R.a R.g)
    (ht : HasDerivWithinAt R.t d (Icc R.a R.g) x) (hd : |d| ≤ 78 / 100) :
    ∃ w, HasDerivWithinAt (R.angle i) w (Icc R.a R.g) x ∧ (R.g - R.a) * |w| < 2 := by
  obtain ⟨hl, hu⟩ := R.strip x hx
  have hp := (hasDerivAt_arcsin (x := R.t x) (by linarith) (by linarith)).comp_hasDerivWithinAt x ht
  rw [one_div_mul_eq_div] at hp
  have hc : √(1 - (88 / 100 : ℝ) ^ 2) ≤ √(1 - R.t x ^ 2) :=
    sqrt_le_sqrt (sub_le_sub_left (sq_le_sq₀ (by linarith) (by norm_num) |>.mpr hu.le) _)
  have hrate : |d / √(1 - R.t x ^ 2)| ≤ (78 / 100) / √(1 - (88 / 100 : ℝ) ^ 2) := by
    rw [abs_div, abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div₀ (by norm_num) hd (sqrt_pos.mpr (by norm_num)) hc
  have bound (w : ℝ) (hw : |w| ≤ |(1 : ℝ)| + |d / √(1 - R.t x ^ 2)|) :
      (R.g - R.a) * |w| < 2 := by
    rw [abs_one] at hw
    exact lt_of_le_of_lt (mul_le_mul R.span (hw.trans (add_le_add_right hrate _))
      (abs_nonneg _) (by norm_num)) turn_bound
  have hi := (hasDerivAt_id' x).hasDerivWithinAt (s := Icc R.a R.g)
  cases i with
  | short => exact ⟨_, hi.fun_add hp, bound _ (abs_add_le ..)⟩
  | long => exact ⟨_, hi.fun_sub hp, bound _ (abs_sub ..)⟩

end PositiveRun
end DelaunayChains.LabelExtension
