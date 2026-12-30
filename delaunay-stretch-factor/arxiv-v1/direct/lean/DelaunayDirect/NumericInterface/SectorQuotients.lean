module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SectorSpan

open Real Filter
open scoped Topology

def v (L : ℝ) : ℝ := (L / 2) ^ 2

def A (L : ℝ) : ℝ := sinc (L / 2)

def d (L : ℝ) : ℝ := cos (L / 2)

def J (L : ℝ) : ℝ := if L = 0 then 1 / 6 else (1 - A L) / v L

def K (L : ℝ) : ℝ := if L = 0 then 1 / 3 else (A L - d L) / v L

def Kv (L : ℝ) : ℝ := if L = 0 then -1 / 30 else (A L - 3 * K L) / (2 * v L)

variable {L : ℝ}

@[simp] theorem J_zero : J 0 = 1 / 6 := ite_eq_left rfl
@[simp] theorem K_zero : K 0 = 1 / 3 := ite_eq_left rfl

theorem v_ne_zero (h : L ≠ 0) : v L ≠ 0 := pow_ne_zero _ (div_ne_zero h two_ne_zero)

theorem sin_half (L : ℝ) : sin (L / 2) = L / 2 * A L := by
  by_cases h : L = 0
  · simp [h]
  rw [A, sinc_of_ne_zero (div_ne_zero h two_ne_zero), mul_div_cancel₀ _ (div_ne_zero h two_ne_zero)]

theorem A_eq (L : ℝ) : A L = 1 - v L * J L := by
  by_cases h : L = 0
  · simp [h, A, v]
  rw [J, ite_eq_right h, mul_div_cancel₀ _ (v_ne_zero h), sub_sub_cancel]

theorem d_eq (L : ℝ) : d L = A L - v L * K L := by
  by_cases h : L = 0
  · simp [h, d, A, v]
  rw [K, ite_eq_right h, mul_div_cancel₀ _ (v_ne_zero h), sub_sub_cancel]

theorem hasDerivAt_v (L : ℝ) : HasDerivAt v (L / 2) L := by
  refine (((hasDerivAt_id' L).div_const 2).fun_pow 2).congr_deriv ?_
  norm_num
  ring

theorem hasDerivAt_d (L : ℝ) : HasDerivAt d (-L * A L / 4) L := by
  refine ((hasDerivAt_id' L).div_const 2).cos.congr_deriv ?_
  rw [sin_half]
  ring

theorem hasDerivAt_A (h : L ≠ 0) : HasDerivAt A (-L * K L / 4) L := by
  have hu := (hasDerivAt_id' L).div_const 2
  refine ((hu.sin.fun_div hu (div_ne_zero h two_ne_zero)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [sin_half, ← d, d_eq L, v]
    field_simp
    ring
  · filter_upwards [eventually_ne_nhds h] with x hx
    exact sinc_of_ne_zero (div_ne_zero hx two_ne_zero)

theorem hasDerivAt_K (h : L ≠ 0) : HasDerivAt K (L / 2 * Kv L) L := by
  have hk := ((hasDerivAt_A h).fun_sub (hasDerivAt_d L)).fun_div (hasDerivAt_v L) (v_ne_zero h)
  refine (hk.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Kv, ite_eq_right h, d_eq L]
    field_simp [v_ne_zero h]
    ring
  · filter_upwards [eventually_ne_nhds h] with x hx
    exact ite_eq_right hx

private theorem removable {F G B : ℝ → ℝ} {n : ℕ} (hn : n ≠ 0)
    (hf : ContinuousAt F 0) (hf₀ : F 0 = 0) (hb : ContinuousAt B 0) (hg₀ : G 0 = B 0)
    (he : ∀ L ≠ 0, F L / (L / 2) ^ n = G L)
    (hd : ∀ L ≠ 0, HasDerivAt F (n * (L / 2) ^ (n - 1) * (1 / 2) * B L) L) :
    ContinuousAt G 0 := by
  let D (L : ℝ) := n * (L / 2) ^ (n - 1) * (1 / 2)
  have hD : ∀ᶠ L in 𝓝[≠] (0 : ℝ), D L ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with L (h : L ≠ 0)
    unfold D
    positivity
  have hg : ∀ L : ℝ, HasDerivAt (fun x => (x / 2) ^ n) (D L) L :=
    fun L => ((hasDerivAt_id' L).div_const 2).fun_pow n
  rw [continuousAt_iff_punctured_nhds, hg₀]
  refine (HasDerivAt.lhopital_zero_nhdsNE (f := F) (f' := fun L => D L * B L)
    (eventually_mem_nhdsWithin.mono hd) (Eventually.of_forall hg) hD
    ?_ ?_ ?_).congr' (eventually_mem_nhdsWithin.mono he)
  · simpa only [hf₀] using continuousAt_iff_punctured_nhds.mp hf
  · simpa [hn] using (hg 0).continuousAt.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  · exact (continuousAt_iff_punctured_nhds.mp hb).congr'
      (hD.mono fun L h => (mul_div_cancel_left₀ (B L) h).symm)

theorem continuousAt_K_zero : ContinuousAt K 0 := by
  refine removable (n := 3) (F := fun x => sin (x / 2) - x / 2 * d x)
    (B := fun x => A x / 3) (by decide) (by unfold d; fun_prop) (by simp)
    (by unfold A; fun_prop) (by simp [A]) ?_ ?_
  · intro L h
    rw [K, ite_eq_right h, sin_half, v]
    field_simp
  · intro L _
    have hu := (hasDerivAt_id' L).div_const 2
    refine (hu.sin.fun_sub (hu.fun_mul (hasDerivAt_d L))).congr_deriv ?_
    norm_num [d]
    ring

theorem continuousAt_J_zero : ContinuousAt J 0 := by
  refine removable (n := 2) (F := fun x => 1 - A x) (B := fun x => K x / 2)
    (by decide) (by unfold A; fun_prop) (by simp [A])
    (continuousAt_K_zero.div_const _) (by norm_num) (fun _ h => (ite_eq_right h).symm) ?_
  intro L h
  refine ((hasDerivAt_A h).const_sub 1).congr_deriv ?_
  norm_num
  ring

end DelaunayDirect.SectorSpan
