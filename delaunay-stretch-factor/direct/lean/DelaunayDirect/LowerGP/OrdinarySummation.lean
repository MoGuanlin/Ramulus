module

public import DelaunayDirect.LowerGP.OrdinaryLegality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Finset

def prefixVariation (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n - 1), |b (i + 1) - b i|

theorem prefixVariation_eq_of_monotoneOn {b : ℕ → ℝ} {n : ℕ}
    (hb : MonotoneOn b (Set.Iic (n - 1))) :
    prefixVariation b n = b (n - 1) - b 0 := by
  refine Eq.trans ?_ (sum_range_sub b (n - 1))
  apply sum_congr rfl
  intro i hi
  have hs : i + 1 ≤ n - 1 := mem_range.mp hi
  exact abs_of_nonneg (sub_nonneg.mpr (hb ((Nat.le_succ i).trans hs) hs (Nat.le_succ i)))

theorem sum_mul_inc_by_parts (b r : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, b i * (r (i + 1) - r i) =
      b (n - 1) * r n - b 0 * r 0 +
        ∑ i ∈ range (n - 1), (b i - b (i + 1)) * r (i + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp [mul_sub]
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ (n := n)]
      ring

private theorem abs_sum_mul_inc_le (b r : ℕ → ℝ) {n : ℕ} {A : ℝ}
    (hr : ∀ i ≤ n, |r i| ≤ A) :
    |∑ i ∈ range n, b i * (r (i + 1) - r i)| ≤
      A * (|b (n - 1)| + |b 0| + prefixVariation b n) := by
  have hm (t : ℝ) {i : ℕ} (hi : i ≤ n) : |t * r i| ≤ A * |t| := by
    rw [abs_mul, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hr i hi) (abs_nonneg t)
  rw [sum_mul_inc_by_parts, mul_add, mul_add, prefixVariation, mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sub _ _).trans (add_le_add (hm _ le_rfl) (hm _ (Nat.zero_le _)))
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_sub_comm (b (i + 1))]
    exact hm _ ((mem_range.mp hi).trans_le (Nat.sub_le n 1))

variable {R : ODERootData} {B : OrdinaryRun R} {ℓ₀ : ℝ} {n : ℕ}
local notation "ℓ₁" => OrdinaryRun.scale R ℓ₀ B.z₀

namespace OrdinaryPath

variable (W : OrdinaryPath B) (hB : B.Valid ℓ₀)
include hB

theorem abs_sum_mul_slack_inc_le_endpoints (hn : n ≤ B.stop) (b : ℕ → ℝ) :
    |∑ i ∈ range n, b i * (W.slack (i + 1) - W.slack i)| ≤
      3 * B.h / 2 * (|b (n - 1)| + |b 0| + prefixVariation b n) := by
  have hr (i : ℕ) (hi : i ≤ n) : |W.slack i - 3 * B.h / 2| ≤ 3 * B.h / 2 := by
    obtain ⟨hl, hu⟩ := W.slack_mem hB (hi.trans hn)
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  simpa only [sub_sub_sub_cancel_right] using
    abs_sum_mul_inc_le b (fun i => W.slack i - 3 * B.h / 2) hr

end OrdinaryPath

namespace OrdinaryRun.Valid

variable (V : B.Valid ℓ₀)
include V

theorem sigma_div_length_mem {i : ℕ} (hi : i ≤ B.stop) :
    R.sigma (B.phase i) / B.length i ∈ Set.Ioo 0 (1 / ℓ₁) := by
  have S := V.ordinaryStep hi
  obtain ⟨hx, hx'⟩ := R.state _ S.phase
  exact ⟨div_pos hx S.step.length_pos, (div_lt_div_of_pos_right hx' S.step.length_pos).trans_le
    (one_div_le_one_div_of_le S.scale_pos S.length.1)⟩

theorem sigma_div_length_variation_eq (hn : n ≤ B.stop) :
    prefixVariation (fun i => R.sigma (B.phase i) / B.length i) n =
      R.sigma (B.phase (n - 1)) / B.length (n - 1) - R.sigma (B.phase 0) / B.length 0 :=
  prefixVariation_eq_of_monotoneOn (V.sigma_div_length_strictMonoOn.monotoneOn.mono
    (Set.Iic_subset_Iic.mpr ((Nat.sub_le n 1).trans hn)))

end OrdinaryRun.Valid

theorem OrdinaryPath.abs_sum_sigma_div_length_mul_slack_inc_le
    (W : OrdinaryPath B) (V : B.Valid ℓ₀) (hn : n ≤ B.stop) :
    |∑ i ∈ range n, R.sigma (B.phase i) / B.length i * (W.slack (i + 1) - W.slack i)| ≤
      3 * B.h / ℓ₁ := by
  have hlast := V.sigma_div_length_mem ((Nat.sub_le n 1).trans hn)
  have hfirst := V.sigma_div_length_mem (Nat.zero_le _)
  refine (W.abs_sum_mul_slack_inc_le_endpoints V hn
    (fun i => R.sigma (B.phase i) / B.length i)).trans ?_
  rw [V.sigma_div_length_variation_eq hn, abs_of_pos hlast.1, abs_of_pos hfirst.1]
  calc
    _ = 3 * B.h * (R.sigma (B.phase (n - 1)) / B.length (n - 1)) := by ring
    _ ≤ 3 * B.h * (1 / ℓ₁) :=
      mul_le_mul_of_nonneg_left hlast.2.le (mul_nonneg (by norm_num) V.mesh.1.le)
    _ = _ := by rw [← mul_div_assoc, mul_one]

end DelaunayDirect.LowerGP
