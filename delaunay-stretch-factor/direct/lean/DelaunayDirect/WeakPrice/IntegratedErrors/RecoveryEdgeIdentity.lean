module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryMeasures
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors.Grid

open MeasureTheory

variable {n : ℕ} {g : ℝ → ℝ}

def nodeDensity (j : Fin (n + 1)) : ℝ → ℝ :=
  if hj : 0 < j.val ∧ j.val < n then
    edgeDensity (n := n - 1) ⟨j.val - 1, by omega⟩
  else 0

@[fun_prop] theorem continuous_nodeDensity (j : Fin (n + 1)) : Continuous (nodeDensity j) := by
  unfold nodeDensity
  split
  · exact continuous_edgeDensity _
  · exact continuous_const

theorem nodeDensity_castSucc (i : Fin n) (x : ℝ) :
    nodeDensity i.castSucc x = ((n - 1).choose i.val : ℝ) * i.val *
      (x ^ (i.val - 1) * (1 - x) ^ (n - 1 - i.val)) := by
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · simp [nodeDensity, hi]
  have hc := Nat.add_one_mul_choose_eq (n - 2) (i.val - 1)
  rw [show n - 2 + 1 = n - 1 by omega, Nat.sub_add_cancel hi] at hc
  rw [nodeDensity, dite_eq_left ⟨hi, i.isLt⟩, edgeDensity]
  simp only [Fin.val_castSucc, show n - 1 - 1 = n - 2 by omega,
    show n - 2 - (i.val - 1) = n - 1 - i.val by omega]
  rw [← Nat.cast_mul, hc, Nat.cast_mul]

theorem nodeDensity_succ (i : Fin n) (x : ℝ) :
    nodeDensity i.succ x = ((n - 1).choose i.val : ℝ) * ((n - 1 - i.val : ℕ) : ℝ) *
      (x ^ i.val * (1 - x) ^ (n - 1 - i.val - 1)) := by
  rcases (show i.val + 1 ≤ n from i.isLt).eq_or_lt with hi | hi
  · simp [nodeDensity, hi, show n - 1 - i.val = 0 by omega]
  have hc := Nat.choose_mul_succ_eq (n - 2) i.val
  rw [show n - 2 + 1 = n - 1 by omega] at hc
  rw [nodeDensity, dite_eq_left ⟨Nat.succ_pos _, hi⟩, edgeDensity]
  simp only [Fin.val_succ, Nat.add_sub_cancel, show n - 1 - 1 = n - 2 by omega,
    show n - 2 - i.val = n - 1 - i.val - 1 by omega]
  rw [← Nat.cast_mul, Nat.mul_comm, hc, Nat.cast_mul]

theorem hasDerivAt_edgeDensity (i : Fin n) (x : ℝ) :
    HasDerivAt (edgeDensity i) ((n : ℝ) * (nodeDensity i.castSucc x - nodeDensity i.succ x)) x := by
  rw [nodeDensity_castSucc, nodeDensity_succ]
  unfold edgeDensity
  convert ((hasDerivAt_pow i.val x).fun_mul
    (((hasDerivAt_id' x).const_sub 1).fun_pow (n - 1 - i.val))).const_mul
      ((n : ℝ) * (n - 1).choose i.val) using 1
  ring

theorem integral_nodeLaw_eq_integral_nodeDensity_mul {j : Fin (n + 1)}
    (h₀ : 0 < j.val) (h₁ : j.val < n) (g : ℝ → ℝ) :
    ∫ x, g x ∂nodeLaw j = ∫ x in (0 : ℝ)..1, nodeDensity j x * g x := by
  rw [nodeLaw_of_interior h₀ h₁, integral_edgeLaw, nodeDensity, dite_eq_left ⟨h₀, h₁⟩]

theorem mul_integral_nodeLaw_castSucc (i : Fin n) (g : ℝ → ℝ) :
    (n : ℝ) * (∫ x, g x ∂nodeLaw i.castSucc) =
      edgeDensity i 0 * g 0 + n * ∫ x in (0 : ℝ)..1, nodeDensity i.castSucc x * g x := by
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · rw [show i.castSucc = 0 from Fin.ext hi, integral_nodeLaw_zero]
    simp [edgeDensity, nodeDensity, hi]
  rw [integral_nodeLaw_eq_integral_nodeDensity_mul (j := i.castSucc) hi i.isLt]
  simp [edgeDensity, zero_pow hi.ne']

theorem mul_integral_nodeLaw_succ (i : Fin n) (g : ℝ → ℝ) :
    (n : ℝ) * (∫ x, g x ∂nodeLaw i.succ) =
      edgeDensity i 1 * g 1 + n * ∫ x in (0 : ℝ)..1, nodeDensity i.succ x * g x := by
  rcases (show i.val + 1 ≤ n from i.isLt).eq_or_lt with hi | hi
  · rw [show i.succ = Fin.last n from Fin.ext hi, integral_nodeLaw_last i.pos]
    simp [edgeDensity, nodeDensity, show i.val = n - 1 by omega]
  rw [integral_nodeLaw_eq_integral_nodeDensity_mul (j := i.succ) (Nat.succ_pos _) hi]
  simp [edgeDensity, zero_pow (show n - 1 - i.val ≠ 0 by omega)]

theorem integrable_deriv_edgeLaw (i : Fin n) (hg : AbsolutelyContinuousOnInterval g 0 1) :
    Integrable (deriv g) (edgeLaw i) :=
  integrable_edgeLaw i hg.intervalIntegrable_deriv

theorem edge_identity (i : Fin n) (hg : AbsolutelyContinuousOnInterval g 0 1) :
    (n : ℝ) * ((∫ x, g x ∂nodeLaw i.succ) - ∫ x, g x ∂nodeLaw i.castSucc) =
      ∫ x, deriv g x ∂edgeLaw i := by
  have he : AbsolutelyContinuousOnInterval (edgeDensity i) 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold edgeDensity
    fun_prop
  have hi (j : Fin (n + 1)) :
      IntervalIntegrable (fun x => nodeDensity j x * g x) volume 0 1 :=
    ((continuous_nodeDensity j).continuousOn.mul hg.continuousOn).intervalIntegrable
  have hd (x : ℝ) : deriv (edgeDensity i) x * g x =
      n * (nodeDensity i.castSucc x * g x - nodeDensity i.succ x * g x) := by
    rw [(hasDerivAt_edgeDensity i x).deriv, mul_assoc, sub_mul]
  rw [mul_sub, mul_integral_nodeLaw_succ, mul_integral_nodeLaw_castSucc, integral_edgeLaw,
    he.integral_mul_deriv_eq_deriv_mul hg]
  simp_rw [hd]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi _) (hi _)]
  ring

theorem lineDeriv_ae_eq_deriv_edgeLaw (i : Fin n) (g : ℝ → ℝ) :
    lineDeriv g 0 1 =ᵐ[edgeLaw i] deriv g := by
  filter_upwards [ae_mem_Ioo_edgeLaw i] with x hx
  exact ite_eq_left hx

theorem integrable_lineDeriv_edgeLaw (i : Fin n) (hg : AbsolutelyContinuousOnInterval g 0 1) :
    Integrable (lineDeriv g 0 1) (edgeLaw i) :=
  (integrable_deriv_edgeLaw i hg).congr (lineDeriv_ae_eq_deriv_edgeLaw i g).symm

theorem edge_identity_lineDeriv (i : Fin n) (hg : AbsolutelyContinuousOnInterval g 0 1) :
    (n : ℝ) * ((∫ x, g x ∂nodeLaw i.succ) - ∫ x, g x ∂nodeLaw i.castSucc) =
      ∫ x, lineDeriv g 0 1 x ∂edgeLaw i :=
  (edge_identity i hg).trans (integral_congr_ae (lineDeriv_ae_eq_deriv_edgeLaw i g).symm)

theorem forwardSlope_integral_nodeLaw (i : Fin n) (hg : AbsolutelyContinuousOnInterval g 0 1) :
    forwardSlope unitNode (fun j => ∫ x, g x ∂nodeLaw j) i =
      ∫ x, lineDeriv g 0 1 x ∂edgeLaw i := by
  rw [forwardSlope, unitNode_step, div_div_eq_mul_div, div_one, mul_comm,
    edge_identity_lineDeriv i hg]

end DelaunayDirect.WeakPrice.IntegratedErrors.Grid
