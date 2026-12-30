module

public import DelaunayChains.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology

def HasTwoDerivsAt (f : ℝ → ℝ) (v a t : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 t, HasDerivAt f (g s) s) ∧ g t = v ∧ HasDerivAt g a t

namespace HasTwoDerivsAt

variable {f g : ℝ → ℝ} {v w a b t : ℝ}

theorem first (h : HasTwoDerivsAt f v a t) : HasDerivAt f v t := by
  obtain ⟨u, hu, rfl, -⟩ := h
  exact hu.self_of_nhds

theorem second (h : HasTwoDerivsAt f v a t) : HasDerivAt (deriv f) a t := by
  obtain ⟨u, hu, -, ha⟩ := h
  exact ha.congr_of_eventuallyEq (hu.mono fun _ hs => hs.deriv)

theorem affine (p m t : ℝ) : HasTwoDerivsAt (fun s => p + m * s) m 0 t := by
  refine ⟨fun _ => m, .of_forall fun s => ?_, rfl, hasDerivAt_const t m⟩
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul m).const_add p

theorem const_mul (c : ℝ) (h : HasTwoDerivsAt f v a t) :
    HasTwoDerivsAt (fun s => c * f s) (c * v) (c * a) t := by
  obtain ⟨u, hu, rfl, ha⟩ := h
  exact ⟨fun s => c * u s, hu.mono fun _ hs => hs.const_mul c, rfl, ha.const_mul c⟩

theorem sub (hf : HasTwoDerivsAt f v a t) (hg : HasTwoDerivsAt g w b t) :
    HasTwoDerivsAt (fun s => f s - g s) (v - w) (a - b) t := by
  obtain ⟨u, hu, rfl, ha⟩ := hf
  obtain ⟨z, hz, rfl, hb⟩ := hg
  refine ⟨fun s => u s - z s, ?_, rfl, ha.fun_sub hb⟩
  filter_upwards [hu, hz] with s hs hs' using hs.fun_sub hs'

theorem not_isLocalMax (h : HasTwoDerivsAt f v a t) (ha : 0 < a) : ¬ IsLocalMax f t := by
  intro hm
  have hpos : deriv (deriv f) t > 0 := h.second.deriv.symm ▸ ha
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hm.deriv_eq_zero h.first.continuousAt
  have he := eventuallyEq_of_isMinFilter_of_isMaxFilter hmin hm
  exact ha.ne' (by simpa only [h.second.deriv, deriv_const'] using he.deriv.deriv_eq)

end HasTwoDerivsAt

theorem hasDerivAt_separation {V : ℝ → Pt} {u w t : ℝ}
    (hx : HasDerivAt (fun s => x (V s)) u t) (hy : HasDerivAt (fun s => y (V s)) w t)
    (hne : ‖V t‖ ≠ 0) :
    HasDerivAt (fun s => ‖V s‖) ((x (V t) * u + y (V t) * w) / ‖V t‖) t := by
  have hs : HasDerivAt (fun s => ‖V s‖ ^ 2) (2 * (x (V t) * u + y (V t) * w)) t := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [sq]
    apply ((hx.fun_mul hx).fun_add (hy.fun_mul hy)).congr_deriv
    ring
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    using hs.sqrt (pow_ne_zero 2 hne)

theorem separation_derivatives {V : ℝ → Pt} {u w a b : ℝ} (h0 : V 0 = !₂[1, 0])
    (hx : HasTwoDerivsAt (fun t => x (V t)) u a 0)
    (hy : HasTwoDerivsAt (fun t => y (V t)) w b 0) :
    HasTwoDerivsAt (fun t => ‖V t‖) u (a + w ^ 2) 0 := by
  have hx0 : x (V 0) = 1 := by rw [h0]; rfl
  have hy0 : y (V 0) = 0 := by rw [h0]; rfl
  have hd0 : ‖V 0‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [h0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hne : ‖V 0‖ ≠ 0 := hd0.trans_ne one_ne_zero
  obtain ⟨U, hU, rfl, hU'⟩ := hx
  obtain ⟨W, hW, rfl, hW'⟩ := hy
  have hX := hU.self_of_nhds
  have hY := hW.self_of_nhds
  have hD := hasDerivAt_separation hX hY hne
  refine ⟨fun t => (x (V t) * U t + y (V t) * W t) / ‖V t‖, ?_, ?_, ?_⟩
  · filter_upwards [hU, hW, hD.continuousAt.eventually_ne hne] with t ht ht' hn
    exact hasDerivAt_separation ht ht' hn
  · simp [hx0, hy0, hd0]
  · have hnum := (hX.fun_mul hU').fun_add (hY.fun_mul hW')
    apply (hnum.fun_div hD hne).congr_deriv
    rw [hx0, hy0, hd0]
    ring

end DelaunayChains.MaximalChain
