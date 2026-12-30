module

public import DelaunayDirect.WeakPrice.IntegratedErrors.Trilinear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory AffineMap

namespace Grid

variable {n : ℕ}

def AffineOnEdge (x : Fin (n + 1) → ℝ) (i : Fin n) (g : ℝ → ℝ) : Prop :=
  ∀ ⦃y⦄, y ∈ Icc (x i.castSucc) (x i.succ) →
    g y = lineMap (g (x i.castSucc)) (g (x i.succ)) (fraction x i y)

variable {x : Fin (n + 1) → ℝ} {i : Fin n} {g : ℝ → ℝ}

theorem AffineOnEdge.eq_slope (hg : AffineOnEdge x i g) {y : ℝ}
    (hy : y ∈ Icc (x i.castSucc) (x i.succ)) :
    g y = forwardSlope x (g ∘ x) i * (y - x i.castSucc) + g (x i.castSucc) := by
  rw [hg hy, lineMap_apply_ring', fraction, forwardSlope, Function.comp_apply, Function.comp_apply]
  ring

structure TransverseBilinear (n : ℕ) (f : Params → ℝ) : Prop where
  k_affine : ∀ (t z : ℝ) (j : Fin n), AffineOnEdge labelNode j (fun k => f (t, k, z))
  z_affine : ∀ (t k : ℝ) (h : Fin n), AffineOnEdge unitNode h (fun z => f (t, k, z))

theorem trilinear_transverseBilinear (F : Node n → ℝ) :
    TransverseBilinear n (trilinear F) := by
  constructor
  · intro t z j k hk
    simp only [trilinear, lineInterp_eq_lineMap (strictMono_labelNode n) hk,
      lineInterp_node (strictMono_labelNode n), lineMap_apply_ring, lineInterp_add, lineInterp_mul]
  · intro t k h z hz
    simp only [trilinear, lineInterp_eq_lineMap (strictMono_unitNode n) hz,
      lineInterp_node (strictMono_unitNode n), lineMap_apply_ring, lineInterp_add, lineInterp_mul]

end Grid

end DelaunayDirect.WeakPrice.IntegratedErrors
