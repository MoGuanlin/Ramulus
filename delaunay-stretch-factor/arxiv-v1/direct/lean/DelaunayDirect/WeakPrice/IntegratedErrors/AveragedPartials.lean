module

public import DelaunayDirect.WeakPrice.IntegratedErrors.ReadingLipschitz
public import DelaunayDirect.WeakPrice.IntegratedErrors.TransverseBilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory

namespace Grid

variable {n : ℕ} {x : Fin (n + 1) → ℝ} {i : Fin n}

theorem AffineOnEdge.hasDerivAt {g : ℝ → ℝ} (hg : AffineOnEdge x i g) {y : ℝ}
    (hy : y ∈ Ioo (x i.castSucc) (x i.succ)) :
    HasDerivAt g (forwardSlope x (g ∘ x) i) y := by
  have hd := (((hasDerivAt_id' y).sub_const (x i.castSucc)).const_mul
    (forwardSlope x (g ∘ x) i)).add_const (g (x i.castSucc))
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hy.1 hy.2] with u hu
  exact hg.eq_slope hu

theorem AffineOnEdge.lineDeriv_eq {g : ℝ → ℝ} (hg : AffineOnEdge x i g) {a b y : ℝ}
    (ha : a ≤ x i.castSucc) (hb : x i.succ ≤ b) (hy : y ∈ Ioo (x i.castSucc) (x i.succ)) :
    lineDeriv g a b y = forwardSlope x (g ∘ x) i := by
  rw [lineDeriv, ite_eq_left (mem_Ioo.mp (Ioo_subset_Ioo ha hb hy))]
  exact (hg.hasDerivAt hy).deriv

namespace TransverseBilinear

variable {f : Params → ℝ} {j h : Fin n} {k z : ℝ}

theorem dk_eq_forwardSlope (hb : TransverseBilinear n f) (t z : ℝ)
    (hk : k ∈ Ioo (labelNode j.castSucc) (labelNode j.succ)) :
    dk f (t, k, z) = forwardSlope labelNode (fun b => f (t, labelNode b, z)) j :=
  (hb.k_affine t z j).lineDeriv_eq
    (labelNode_mem j.pos _).1 (labelNode_mem j.pos _).2 hk

theorem dz_eq_forwardSlope (hb : TransverseBilinear n f) (t k : ℝ)
    (hz : z ∈ Ioo (unitNode h.castSucc) (unitNode h.succ)) :
    dz f (t, k, z) = forwardSlope unitNode (fun d => f (t, k, unitNode d)) h :=
  (hb.z_affine t k h).lineDeriv_eq
    (unitNode_mem h.pos _).1 (unitNode_mem h.pos _).2 hz

end TransverseBilinear

end Grid

variable {a b lo hi ρ t : ℝ} {g : ℝ → ℝ}

theorem lineDeriv_eqOn_deriv (g : ℝ → ℝ) (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) :
    EqOn (lineDeriv g lo hi) (deriv g) (uIoo a b) := by
  intro u hu
  exact ite_eq_left (mem_Ioo.mp (uIoo_subset_Ioo ha hb hu))

theorem integral_lineDeriv_eq_sub (hg : AbsolutelyContinuousOnInterval g a b)
    (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) :
    ∫ u in a..b, lineDeriv g lo hi u = g b - g a :=
  (intervalIntegral.integral_congr_uIoo (lineDeriv_eqOn_deriv g ha hb)).trans
    hg.integral_deriv_eq_sub

open Grid

namespace Trial

variable {m : ℕ} {j h : Fin (m ^ 2)} {k z : ℝ}

namespace Feasible

variable {p : Trial m} {P : Params}

theorem integral_dt_eq_sub (hp : p.Feasible) (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    ∫ u in a..b, dt p.interpolant (u, k, z) = p.interpolant (b, k, z) - p.interpolant (a, k, z) :=
  integral_lineDeriv_eq_sub (hp.absolutelyContinuousOnInterval_interpolant_t hk hz ha hb) ha hb

end Feasible

end Trial

end DelaunayDirect.WeakPrice.IntegratedErrors
