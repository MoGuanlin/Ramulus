module

public import DelaunayStretch.NumericInterface.Characteristic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Calibration
open Real

def q (p s t : ℝ) : ℝ := -p - s - t

def J (s t : ℝ) : ℝ := arcsin s - arcsin t - s - t

def N (U : ℝ) (φ : ℝ → ℝ) (p s t : ℝ) : ℝ :=
  arcsin s - arcsin t - U * (d t * cos (q p s t) - d s * cos p) +
    t * φ (q p s t) - s * φ p

def Js (s t : ℝ) : ℝ := deriv (fun v => J v t) s
def Jt (s t : ℝ) : ℝ := deriv (J s) t

def Np (U : ℝ) (φ : ℝ → ℝ) (p s t : ℝ) : ℝ := deriv (fun v => N U φ v s t) p
def Ns (U : ℝ) (φ : ℝ → ℝ) (p s t : ℝ) : ℝ := deriv (fun v => N U φ p v t) s
def Nt (U : ℝ) (φ : ℝ → ℝ) (p s t : ℝ) : ℝ := deriv (N U φ p s) t

variable {s t : ℝ}

private theorem asin_deriv (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt arcsin (1 / d s) s :=
  hasDerivAt_arcsin (neg_one_lt_zero.trans hs.1).ne' hs.2.ne

theorem Js_eq (hs : s ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) : Js s t = 1 / d s - 1 :=
  ((((asin_deriv hs).sub_const (arcsin t)).sub (hasDerivAt_id' s)).sub_const t).deriv

theorem Jt_eq (s : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : Jt s t = -(1 / d t) - 1 :=
  ((((asin_deriv ht).const_sub (arcsin s)).sub_const s).sub (hasDerivAt_id' t)).deriv

theorem Jt_neg (s : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : Jt s t < 0 := by
  rw [Jt_eq s ht]
  exact sub_neg.mpr ((neg_lt_zero.mpr (one_div_pos.mpr (d_pos ht))).trans zero_lt_one)

section Variation

variable {P S T : ℝ → ℝ} {p' s' t' z : ℝ}
  (hP : HasDerivAt P p' z) (hS : HasDerivAt S s' z) (hT : HasDerivAt T t' z)
  (hs : S z ∈ Set.Ioo (0 : ℝ) 1) (ht : T z ∈ Set.Ioo (0 : ℝ) 1)
include hS hT hs ht

theorem hasDerivAt_J :
    HasDerivAt (fun u => J (S u) (T u)) (Js (S z) (T z) * s' + Jt (S z) (T z) * t') z := by
  rw [Js_eq hs, Jt_eq _ ht]
  refine (((((asin_deriv hs).comp z hS).sub
    ((asin_deriv ht).comp z hT)).sub hS).sub hT).congr_deriv ?_
  ring

private def phase (U : ℝ) (φ : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  -(U * d x * sin θ) - x * deriv φ θ

private def control (U : ℝ) (φ : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  1 / d x - U * (x / d x) * cos θ - φ θ

variable (U : ℝ) {φ : ℝ → ℝ} (hp : DifferentiableAt ℝ φ (P z))
  (hq : DifferentiableAt ℝ φ (q (P z) (S z) (T z)))
include hP hp hq

private theorem hasDerivAt_N_aux :
    HasDerivAt (fun u => N U φ (P u) (S u) (T u))
      (phase U φ (P z) (S z) * p' + control U φ (P z) (S z) * s' -
       phase U φ (q (P z) (S z) (T z)) (T z) * (-p' - s' - t') -
       control U φ (q (P z) (S z) (T z)) (T z) * t') z := by
  have hQ : HasDerivAt (fun u => q (P u) (S u) (T u)) (-p' - s' - t') z :=
    (hP.neg.sub hS).sub hT
  have ha := ((asin_deriv hs).comp z hS).sub ((asin_deriv ht).comp z hT)
  have hc := (((hasDerivAt_d ht).comp z hT).mul hQ.cos).sub
    (((hasDerivAt_d hs).comp z hS).mul hP.cos)
  refine (((ha.sub (hc.const_mul U)).add (hT.mul (hq.hasDerivAt.comp z hQ))).sub
    (hS.mul (hp.hasDerivAt.comp z hP))).congr_deriv ?_
  simp only [Function.comp_apply, phase, control]
  ring

theorem hasDerivAt_N :
    HasDerivAt (fun u => N U φ (P u) (S u) (T u))
      (Np U φ (P z) (S z) (T z) * p' + Ns U φ (P z) (S z) (T z) * s' +
        Nt U φ (P z) (S z) (T z) * t') z := by
  have dp := hasDerivAt_N_aux (hasDerivAt_id' (P z)) (hasDerivAt_const (P z) (S z))
    (hasDerivAt_const (P z) (T z)) hs ht U hp hq
  have ds := hasDerivAt_N_aux (hasDerivAt_const (S z) (P z)) (hasDerivAt_id' (S z))
    (hasDerivAt_const (S z) (T z)) hs ht U hp hq
  have dt := hasDerivAt_N_aux (hasDerivAt_const (T z) (P z)) (hasDerivAt_const (T z) (S z))
    (hasDerivAt_id' (T z)) hs ht U hp hq
  refine (hasDerivAt_N_aux hP hS hT hs ht U hp hq).congr_deriv ?_
  unfold Np Ns Nt
  rw [dp.deriv, ds.deriv, dt.deriv]
  ring

end Variation

theorem Np_eq {U p : ℝ} {φ : ℝ → ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hp : DifferentiableAt ℝ φ p)
    (hq : DifferentiableAt ℝ φ (q p s t)) :
    Np U φ p s t = U * (d t * sin (-q p s t) - d s * sin p) -
      t * deriv φ (q p s t) - s * deriv φ p := by
  have h := hasDerivAt_N_aux (hasDerivAt_id' p) (hasDerivAt_const p s)
    (hasDerivAt_const p t) hs ht U hp hq
  rw [Np, h.deriv, sin_neg]
  unfold phase
  ring

end DelaunayStretch.Calibration
