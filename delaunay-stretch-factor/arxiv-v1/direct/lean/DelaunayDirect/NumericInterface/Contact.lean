module

public import DelaunayDirect.NumericInterface.Characteristic
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.ODE

open Real

def q (p s t : ℝ) : ℝ := -p - s - t

def C (s t : ℝ) : ℝ := arcsin s - arcsin t - s - t

def N (U : ℝ) (φ : ℝ → ℝ) (p s t : ℝ) : ℝ :=
  arcsin s - arcsin t - U * (c t * cos (q p s t) - c s * cos p) +
    t * φ (q p s t) - s * φ p

def Cs (s : ℝ) : ℝ := 1 / c s - 1

def Ct (t : ℝ) : ℝ := -(1 / c t) - 1

def Nq (U : ℝ) (φ' : ℝ → ℝ) (p s t : ℝ) : ℝ :=
  U * c t * sin (q p s t) + t * φ' (q p s t)

def Np (U : ℝ) (φ' : ℝ → ℝ) (p s t : ℝ) : ℝ :=
  -U * c s * sin p - s * φ' p - Nq U φ' p s t

def Ns (U : ℝ) (φ φ' : ℝ → ℝ) (p s t : ℝ) : ℝ :=
  (1 - U * s * cos p) / c s - φ p - Nq U φ' p s t

def Nt (U : ℝ) (φ φ' : ℝ → ℝ) (p s t : ℝ) : ℝ :=
  -(1 - U * t * cos (q p s t)) / c t + φ (q p s t) - Nq U φ' p s t

variable {P S T φ φ' : ℝ → ℝ} {a dp ds dt : ℝ}

private theorem asin_path {X : ℝ → ℝ} {dx : ℝ}
    (hX : HasDerivAt X dx a) (hx : |X a| < 1) :
    HasDerivAt (fun r => arcsin (X r)) (1 / c (X a) * dx) a :=
  (hasDerivAt_arcsin (abs_lt.mp hx).1.ne' (abs_lt.mp hx).2.ne).comp a hX

theorem hasDerivAt_C (hS : HasDerivAt S ds a) (hT : HasDerivAt T dt a)
    (hs : |S a| < 1) (ht : |T a| < 1) :
    HasDerivAt (fun r => C (S r) (T r)) (Cs (S a) * ds + Ct (T a) * dt) a := by
  refine ((((asin_path hS hs).fun_sub (asin_path hT ht)).fun_sub hS).fun_sub hT).congr_deriv ?_
  unfold Cs Ct
  ring

theorem hasDerivAt_N (U : ℝ) (hP : HasDerivAt P dp a) (hS : HasDerivAt S ds a)
    (hT : HasDerivAt T dt a) (hs : |S a| < 1) (ht : |T a| < 1)
    (hp : HasDerivAt φ (φ' (P a)) (P a))
    (hq : HasDerivAt φ (φ' (q (P a) (S a) (T a))) (q (P a) (S a) (T a))) :
    HasDerivAt (fun r => N U φ (P r) (S r) (T r))
      (Np U φ' (P a) (S a) (T a) * dp + Ns U φ φ' (P a) (S a) (T a) * ds +
        Nt U φ φ' (P a) (S a) (T a) * dt) a := by
  have hQ : HasDerivAt (fun r => q (P r) (S r) (T r)) (-dp - ds - dt) a :=
    (hP.fun_neg.fun_sub hS).fun_sub hT
  have hd := (asin_path hS hs).fun_sub (asin_path hT ht)
  have hout := ((hasDerivAt_c ht).comp a hT).fun_mul hQ.cos
  have hin := ((hasDerivAt_c hs).comp a hS).fun_mul hP.cos
  have hb := hd.fun_sub ((hout.fun_sub hin).const_mul U)
  refine ((hb.fun_add (hT.fun_mul (hq.comp a hQ))).fun_sub
    (hS.fun_mul (hp.comp a hP))).congr_deriv ?_
  simp only [Function.comp_apply, Np, Ns, Nt, Nq, div_eq_mul_inv]
  ring

end DelaunayDirect.ODE
