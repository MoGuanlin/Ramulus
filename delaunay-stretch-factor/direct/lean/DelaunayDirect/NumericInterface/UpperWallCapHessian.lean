module

public import DelaunayDirect.NumericInterface.UpperWallCapCover
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set WallSpan

namespace WallCap

def jet (U z w : ℝ) : ℝ × ℝ × ℝ :=
  let fp := (U * cos z + U * w * (1 - w ^ 2) * sin z - w) / ODE.c w ^ 3
  (ODE.F U z w + w * fp, fp, (fp - ODE.Fz U z w) / w)

def hessian (U θ ξ : ℝ) (P Q : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let (fθ, fpθ, fppθ) := P
  let (fξ, fpξ, fppξ) := Q
  let L := -θ - ξ
  let d := sinESecond L * (fθ + fξ + U * (sin ξ - sin θ))
  let u := sinBSlope L * (fpθ - U * cos θ)
  let v := sinESlope L * (fpξ + U * cos ξ)
  let w := sin (b L) * (fppθ + U * sin θ)
  let r := sin (e L) * (fppξ - U * sin ξ)
  !![d + 2 * u - w, d + u - v; d + u - v, d - 2 * v + r]

theorem hessian_det (U θ ξ : ℝ) (P Q : ℝ × ℝ × ℝ) :
    (hessian U θ ξ P Q).det = hessian U θ ξ P Q 0 0 * hessian U θ ξ P Q 1 1 -
      hessian U θ ξ P Q 0 1 ^ 2 := by
  rw [Matrix.det_fin_two, sq]
  rfl

end WallCap

open WallCap

namespace ODERootData

variable (R : ODERootData) {θ ξ z x y : ℝ}

theorem wallCap_jet (z : ℝ) :
    jet R.U_star z (R.sigma z) = (R.f z, R.slope z, R.fSecond z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [jet, fSecond, f, slope, ODE.f, ODE.slope, ODE.Fx] <;> ring

def wallCapJetHessian (θ ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  hessian R.U_star θ ξ (jet R.U_star θ (R.sigma θ)) (jet R.U_star ξ (R.sigma ξ))

theorem wallCapSpanSecond_eq (hL : -θ - ξ ∈ Ioc 0 1.1) :
    R.wallCapSpanSecond θ ξ =
      sinESecond (-θ - ξ) * (R.f θ + R.f ξ + R.U_star * (sin ξ - sin θ)) := by
  rw [wallCapSpanSecond, eq_neg_of_add_eq_zero_left (sinSecond_sum hL), g, j]
  ring

theorem wallCapJetHessian_eq (hL : -θ - ξ ∈ Ioc 0 1.1) :
    R.wallCapJetHessian θ ξ =
      !![R.wallCapThetaTheta θ ξ, R.wallCapThetaXi θ ξ;
         R.wallCapThetaXi θ ξ, R.wallCapXiXi θ ξ] := by
  simp only [wallCapJetHessian, R.wallCap_jet, hessian, wallCapThetaTheta, wallCapThetaXi,
    wallCapXiXi, R.wallCapSpanSecond_eq hL, jSlope, gSlope, jSecond, gSecond, mul_assoc]

theorem wallCapJetHessian_det (hL : -θ - ξ ∈ Ioc 0 1.1) :
    (R.wallCapJetHessian θ ξ).det = R.wallCapDet θ ξ := by
  rw [R.wallCapJetHessian_eq hL, Matrix.det_fin_two_of, wallCapDet, sq]

end ODERootData

structure UpperWallCapHessianCert (R : ODERootData) : Prop where
  first_neg : ∀ k x y, (x, y) ∈ contactCell k →
    R.wallCapJetHessian (R.wallCapPhase x) (R.wallCapPhase y) 0 0 < 0
  det_pos : ∀ k x y, (x, y) ∈ contactCell k →
    let M := R.wallCapJetHessian (R.wallCapPhase x) (R.wallCapPhase y)
    0 < M 0 0 * M 1 1 - M 0 1 ^ 2

namespace UpperWallCapHessianCert

variable {R : ODERootData} (K : UpperWallCapHessianCert R) {θ ξ u v : ℝ}
include K

theorem wallCapXX_neg (k : ContactIndex) (x y : ℝ) (hz : (x, y) ∈ contactCell k) :
    R.wallCapXX x y < 0 := by
  have h := K.first_neg k x y hz
  have hm := R.wallCapPhase_mem_contact_iff.mpr (contactCell_subset k hz)
  rw [R.wallCapJetHessian_eq (R.wallCapContact_bounds hm).2.2] at h
  exact (R.wallCapXX_neg_iff x y).mpr h

theorem wallCapNormalizedDet_pos (k : ContactIndex) (x y : ℝ) (hz : (x, y) ∈ contactCell k) :
    0 < R.wallCapNormalizedDet x y := by
  have hm := R.wallCapPhase_mem_contact_iff.mpr (contactCell_subset k hz)
  rw [R.wallCapNormalizedDet_pos_iff, ← R.wallCapJetHessian_det (R.wallCapContact_bounds hm).2.2]
  rw [ODERootData.wallCapJetHessian, hessian_det]
  exact K.det_pos k x y hz

variable {t : Tree} (hc : R.wallCapCover t)
include hc

variable (E : UpperWallEndpointCert R) (W : UpperWallSpanCert)
  (C : UpperSectorCurvatureCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) (T : UpperTraceCert R) {b e z : ℝ}
include E W C S H T

theorem wall_comparison (he : 0 < e) (heb : e < b) (hb : b ≤ 1.1)
    (hcoord : b - sin b = e + sin e) (hz : z ∈ Icc (-R.D) (R.D - (b - e))) :
    sin e / sin b * R.combinedG (-z - (b - e)) ≤ R.combinedJ z :=
  E.wall_comparison_of_cover W C S H T hc K.wallCapXX_neg K.wallCapNormalizedDet_pos
    he heb hb hcoord hz

end UpperWallCapHessianCert

end DelaunayDirect
