import DelaunayDirect.NumericInterface

namespace DelaunayDirect.MediumAngles

open DirectModel Real

noncomputable section

variable (M : MatchingRootBounds)

def T : ℝ := r0_of M.a0
def F : ℝ := π - T M
def beta : ℝ → ℝ := M.beta_fam M.C_circ
def b : ℝ := beta M (T M)

def crossing : ℝ → ℝ := Function.invFunOn (beta M) domR
def r₁ : ℝ := crossing M (T M)

def d (r : ℝ) : ℝ := beta M (min r (r₁ M))
def frozenX (r : ℝ) : ℝ := r + sin (d M r)

variable {M} (P : ProfileBounds M)

def B (r : ℝ) : ℝ :=
  if r < T M then M.C_circ * cos r - 1
  else if r ≤ P.R_zero then P.V_ext r
  else if r < F M then P.V_ext P.R_zero * (1 - (r - P.R_zero)^2 / (F M - P.R_zero)^2)
  else 0

def G (r : ℝ) : ℝ := 1 - M.C_circ * cos r + B P r

def k (r t : ℝ) : ℝ :=
  P_pi2 - t + sin t - M.C_circ * sin (r + t) + 2 * sin t * B P r

def kR (M : MatchingRootBounds) (r t p : ℝ) : ℝ :=
  -M.C_circ * cos (r + t) + 2 * sin t * p

def kRR (M : MatchingRootBounds) (r t q : ℝ) : ℝ :=
  M.C_circ * sin (r + t) + 2 * sin t * q

def tailCurvature : ℝ := -2 * P.V_ext P.R_zero / (F M - P.R_zero) ^ 2

def midSlope (r : ℝ) : ℝ :=
  if r ≤ P.R_zero then deriv P.V_ext r else tailCurvature P * (r - P.R_zero)

def IsMidCurvature (r q : ℝ) : Prop :=
  (r ≤ P.R_zero ∧ q = deriv (deriv P.V_ext) r) ∨ (P.R_zero ≤ r ∧ q = tailCurvature P)

def frozenSExpr (C x t v p : ℝ) : ℝ :=
  C * sin (x - sin t) - sin t + (t - P_pi2 + v) * cos t - p * sin t * cos t

def frozenSTExpr (C x t v p : ℝ) : ℝ :=
  -C * cos t * cos (x - sin t) - sin t * (t - P_pi2 + v) - p * (cos t ^ 2 - sin t ^ 2)

def frozenSTTExpr (C x t v p : ℝ) : ℝ :=
  C * (sin t * cos (x - sin t) - cos t ^ 2 * sin (x - sin t)) - sin t -
    cos t * (t - P_pi2 + v) + 4 * p * sin t * cos t

def frozenSX (r t q : ℝ) : ℝ :=
  M.C_circ * cos (frozenX M r - sin t) + cos t * kR M r (d M r) (midSlope P r) -
    sin t * cos t * kRR M r (d M r) q

def fixedStartSlope (r q : ℝ) : ℝ :=
  M.C_circ * sin r * cos (T M) - M.a0 * kR M r (T M) (midSlope P r) -
    kRR M r (T M) q * cos (2 * T M)

def Dφ (φ u : ℝ) : ℝ :=
  let q := φ / P_pi2 - 1
  let Ap := (-1.57622784 + 4 * 0.56819470 * q) / P_pi2
  let Bp := (0.15554036 + 4 * 0.17220560 * q) / P_pi2
  (Ap + Bp * (4 * u ^ 2 - 3)) * u

def Du (φ u : ℝ) : ℝ :=
  let q := φ / P_pi2 - 1
  let r := 2 * q ^ 2 - 1
  (-0.34577168 - 1.57622784 * q + 0.56819470 * r) +
    (0.24447666 + 0.15554036 * q + 0.17220560 * r) * (12 * u ^ 2 - 3)

def faceJ (t φ u : ℝ) : ℝ := sin t * cos φ - cos t ^ 2 * sin φ - cos t * u

def faceE (C t φ u v vφ vu : ℝ) : ℝ :=
  -1 + C * (cos t ^ 2 * cos φ + sin t * sin φ) + cos t * v -
    sin t * cos t * vφ + faceJ t φ u * vu

end

end DelaunayDirect.MediumAngles
