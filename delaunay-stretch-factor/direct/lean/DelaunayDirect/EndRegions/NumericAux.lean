import DelaunayDirect.EndRegions.ProfileRatRowTest
import DelaunayDirect.EndRegions.ProfileQuerySharp
import DelaunayDirect.EndRegions.StripCrossing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section
namespace DelaunayDirect.EndRegions
open DirectModel Real Set

namespace PriceChecks

structure Sample where
  v : ℝ
  vp : ℝ
  vpp : ℝ
  z : ℝ

variable (R : ℕ → ProfileRowData) (a c : ℝ)

def Reads (r : ℝ) (X : Sample) : Prop :=
  ∀ (q : ProfileQuery) (C R₀ Δ : ProfileInterval) H, q.Covers a → r ∈ q.time → c ∈ C →
    IsProfileQueryHull 1238 R q H → r0_of a ∈ R₀ → q.offset 1238 ∈ Δ →
    let E := q.eval 1238 R H C R₀ Δ
    X.v ∈ E.v ∧ X.vp ∈ E.vp ∧ X.vpp ∈ E.vpp ∧ X.z ∈ E.z ∧
      ∀ D, IsProfileSharpTest q.time C H.p E D → X.vpp ∈ D.vpp

def Minor (x s : ℝ) (X Y : Sample) : Prop :=
  let y := returnY x s
  let g := 1 - c * cos y + Y.v
  let gp := c * sin y + Y.vp
  let gpp := c * cos y + Y.vpp
  let l := d₀' s - 1
  let A := X.vpp - p₀ s * gpp
  let B := p₀' s * gp + p₀ s * l * gpp
  let D := -p₀'' s * g - 2 * p₀' s * l * gp - p₀ s * (l ^ 2 * gpp + d₀'' s * gp)
  1 < X.z - p₀ s * (Y.z - cos y) ∧ 0.001 < A ∧ B * B < (A - 0.001) * (D - 0.001)

def Center (b : ℝ) (X Y : Sample) : Prop :=
  let s := stripCenter.2
  let y := returnY stripCenter.1 s
  let g := 1 - c * cos y + Y.v
  let gp := c * sin y + Y.vp
  let j := X.v - p₀ s * g
  (X.vp + p₀ s * gp) ^ 2 + (-p₀' s * g - p₀ s * (d₀' s - 1) * gp) ^ 2 ≤ b ∧
    (c = stripCMinus → j < 0) ∧ (c = stripCPlus → 0 < j - b / (2 * 0.001))

def Clip (r g d : ℝ) : Prop :=
  (r ≤ r0_of a ∧ g = 0 ∧ d = 0) ∨ (r0_of a ≤ r ∧ ∃ U, Reads R a c r U ∧
    g = 1 - c * cos r + U.v ∧ d = c * sin r + U.vp)

def ratio (s : ℝ) := (1 - sinc s) * sinc (d₀ s) / ((1 + sinc (d₀ s)) * sinc s)
def walls := Icc (π - 204 / 100) (204 / 100)

def Pair (A s g d h k : ℝ) : Prop :=
  Clip R a c (A - sin s) g d ∧ Clip R a c (π - A - sin (d₀ s)) h k

def Outside (A s req : ℝ) : Prop :=
  (∀ g d h k, Pair R a c A s g d h k → req < g - 1 + c * cos (A - sin s) - ratio s * h) ∨
  (0.01 < s ∧ ∃ m ∈ Ioo (π - 204 / 100) (204 / 100), ∃ t ∈ Ioo 0 1.08, ∀ g d h k,
    Pair R a c m t g d h k → ∀ u ∈ uIcc m A, ∀ v ∈ uIcc t s,
    ∀ G D H K, Pair R a c u v G D H K →
    let vp := D - c * sin (u - sin v)
    req < g - 1 + c * cos (m - sin t) - p₀ t * h + (A - m) * (vp + p₀ v * K) +
      (s - t) * (-cos v * vp - p₀' v * H + p₀ v * K * cos (d₀ v) * d₀' v))

structure Scalar (R : ℕ → ProfileRowData) (a : ℝ) : Prop where
  minors : ∀ c ∈ boxI, ∀ x s, (x, s) ∈ stripBox → ∀ X Y,
    Reads R a c x X → Reads R a c (returnY x s) Y → Minor c x s X Y
  center : ∃ b < (0.001 * (1 / 10 ^ 6) / 2) ^ 2, ∀ c ∈ Icc stripCMinus stripCPlus,
    ∀ X Y, Reads R a c stripCenter.1 X → Reads R a c (returnY stripCenter.1 stripCenter.2) Y →
    Center c b X Y
  exterior : ∀ c ∈ boxI, ∀ A ∈ walls, ∀ s ∈ Icc 0 1.08, (A - sin s, s) ∉ stripBox →
    ∀ x t, |x - stripCenter.1| ≤ 1 / 10 ^ 6 → |t - stripCenter.2| ≤ 1 / 10 ^ 6 →
      Outside R a c A s (1 / 10 ^ 4 * ((A - sin s - x) ^ 2 + (s - t) ^ 2))

def Bends : Prop :=
  ∀ s ∈ Icc (0.52 : ℝ) 0.90, ∀ u ∈ Icc (1 : ℝ) 1.31, ∀ z ∈ Icc (-1 : ℝ) (-0.975),
  ∀ y ∈ Icc (0 : ℝ) 1, ∀ X, Reads R a c (u + j z s) X →
    let h := sin (j z s)
    let b := cos (j z s)
    let g := 1 - c * cos (u + j z s) + X.v
    let gp := c * sin (u + j z s) + X.vp
    let gpp := c * cos (u + j z s) + X.vpp
    let m := (b * g + h * gp) / (1 + b)
    let w := h * g / sin s
    let S := sin (s * y)
    let B := cos (s * y)
    let n := 1 - z * B
    (1 + z) * m < w ∧ 0 < 2 * c * S * sin (u + s * (1 - y)) - S ^ 2 * (w - z * m) -
      2 * S * B * (h * gp / sin s) + S ^ 2 * (h * gpp / sin s) -
      2 * S * n * ((b * gp + h * gpp) / (1 + b)) +
      n ^ 2 * (sin s * (-h * g + 2 * b * gp + h * gpp + m * h) / (1 + b) ^ 2)

variable (r v : ℝ)

def Piece (x b d : ℝ) : Prop :=
  (x ≤ r0_of a ∧ b = c * cos x - 1 ∧ d = -c * sin x) ∨
  (x ∈ Icc (r0_of a) r ∧ ∃ X, Reads R a c x X ∧ b = X.v ∧ d = X.vp) ∨
  (x ∈ Icc r (π - r0_of a) ∧ b = v * (1 - ((x - r) / (π - r0_of a - r)) ^ 2) ∧
    d = -2 * v * (x - r) / (π - r0_of a - r) ^ 2) ∨
  (π - r0_of a ≤ x ∧ b = 0 ∧ d = 0)

def EndG (x g d : ℝ) := Piece R a c r v x (g - 1 + c * cos x) (d - c * sin x)

def Tight : Prop :=
  ∀ x ∈ Icc 0 r, ∀ s ∈ Icc 0 bCap, x + sin s ∉ walls → ∀ b d g k,
    Piece R a c r v x b d → EndG R a c r v (π - (x + sin s) - sin (d₀ s)) g k →
    ratio s * g < b

def sincSlope (x : ℝ) := if x = 0 then 0 else (cos x - sinc x) / x
def mu (x : ℝ) := if x = 0 then 1 / 6 else (1 - sinc x) / x ^ 2

structure Raw where
  w : ℝ
  wp : ℝ
  wz : ℝ
  ws : ℝ

def RawAt (p z s : ℝ) (W : Raw) : Prop :=
  ∃ g d, EndG R a c r v (p - s + j z s) g d ∧
    let b := cos (j z s)
    let se := sinc (j z s)
    let t := (1 + z * cos s) / (1 + b)
    let q := (1 / sinc s + z) * se / (1 + se)
    let dq := -sincSlope s * se / (sinc s ^ 2 * (1 + se)) +
      (1 / sinc s + z) * sincSlope (j z s) * t / (1 + se) ^ 2
    W = ⟨q * g, q * d, (b * g + sin (j z s) * d) / (1 + b), dq * g + q * (t - 1) * d⟩

def Centered (p z s : ℝ) : Prop :=
  ∃ m ∈ Ioo (r0_of a) π, ∃ n ∈ Ioo (-1 : ℝ) 1, ∃ t ∈ Ioo 0 bCap,
  ∀ U V, RawAt R a c r v m n t U → RawAt R a c r v (π - m) (-n) t V →
  ∀ f ∈ uIcc m p, ∀ l ∈ uIcc n z, ∀ h ∈ uIcc t s, ∀ W B,
    RawAt R a c r v f l h W → RawAt R a c r v (π - f) (-l) h B →
    U.w - V.w - n + c * cos m + (p - m) * (W.wp + B.wp - c * sin f) +
      (z - n) * (W.wz + B.wz - 1) + (s - t) * (W.ws - B.ws) < 0

def Exclude : Prop :=
  ∀ p ∈ Icc (r0_of a) π, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc 0 bCap,
  ∀ g d b l f k h i, EndG R a c r v (p - s + j z s) g d → Piece R a c r v (π - p) b l →
    Piece R a c r v p f k → EndG R a c r v (π - p - s + j (-z) s) h i →
    let x := p - s + j z s
    let q := (1 / sinc s + z) * sinc (j z s) / (1 + sinc (j z s))
    let w := q * g
    let u := (1 + z * sinc s) / (1 + sinc (j z s))
    let D := s * (sinc (s / 2) ^ 2 / 2 + cos s * u ^ 2 * sinc (j z s / 2) ^ 2 / 2 -
      (1 - u) ^ 2 * mu (s - j z s))
    (s ∈ Ioo 0.53 0.87 ∧ z < -0.975 ∧ p - s ∈ Ioo 1.02 1.28 ∧ p + z * sin s ∈ Ioo 1.14 1.31) ∨
    x < r0_of a ∨ π - r0_of a < x ∨ 2.5 < x + j z s ∨ (q < 0.003 ∧ p < π - r) ∨
    d ∉ Icc 0.95 1.6 ∨ 1 + cos (j z s) < cos (j z s) * g + sin (j z s) * d ∨
    g * D < u * sinc (j z s) * d * (sinc (s - j z s) + cos s) ∨
    w < b ∨ w < z - c * cos p + f ∨
    w - (1 / sinc s - z) * sinc (j (-z) s) / (1 + sinc (j (-z) s)) * h - z + c * cos p < 0 ∨
    Centered R a c r v p z s

end PriceChecks

namespace MatchInputs
open ProfileRatInterval

def xBox : ProfileRatInterval := ⟨(1.28688, 1.28690), by decide +kernel⟩
def yBox : ProfileRatInterval := ⟨(1.17180, 1.17182), by decide +kernel⟩

def xValue := ball 3677751742174213523738735484410294803908120055469985132995 197 181816249 48
def yValue := ball 335115078304388813355797143485277873614119197139193146327 193 484352451 49

def value (row : ProfileRatRow) (i : ℕ) (X : ProfileRatInterval) :=
  horner row.vc (X - ProfileRowTime.entry i) 14 + mul offsets row.mesh.zz

abbrev Check (rows : ℕ → ProfileRatRow) : Prop :=
  value (rows 466) 466 xBox ≤ xValue ∧ value (rows 348) 348 yBox ≤ yValue

end MatchInputs

open PriceChecks

structure EndRegionBounds (M : MatchingRootBounds) (P : ProfileBounds M) : Prop where
  checks : ∃ rows bits, ProfileRatRow.TableCheck rows 1238 bits ∧
    let R := fun i => (rows i).real
    Scalar R M.a0 ∧ (∀ c ∈ boxI, Bends R M.a0 c) ∧
    (∀ V, Reads R M.a0 M.C_circ P.R_zero V →
      Tight R M.a0 M.C_circ P.R_zero V.v ∧ Exclude R M.a0 M.C_circ P.R_zero V.v) ∧
    (∀ x ∈ Icc (1.28688 : ℝ) 1.28690, ∀ X, Reads R M.a0 M.C_circ x X →
      X.v + X.vp * (P.R_zero - x) < 0) ∧
    (∀ x ∈ Icc (T M) (1.28690 + T M), 1.1 < M.C_circ * sin x) ∧ MatchInputs.Check rows

end DelaunayDirect.EndRegions
