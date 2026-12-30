import DelaunayDirect.MediumAngles.MiddleData
import DelaunayDirect.MediumAngles.StripData
import DelaunayDirect.MediumAngles.SymmetryAndRules

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

def gridLo : ℝ := ((10190417 * 2 ^ 44 / 10000000 : ℕ) : ℝ) / 2 ^ 44

def gridHi : ℝ := (((10190424 * 2 ^ 44 + 9999999) / 10000000 : ℕ) : ℝ) / 2 ^ 44

structure CrossingSigns (M : MatchingRootBounds) : Prop where
  left : r0_of M.a0 < M.beta_fam M.C_circ gridLo
  right : M.beta_fam M.C_circ gridHi < r0_of M.a0

def x₀ (M : MatchingRootBounds) : ℝ := T M + sin (b M)

def k₀ (M : MatchingRootBounds) : ℝ :=
  let v := M.C_circ * cos (T M) - 1
  P_pi2 - b M + sin (b M) - M.C_circ * sin (T M + b M) + 2 * sin (b M) * v

def k₀Slope (M : MatchingRootBounds) : ℝ :=
  let v := M.C_circ * cos (T M) - 1
  kR M (T M) (b M) (odeObj M.C_circ (T M) v (b M))

structure EndpointSigns (M : MatchingRootBounds) : Prop where
  value : k₀ M < 0
  slope : 0 < k₀Slope M

structure CentralSigns {M : MatchingRootBounds} (P : ProfileBounds M) : Prop where
  polynomial : ∀ t ∈ Icc (b M) P_pi2, ∀ φ ∈ Icc 0 π, ∀ u, |u| ≤ sin φ →
    0 < faceE M.C_circ t φ u (D φ u) (Dφ φ u) (Du φ u)
  join : ∀ φ ∈ Icc 0 π, ∀ u, |u| ≤ sin φ → ∀ r ∈ Icc (T M) (F M),
    let h := cos (b M) * cos φ + sin (b M) * u
    P_pi2 - b M - M.C_circ * cos (b M) * sin φ + sin (b M) * D φ u <
      k P r (d M r) - M.C_circ * h * sin (φ + sin (b M) - frozenX M r)

def FrozenCenterTest {M : MatchingRootBounds} (P : ProfileBounds M) (r t m z : ℝ) : Prop :=
  let v := k P m (d M m)
  let p := kR M m (d M m) (midSlope P m)
  ∀ y ∈ uIcc m r, ∀ q, IsMidCurvature P y q → ∀ w ∈ uIcc z t,
    0 < frozenSExpr M.C_circ (frozenX M m) z v p +
      frozenSX P y t q * (frozenX M r - frozenX M m) +
      frozenSTExpr M.C_circ (frozenX M m) w v p * (t - z)

structure FrozenSigns {M : MatchingRootBounds} (P : ProfileBounds M) : Prop where
  fixed : ∀ r ∈ Icc (r₁ M) (F M), ∀ q, IsMidCurvature P r q →
    0 < frozenSTExpr M.C_circ (r + M.a0) (T M) (k P r (T M))
      (kR M r (T M) (midSlope P r)) ∨ 0 < fixedStartSlope P r q
  frozen : ∀ r ∈ Icc (T M) (F M), ∀ t ∈ Icc (d M r) (π - b M),
    let x := frozenX M r
    let v := k P r (d M r)
    let p := kR M r (d M r) (midSlope P r)
    (t - d M r ≤ 4 / 100 ∧ ∀ w ∈ Icc (d M r) t, 0 < frozenSTTExpr M.C_circ x w v p) ∨
      0 < frozenSExpr M.C_circ x t v p ∨
      ∃ m ∈ Icc (T M) (F M), ∃ z, FrozenCenterTest P r t m z

def RightEdgeSign {M : MatchingRootBounds} (P : ProfileBounds M) : Prop :=
  ∀ t ∈ Icc (T M) P_pi2,
    let x := F M + sin (T M)
    let v := k P (F M) (T M)
    let p := kR M (F M) (T M) (midSlope P (F M))
    0 < frozenSExpr M.C_circ x t v p + sin t * cos t * (p - M.C_circ)

def LeftEdgeSign (M : MatchingRootBounds) : Prop :=
  ∀ t ∈ Icc (b M) P_pi2, ∀ φ ∈ Icc 0 π, ∀ u, |u| ≤ sin φ →
    let h := cos t * cos φ + sin t * u
    let θ := φ + sin t - x₀ M
    (-k₀ M - M.C_circ * h * sin θ ≤ P_pi2 - t - M.C_circ * cos t * sin φ + sin t * D φ u) →
    0 ≤ k₀Slope M - M.C_circ * h * cos θ →
    0 < M.C_circ * sin (x₀ M - sin t) - sin t - (P_pi2 - t + k₀ M) * cos t +
      sin t * cos t * M.C_circ * h * cos θ + M.C_circ * (2 * sin (θ / 2) ^ 2) * sin φ

def exitDExpr {M : MatchingRootBounds} (P : ProfileBounds M) (A f r : ℝ) : ℝ :=
  1 - M.C_circ * cos r + 2 * (sin f / sin A) * G P (π - r - (A - f))

def ClampsSign {M : MatchingRootBounds} (P : ProfileBounds M) : Prop :=
  ∀ A ∈ Icc (T M) (F M), ∀ B₁ ∈ Icc (T M) (F M), A ≤ B₁ → π ≤ A + B₁ →
    ∀ f ∈ Ioc 0 (T M), f + sin f = A - sin A →
    ∀ g ∈ Ioc 0 (T M), g + sin g = B₁ - sin B₁ →
    ∃ i ∈ Icc (65 : ℕ) 100,
      let r := (i : ℝ) * T M / 100
      exitDExpr P A f r + exitDExpr P B₁ g r < 0

def CutSign {M : MatchingRootBounds} (P : ProfileBounds M) : Prop :=
  ∀ A ∈ Icc (T M) (F M), ∀ r ∈ Icc (T M) (F M), 88 / 100 ≤ A →
    ∀ f ∈ Ioc 0 (T M), f + sin f = A - sin A →
    T M < π - r - (A - f) → sin f / sin A * G P (π - r - (A - f)) < B P r

def UniqueSign {M : MatchingRootBounds} (P : ProfileBounds M) : Prop :=
  ∀ y ∈ Icc (T M) (F M), ∀ q, IsMidCurvature P y q →
    (y < P.R_zero ∧ 0 < q * sin (y + T M) - midSlope P y * cos (y + T M)) ∨
    ∀ f₀ ∈ Ioc 0 (T M), f₀ + sin f₀ = T M - sin (T M) →
      ∀ f ∈ Icc 0 (T M), sin (y + f) ∈ Icc (0 : ℝ) 1 →
        -M.C_circ * sin f₀ / 2 < q * sin (y + f) - midSlope P y * cos (y + f)

variable {M : MatchingRootBounds} (P : ProfileBounds M)

def stripG (y : ℝ) : ℝ := if y < T M then 0 else G_of M.C_circ P.V_ext y

def stripM (x : ℝ) : ℝ := stripG P x - 1 + M.C_circ * cos x

def exteriorExpr (A s d : ℝ) : ℝ :=
  stripM P (A - sin s) - sincRatio s d * stripG P (π - A - sin d)

def IsStripMSlope (x m : ℝ) : Prop :=
  (x ≤ T M ∧ m = -M.C_circ * sin x) ∨ (x ∈ domExt M.a0 ∧ m = deriv P.V_ext x)

def IsStripGSlope (y g : ℝ) : Prop :=
  (y ≤ T M ∧ g = 0) ∨ (y ∈ domExt M.a0 ∧ g = M.C_circ * sin y + deriv P.V_ext y)

def exteriorDot (A s d m g u v : ℝ) : ℝ :=
  u * exteriorJA s d m g + v * exteriorJS s d m (stripG P (π - A - sin d)) g

def OutsideCenterTest (A s A₀ s₀ l u : ℝ) : Prop :=
  (∀ d₀ ∈ Icc 0 stripCap, d₀ + sin d₀ = s₀ - sin s₀ →
    0 < stripM P (A₀ - sin s₀) - sin d₀ / sin s₀ * stripG P (π - A₀ - sin d₀) + l) ∧
  (∀ a ∈ uIcc A₀ A, ∀ r ∈ uIcc s₀ s, ∀ δ ∈ Icc 0 stripCap,
    δ + sin δ = r - sin r → ∀ m, IsStripMSlope P (a - sin r) m →
    ∀ g, IsStripGSlope P (π - a - sin δ) g →
      exteriorDot P a r δ m g (A - A₀) (s - s₀) ∈ Icc l u)

def OutsideSign : Prop :=
  ∀ A s, stripExterior A s →
    (∀ d ∈ Icc 0 stripCap, d + sin d = s - sin s → 0 < exteriorExpr P A s d) ∨
    (0.01 < s ∧ ∃ A₀ ∈ Ioo (π - 204 / 100) (204 / 100), ∃ s₀ ∈ Ioo 0 stripCap,
      ∃ l u, OutsideCenterTest P A s A₀ s₀ l u)

def TightSign : Prop :=
  ∀ x ∈ Icc 0 P.R_zero, ∀ s ∈ Icc 0 (88 / 100), x + sin s ∉ stripBand →
    ∀ d ∈ Icc 0 stripCap, d + sin d = s - sin s →
      sincRatio s d * G P (π - (x + sin s) - sin d) < B P x

end

end DelaunayDirect.MediumAngles
