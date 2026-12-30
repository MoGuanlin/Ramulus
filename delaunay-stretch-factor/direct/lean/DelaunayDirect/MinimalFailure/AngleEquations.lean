import DelaunayDirect.MinimalFailure.SlackHeight
import DelaunayDirect.MinimalFailure.SaturatedTrial

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Variations SuffixPrices AngleVariation Filter
open JumpPropagation (decrease)
open scoped Topology
noncomputable section

variable {V : ℝ} {p : List Bool} {u : Row p} {i : Fin p.length}

namespace AngleEquations

def F (V δ P : ℝ) (s : PhysState) : ℝ :=
  1 - Q V δ s.φ * sin s.t - (P + z s * (V * s.h)) * cos s.t

def JB (V δ K : ℝ) (s r : PhysState) : ℝ :=
  -1 + Q V δ r.φ * sin r.t + (K + z r * (V * s.h)) * cos r.t

def G (V δ P : ℝ) (s r : PhysState) : ℝ :=
  -sin r.t + Q V δ r.φ +
    (sin s.t * P - (s.t - r.t) - Q V δ s.φ * cos s.t) * cos r.t +
    z r * (V * s.h) * cos r.t * sin r.t

theorem sin_mul_JB {δ P K : ℝ} {s r : PhysState}
    (hp : sin r.t * K = sin s.t * P - (s.t - r.t) - Q V δ s.φ * cos s.t +
      Q V δ r.φ * cos r.t) :
    sin r.t * JB V δ K s r = G V δ P s r := by
  unfold JB G
  linear_combination cos r.t * hp + Q V δ r.φ * sin_sq_add_cos_sq r.t

structure Motion (x : ℝ) where
  val : ℝ → ℝ
  speed : ℝ
  at_zero : val 0 = x
  hasDeriv : HasDerivAt val speed 0

def Motion.line {x : ℝ} (v : ℝ) : Motion x where
  val t := x + t * v
  speed := v
  at_zero := by simp
  hasDeriv := (hasDerivAt_mul_const v).const_add _

end AngleEquations
open AngleEquations

namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
  (hi : p[i] = true)

section

variable (A : Motion ((base p u).t i.castSucc)) (B : Motion ((base p u).t i.succ))

def angleCurve : Curve u i where
  A := A.val
  B := B.val
  q t := (base p u).ratio i.castSucc * sin (A.val t) - (base p u).ratio i.succ * sin (B.val t)
  dA := A.speed
  dB := B.speed
  dq := (base p u).ratio i.castSucc * (cos (A.val 0) * A.speed) -
    (base p u).ratio i.succ * (cos (B.val 0) * B.speed)
  A0 := A.at_zero
  B0 := B.at_zero
  q0 := by rw [A.at_zero, B.at_zero]; exact (h.face_increment_at hV hi).symm
  hA := A.hasDeriv
  hB := B.hasDeriv
  hq := (A.hasDeriv.sin.const_mul _).fun_sub (B.hasDeriv.sin.const_mul _)

include h hV hi

theorem angle_gain (t : ℝ) :
    (h.angleCurve hV hi A B).gain t = A.val t - B.val t := by
  simp only [Curve.gain, angleCurve, sub_add_cancel, sub_self, abs_zero, sub_zero]

theorem angle_gain_deriv :
    HasDerivAt (h.angleCurve hV hi A B).gain (A.speed - B.speed) 0 := by
  rw [funext (h.angle_gain hV hi A B)]
  exact A.hasDeriv.fun_sub B.hasDeriv

theorem angle_differential (δ : ℝ) :
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    (h.angleCurve hV hi A B).differential V δ (A.speed - B.speed) =
      F V δ (atCut V δ p u i.castSucc) s * A.speed +
      JB V δ (atCut V δ p u i.succ) s r * B.speed := by
  intro s r
  simp only [Curve.differential, Curve.explicitPart, angleCurve, A.at_zero, B.at_zero]
  dsimp only [F, JB, s, r, decode, base]
  ring

theorem angle_stationary (ok : ∀ᶠ t in 𝓝 0, (h.angleCurve hV hi A B).admissible t) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    F V δ (atCut V δ p u i.castSucc) s * A.speed +
      JB V δ (atCut V δ p u i.succ) s r * B.speed = 0 := by
  intro δ s r
  exact (h.angle_differential hV hi A B δ).symm.trans
    (h.face_stationary hV hi _ (h.angle_gain_deriv hV hi A B) ok)

end

include h hV hi

theorem face_price_fifteen :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    sin r.t * atCut V δ p u i.succ =
      sin s.t * atCut V δ p u i.castSucc - (s.t - r.t) - Q V δ s.φ * cos s.t +
        Q V δ r.φ * cos r.t := by
  intro δ s r
  have hp := h.face_price_at hV i hi
  simp only [faceGain, h.face_alpha_at hV hi, sub_self, abs_zero, sub_zero] at hp
  dsimp only [δ, s, r]
  linear_combination -hp

theorem sin_mul_JB_at :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    sin r.t * JB V δ (atCut V δ p u i.succ) s r = G V δ (atCut V δ p u i.castSucc) s r :=
  sin_mul_JB (h.face_price_fifteen hV hi)

variable (hs : |(base p u).inc i| < decrease u i)
include hs

theorem slack_line_admissible {a b : ℝ} (ha : i.castSucc = 0 → a = 0)
    (hb : i.succ = Fin.last p.length → b = 0) :
    ∀ᶠ t in 𝓝 0, (h.angleCurve hV hi (.line a) (.line b)).admissible t := by
  let c := h.angleCurve hV hi (.line a) (.line b)
  have lt : |c.q 0| < c.A 0 - c.B 0 := by
    rw [c.q0, c.A0, c.B0]
    exact hs
  filter_upwards [c.hq.continuousAt.abs.eventually_lt (c.hA.fun_sub c.hB).continuousAt lt]
    with t ht
  refine ⟨fun e => ?_, fun e => ?_, ht.le⟩
  · change (base p u).t i.castSucc + t * a = π
    rw [ha e, mul_zero, add_zero, e, h.base_allowed.entry]
  · change (base p u).t i.succ + t * b = 0
    rw [hb e, mul_zero, add_zero, e, h.base_allowed.exit]

theorem slack_partials :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    (i.castSucc ≠ 0 → F V δ (atCut V δ p u i.castSucc) s = 0) ∧
    (i.succ ≠ Fin.last p.length → JB V δ (atCut V δ p u i.succ) s r = 0) := by
  constructor
  · intro left
    have ok := h.slack_line_admissible hV hi hs (a := 1) (b := 0)
      (fun e => (left e).elim) (fun _ => rfl)
    simpa only [Motion.line, mul_one, mul_zero, add_zero] using
      h.angle_stationary hV hi (.line 1) (.line 0) ok
  · intro right
    have ok := h.slack_line_admissible hV hi hs (a := 0) (b := 1)
      (fun _ => rfl) (fun e => (right e).elim)
    simpa only [Motion.line, mul_one, mul_zero, zero_add] using
      h.angle_stationary hV hi (.line 0) (.line 1) ok

theorem slack_angle_equations :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    let P := atCut V δ p u i.castSucc
    |V * s.h| < 1 ∧ (i.castSucc ≠ 0 → F V δ P s = 0) ∧
      (i.succ ≠ Fin.last p.length → G V δ P s r = 0) := by
  obtain ⟨left, right⟩ := h.slack_partials hV hi hs
  refine ⟨h.slack_height_at hV hi hs, left, fun e => ?_⟩
  rw [← h.sin_mul_JB_at hV hi, right e, mul_zero]

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
