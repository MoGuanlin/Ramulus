import DelaunayDirect.MinimalFailure.IncrementVariation
import DelaunayDirect.MinimalFailure.AngleVariation
import DelaunayDirect.MinimalFailure.FaceDifferential

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Variations SuffixPrices AngleVariation Filter
open scoped Topology
noncomputable section

variable {V ε : ℝ} {p : List Bool} {u : Row p} {i : Fin p.length}

theorem SlackEnds.internal {l r : List MoveStep} {w : ℝ} {s t : PhysState}
    (h : SlackEnds (l ++ .face w s t :: r)) (ht : s.t - t.t ≤ |t.φ - s.φ|) :
    l ≠ [] ∧ r ≠ [] := by
  obtain ⟨_, _, _, _, _, _, _, eq, first, last⟩ := h
  constructor
  · rintro rfl
    cases (List.cons.inj eq).1
    exact ht.not_gt first
  · rintro rfl
    rw [← List.cons_append] at eq
    cases (List.cons.inj (List.append_inj_right' eq rfl)).1
    exact ht.not_gt last

namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
  (hi : p[i] = true) (sign : ε = 1 ∨ ε = -1)
  (tight : (base p u).inc i = ε * ((base p u).t i.castSucc - (base p u).t i.succ))
include h hi sign tight

theorem tight_internal : i.castSucc ≠ 0 ∧ i.succ ≠ Fin.last p.length := by
  have ends := h.slack
  rw [split_face u i hi] at ends
  have bound : (base p u).t i.castSucc - (base p u).t i.succ ≤ |(base p u).inc i| := by
    rw [tight, abs_mul, (abs_eq zero_le_one).mpr sign, one_mul]
    exact le_abs_self _
  obtain ⟨left, right⟩ := ends.internal bound
  constructor
  · intro e
    exact left (List.take_eq_nil_iff.mpr (.inl (congrArg Fin.val e)))
  · intro e
    have len : (moves p u).length = p.length := by
      simpa using congrArg List.length (moves_pattern p u)
    exact right (List.drop_eq_nil_iff.mpr (len.trans (congrArg Fin.val e).symm).le)

theorem tight_interior :
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    s.IsInterior ∧ r.IsInterior ∧ r.t < s.t := by
  obtain ⟨left, right⟩ := h.tight_internal hi sign tight
  have hm := (step_at h.path i).1
  rw [hi, step] at hm
  exact ⟨h.interior_at _ left i.castSucc_ne_last, h.interior_at _ i.succ_ne_zero right,
    h.face_strict hm⟩

end ProjectedMaximum

namespace AngleVariation.Curve

variable (c : Curve u i)

def residual (t : ℝ) : ℝ :=
  c.q t + (base p u).ratio i.succ * sin (c.B t) - (base p u).ratio i.castSucc * sin (c.A t)

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hi : p[i] = true)
include h hi

theorem residual_zero :
    c.residual 0 = (decode (u i.succ)).2.alpha - (decode (u i.castSucc)).2.alpha := by
  have eq := raw_residual (base p u) u hi
  rw [h.raw_base] at eq
  rw [residual, c.A0, c.B0, c.q0, eq]

theorem gain_zero :
    c.gain 0 = faceGain (decode (u i.castSucc)).2 (decode (u i.succ)).2 := by
  change c.A 0 - c.B 0 - |c.residual 0| = _
  rw [c.residual_zero h hi, c.A0, c.B0]
  rfl

variable (sign : ε = 1 ∨ ε = -1)
  (tight : (base p u).inc i = ε * ((base p u).t i.castSucc - (base p u).t i.succ))
  (hne : (decode (u i.succ)).2.alpha ≠ (decode (u i.castSucc)).2.alpha)
include sign tight hne

theorem residual_sign : ∀ᶠ t in 𝓝 0, 0 < ε * c.residual t := by
  have hm := (step_at h.path i).1
  rw [hi, step] at hm
  have hc : ContinuousAt (fun t => ε * c.residual t) 0 :=
    continuousAt_const.mul ((c.hq.continuousAt.add
      (continuousAt_const.mul c.hB.sin.continuousAt)).sub
      (continuousAt_const.mul c.hA.sin.continuousAt))
  apply hc.tendsto.eventually_const_lt
  rw [c.residual_zero h hi]
  exact h.tight_sign hm sign tight hne

theorem tight_gain (active : ∀ t, c.q t = ε * (c.A t - c.B t)) :
    c.gain =ᶠ[𝓝 0] fun t => ε * ((base p u).ratio i.castSucc * sin (c.A t) -
      (base p u).ratio i.succ * sin (c.B t)) := by
  filter_upwards [c.residual_sign h hi sign tight hne] with t ht
  have habs : |c.residual t| = ε * c.residual t := by
    simpa only [abs_mul, (abs_eq zero_le_one).mpr sign, one_mul] using abs_of_pos ht
  change c.A t - c.B t - |c.residual t| = _
  rw [habs, residual, active]
  rcases sign with rfl | rfl <;> ring

theorem tight_gain_deriv (active : ∀ t, c.q t = ε * (c.A t - c.B t)) :
    HasDerivAt c.gain (ε * ((base p u).ratio i.castSucc * (cos (c.A 0) * c.dA) -
      (base p u).ratio i.succ * (cos (c.B 0) * c.dB))) 0 :=
  (((c.hA.sin.const_mul _).fun_sub (c.hB.sin.const_mul _)).const_mul ε).congr_of_eventuallyEq
    (c.tight_gain h hi sign tight hne active)

end AngleVariation.Curve

namespace TightGuard

def line (tight : (base p u).inc i = ε * ((base p u).t i.castSucc - (base p u).t i.succ))
    (a b : ℝ) : Curve u i where
  A t := (base p u).t i.castSucc + t * a
  B t := (base p u).t i.succ + t * b
  q t := ε * (((base p u).t i.castSucc + t * a) - ((base p u).t i.succ + t * b))
  dA := a
  dB := b
  dq := ε * (a - b)
  A0 := by simp
  B0 := by simp
  q0 := by simpa using tight.symm
  hA := (hasDerivAt_mul_const a).const_add _
  hB := (hasDerivAt_mul_const b).const_add _
  hq := (((hasDerivAt_mul_const a).const_add _).fun_sub
    ((hasDerivAt_mul_const b).const_add _)).const_mul ε

theorem line_admissible (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    (hi : p[i] = true) (sign : ε = 1 ∨ ε = -1)
    (tight : (base p u).inc i = ε * ((base p u).t i.castSucc - (base p u).t i.succ))
    (a b : ℝ) : ∀ᶠ t in 𝓝 0, (line tight a b).admissible t := by
  let c := line tight a b
  obtain ⟨left, right⟩ := h.tight_internal hi sign tight
  have pos : 0 < c.A 0 - c.B 0 := by
    rw [c.A0, c.B0]
    exact sub_pos.mpr (h.tight_interior hi sign tight).2.2
  filter_upwards [(c.hA.fun_sub c.hB).continuousAt.tendsto.eventually_const_lt pos] with t ht
  refine ⟨fun e => (left e).elim, fun e => (right e).elim, ?_⟩
  change |ε * (c.A t - c.B t)| ≤ c.A t - c.B t
  rw [abs_mul, (abs_eq zero_le_one).mpr sign, one_mul, abs_of_pos ht]

structure Equations (A B U W Q R L : ℝ) : Prop where
  incoming : U * cos A - Q * sin A - L = 0
  outgoing : W * cos B + R * sin B + L = 0
  price : U * sin A + Q * cos A + W * sin B - R * cos B = 0

theorem Equations.eliminate {A B U W Q R L : ℝ} (h : Equations A B U W Q R L) :
    Q * cos B - R * cos A + L * (sin A * cos B - cos A * sin B) = 0 := by
  linear_combination
    cos A * cos B * h.price - sin A * cos B * h.incoming - cos A * sin B * h.outgoing -
      Q * cos B * sin_sq_add_cos_sq A + R * cos A * sin_sq_add_cos_sq B

end TightGuard

namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
  (hi : p[i] = true) (sign : ε = 1 ∨ ε = -1)
  (tight : (base p u).inc i = ε * ((base p u).t i.castSucc - (base p u).t i.succ))
  (hne : (decode (u i.succ)).2.alpha ≠ (decode (u i.castSucc)).2.alpha)
include h hV hi sign tight hne

theorem tight_equations :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    let v := base p u
    let P := atCut V δ p u i.castSucc
    let K := atCut V δ p u i.succ
    TightGuard.Equations s.t r.t (ε * v.ratio i.castSucc - P) (K - ε * v.ratio i.succ)
      (Q V δ s.φ) (Q V δ r.φ) (ε * (V * s.h)) := by
  intro δ s r v P K
  have stationary (a b : ℝ) :
      ((ε * v.ratio i.castSucc - P) * cos s.t - Q V δ s.φ * sin s.t - ε * (V * s.h)) * a +
      ((K - ε * v.ratio i.succ) * cos r.t + Q V δ r.φ * sin r.t + ε * (V * s.h)) * b = 0 := by
    let c := TightGuard.line tight a b
    have hd := c.tight_gain_deriv h hi sign tight hne (fun _ => rfl)
    have hm := h.face_stationary hV hi c hd (TightGuard.line_admissible h hi sign tight a b)
    simp only [Curve.differential, Curve.explicitPart, c.A0, c.B0] at hm
    dsimp only [c, TightGuard.line, v, s, r, P, K, δ, decode, base] at hm ⊢
    linear_combination hm
  refine ⟨by simpa using stationary 1 0, by simpa using stationary 0 1, ?_⟩
  let c := TightGuard.line tight 1 0
  have gain := (c.tight_gain h hi sign tight hne (fun _ => rfl)).eq_of_nhds
  rw [c.gain_zero h hi, c.A0, c.B0] at gain
  have hp := h.face_price_at hV i hi
  simp only [gain] at hp
  dsimp only [v, s, r, P, K, δ, decode, base] at hp ⊢
  linear_combination -hp

theorem tight_identity :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    Q V δ s.φ * cos r.t - Q V δ r.φ * cos s.t +
      ε * (V * s.h) * (sin s.t * cos r.t - cos s.t * sin r.t) = 0 :=
  (h.tight_equations hV hi sign tight hne).eliminate

end ProjectedMaximum

end
end DelaunayDirect.MinimalFailure
