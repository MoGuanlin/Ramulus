import DelaunayDirect.SaturatedTrials.GuardCoordinates

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real Filter Topology FaceData

noncomputable section

variable {m : ℕ}

namespace Pattern

def affineVector (P : Pattern m) (b : Fin (m + 2) → ℝ) (ξ : ℝ) :=
  vectorSum P.coeff (fun i => P.φ i + ξ * b i)

def affineX (P : Pattern m) (b : Fin (m + 2) → ℝ) (ξ : ℝ) :=
  √((P.affineVector b ξ).1 ^ 2 + (P.affineVector b ξ).2 ^ 2)

theorem Feasible.affineVector_zero {P : Pattern m} (h : P.Feasible) (b : Fin (m + 2) → ℝ) :
    P.affineVector b 0 = (P.X, 0) := by
  simpa only [affineVector, zero_mul, add_zero] using h.vector_eq

theorem Strict.affineX_zero {P : Pattern m} (h : P.Strict) (b : Fin (m + 2) → ℝ) :
    P.affineX b 0 = P.X := by
  rw [affineX, h.affineVector_zero]
  simp [sqrt_sq h.X_pos.le]

end Pattern

namespace SlackVariation

variable {P : Pattern m} (j : P.FreeTrial)

def δ (i : Fin (m + 2)) : ℝ := if i = j.val.castSucc.succ then 1 else 0

def ratio (ξ : ℝ) (i : Fin (m + 2)) := P.z i + ξ * δ j i

def turnRate (f : Fin (m + 1)) :=
  δ j f.castSucc * sin (P.A f) - δ j f.succ * sin (P.B f)

def curve (ξ : ℝ) : Variables m :=
  (P.coords.1, P.coords.2.1, fun f => P.p f + ξ * turnRate j f, P.φ 0)

theorem ratio_zero : ratio j 0 = P.z := by ext i; simp [ratio]

theorem ratio_trial (ξ : ℝ) :
    ratio j ξ j.val.castSucc.succ = P.z j.val.castSucc.succ + ξ := by
  simp [ratio, δ]

theorem ratio_other (ξ : ℝ) {i : Fin (m + 2)} (hi : i ≠ j.val.castSucc.succ) :
    ratio j ξ i = P.z i := by simp [ratio, δ, hi]

theorem turnRate_left : turnRate j j.val.castSucc = -sin (P.B j.val.castSucc) := by
  simp [turnRate, δ, Fin.castSucc_lt_succ.ne]

theorem turnRate_right : turnRate j j.val.succ = sin (P.A j.val.succ) := by
  simp [turnRate, δ, Fin.castSucc_lt_succ.ne']

theorem turnRate_other {f : Fin (m + 1)} (hl : f ≠ j.val.castSucc) (hr : f ≠ j.val.succ) :
    turnRate j f = 0 := by
  have ha : f.castSucc ≠ j.val.castSucc.succ := by
    rw [← Fin.castSucc_succ]
    exact (Fin.castSucc_injective _).ne hr
  simp [turnRate, δ, ha, hl]

theorem curve_p (ξ : ℝ) (f : Fin (m + 1)) :
    (curve j ξ).p f = P.p f + ξ * turnRate j f := rfl

theorem initialDir (ξ : ℝ) : (curve j ξ).initialDir = P.φ 0 := rfl

theorem curve_zero : curve j 0 = P.coords := by simp [curve, Pattern.coords]

theorem pattern_zero (hp : P.Strict) :
    (curve j 0).pattern (P 0).w (ratio j 0) = P := by
  rw [curve_zero, ratio_zero, hp.coords_pattern]

theorem tendsto_curve : Tendsto (curve j) (𝓝 0) (𝓝 P.coords) := by
  rw [← curve_zero j]
  have hc : Continuous (curve j) := by unfold curve; fun_prop
  exact hc.tendsto 0

theorem curve_A (hp : P.Feasible) (ξ : ℝ) : (curve j ξ).A = P.A := hp.coords_A

theorem curve_B (hp : P.Feasible) (ξ : ℝ) : (curve j ξ).B = P.B := hp.coords_B

theorem residual_zero (hp : P.Strict) (ξ : ℝ) (f : Fin (m + 1)) :
    faceResidual (curve j ξ).A (curve j ξ).B (curve j ξ).p (ratio j ξ) f = 0 := by
  rw [curve_A j hp.toFeasible, curve_B j hp.toFeasible, faceResidual, curve_p, turnRate,
    ratio, ratio]
  have hd := hp.residual_zero f
  unfold faceResidual at hd
  linear_combination hd

theorem cost_zero (hp : P.Strict) (ξ : ℝ) :
    (curve j ξ).cost (P 0).w (ratio j ξ) = 0 := by
  simp [Variables.cost, residual_zero j hp]

theorem weight (hp : P.Strict) (ξ : ℝ) :
    (curve j ξ).weight (P 0).w = fun f => (P f).w := hp.coords_weight

theorem coeff (hp : P.Strict) (ξ : ℝ) :
    (curve j ξ).coeff (P 0).w = P.coeff := hp.coords_coeff

theorem D (hp : P.Strict) (ξ : ℝ) : (curve j ξ).D (P 0).w = P.D := hp.coords_D

def velocity : Fin (m + 2) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) 0 (fun f b => b + turnRate j f)

theorem velocity_zero : velocity j 0 = 0 := by simp [velocity]

theorem velocity_succ (f : Fin (m + 1)) :
    velocity j f.succ = velocity j f.castSucc + turnRate j f :=
  Fin.induction_succ ..

theorem dir (hp : P.Feasible) (ξ : ℝ) :
    (curve j ξ).dir = fun i => P.φ i + ξ * velocity j i := by
  apply Variables.dir_eq
  · rw [velocity_zero, mul_zero, add_zero, initialDir]
  · intro f
    rw [velocity_succ, curve_p]
    linear_combination hp.turn f

theorem velocity_before (i : Fin (m + 2)) (hi : i ≤ j.val.castSucc.castSucc) :
    velocity j i = 0 := by
  induction i using Fin.induction with
  | zero => exact velocity_zero j
  | succ f ih =>
    have hf := Fin.succ_le_castSucc_iff.mp hi
    rw [velocity_succ, turnRate_other j hf.ne (hf.trans Fin.castSucc_lt_succ).ne, add_zero]
    exact ih (Fin.castSucc_lt_succ.le.trans hi)

theorem velocity_trial :
    velocity j j.val.castSucc.succ = -sin (P.B j.val.castSucc) := by
  rw [velocity_succ, velocity_before j _ le_rfl, turnRate_left, zero_add]

theorem velocity_lt (hp : P.Strict) :
    velocity j j.val.castSucc.succ < velocity j j.val.castSucc.castSucc := by
  rw [velocity_trial, velocity_before j _ le_rfl]
  exact neg_neg_of_pos (hp.trial_sines j.val).1

theorem vector (hp : P.Strict) (ξ : ℝ) :
    (curve j ξ).vector (P 0).w = P.affineVector (velocity j) ξ := by
  rw [Variables.vector, coeff j hp, dir j hp.toFeasible]
  rfl

theorem X (hp : P.Strict) (ξ : ℝ) :
    (curve j ξ).X (P 0).w = P.affineX (velocity j) ξ := by
  rw [Variables.X, vector j hp]
  rfl

theorem eventually_labels (hp : P.Strict) :
    ∀ᶠ ξ in 𝓝 0, LabelBounds (ratio j ξ) := by
  have hz : ∀ᶠ ξ : ℝ in 𝓝 0, |P.z j.val.castSucc.succ + ξ| < 1 := by
    apply (continuous_const.add continuous_id').abs.continuousAt.eventually_lt continuousAt_const
    change |P.z j.val.castSucc.succ + 0| < 1
    rw [add_zero]
    exact j.property
  filter_upwards [hz] with ξ hξ
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [ratio_other j ξ (Fin.succ_ne_zero _).symm, P.z_zero]
  · rw [ratio_other j ξ, P.z_last]
    rw [← Fin.castSucc_succ]
    exact (Fin.castSucc_ne_last _).symm
  · by_cases hk : k = j.val
    · rw [hk, ratio_trial]
      exact hξ.le
    · rw [ratio_other j ξ (by simpa using hk)]
      exact hp.z_bound _

theorem eventually_guards (hp : P.Strict)
    (hl : ¬P.Tight j.val.castSucc) (hr : ¬P.Tight j.val.succ) :
    ∀ᶠ ξ in 𝓝 0, (curve j ξ).Guards := by
  unfold Variables.Guards
  refine eventually_all.mpr fun f => ?_
  simp only [curve_A j hp.toFeasible, curve_B j hp.toFeasible, curve_p]
  by_cases ht : P.Tight f
  · have h₀ := turnRate_other j (f := f) (fun e => hl (e ▸ ht)) (fun e => hr (e ▸ ht))
    exact Eventually.of_forall fun ξ => by rw [h₀, mul_zero, add_zero, ht]
  · have hg : ∀ᶠ ξ : ℝ in 𝓝 0, |P.p f + ξ * turnRate j f| < P.A f - P.B f := by
      apply (continuous_const.add (continuous_id'.mul continuous_const)).abs.continuousAt.eventually_lt
        continuousAt_const
      change |P.p f + 0 * turnRate j f| < P.A f - P.B f
      rw [zero_mul, add_zero]
      exact lt_of_le_of_ne (hp.faces f).guard ht
    exact hg.mono fun _ h => h.le

theorem eventually_physical (hp : P.Strict)
    (hl : ¬P.Tight j.val.castSucc) (hr : ¬P.Tight j.val.succ) :
    ∀ᶠ ξ in 𝓝 0,
      let Q := (curve j ξ).pattern (P 0).w (ratio j ξ)
      ∃ U : PhysWord, Q.moves = U.moves ∧ faceCount U.moves = m + 1 ∧
        (∀ f, (Q f).dst.alpha = (Q f).src.alpha) ∧ U.X_denom = P.affineX (velocity j) ξ := by
  filter_upwards [(tendsto_curve j).eventually hp.eventually_physical,
    eventually_guards j hp hl hr, eventually_labels j hp] with ξ hw hg hz
  intro Q
  obtain ⟨U, hm, hx, hn⟩ := hw hg _ hz
  refine ⟨U, hm, hn, fun f => ?_, hx.trans (X j hp ξ)⟩
  rw [← sub_eq_zero, ← Q.residual_eq (ratio j ξ) f rfl rfl]
  dsimp only [Q]
  rw [Variables.pattern_p]
  exact residual_zero j hp ξ f

end SlackVariation

open SlackVariation in
theorem Attainment.slack_local_max {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {W : PhysWord}
    (h : Attainment V k v P W) (j : P.FreeTrial)
    (hl : ¬P.Tight j.val.castSucc) (hr : ¬P.Tight j.val.succ) :
    IsLocalMax (fun ξ => P.D - v * P.affineX (velocity j) ξ) 0 := by
  filter_upwards [(tendsto_curve j).eventually h.eventually_comparison,
    eventually_guards j h.strict hl hr, eventually_labels j h.strict] with ξ hc hg hz
  have he := hc hg _ hz
  rw [cost_zero j h.strict, sub_zero, Variables.smoothPart, D j h.strict, X j h.strict] at he
  rw [h.strict.affineX_zero, sub_eq_zero.mpr h.total]
  exact he

end

end DelaunayDirect.SaturatedTrials
