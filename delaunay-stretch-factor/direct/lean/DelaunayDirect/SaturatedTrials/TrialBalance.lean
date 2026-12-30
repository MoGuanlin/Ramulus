import DelaunayDirect.SaturatedTrials.TrialVector
import DelaunayDirect.SaturatedTrials.NormDerivatives

namespace DelaunayDirect.SaturatedTrials.Pattern.FreeTrial

open Real Filter Topology
open scoped ContDiff

noncomputable section

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial)

def H' (v x : ℝ) := -t.ν v * sin x + t.β v * cos x

theorem hasDerivAt_H (v x : ℝ) : HasDerivAt (t.H v) (t.H' v x) x := by
  refine (((hasDerivAt_cos x).const_mul (t.ν v)).fun_add
    ((hasDerivAt_sin x).const_mul (t.β v))).congr_deriv ?_
  rw [H', mul_neg, neg_mul]

theorem eventually_smooth_vector (hp : P.Strict) (v : ℝ) :
    ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (t.Ustar v) ξ ∧ ContDiffAt ℝ ∞ (t.Vstar v) ξ := by
  rw [funext (t.Ustar_eq hp v), funext (t.Vstar_eq hp v)]
  filter_upwards [t.eventually_variation hp] with ξ h
  have hi := t.smooth_Δi.contDiffAt (x := ξ)
  have hjump := t.smooth_iHat.contDiffAt.cos.sub (h.smooth_rHat.mul h.smooth_jHat.cos)
  have hr := h.smooth_rHat.div_const t.r
  have hq := h.smooth_Δq
  constructor
  · exact (((contDiffAt_const.mul hi.cos).sub (contDiffAt_const.mul hi.sin)).add
      (contDiffAt_const.mul hjump)).add
        (hr.mul ((contDiffAt_const.mul hq.cos).add (contDiffAt_const.mul hq.sin)))
  · exact (((contDiffAt_const.mul hi.cos).sub (contDiffAt_const.mul hi.sin)).add
      (contDiffAt_const.mul hjump)).add
        (hr.mul ((contDiffAt_const.mul hq.cos).sub (contDiffAt_const.mul hq.sin)))

theorem hasDerivAt_Vstar_split (hp : P.Strict) (v : ℝ) :
    HasDerivAt (t.Vstar v)
      (-t.𝒜 v * t.bi - t.ℬ v * t.bq + t.ν v * (-sin t.i * t.bi + t.r * sin t.j * t.bj) +
        deriv t.rHat 0 * (t.H v t.j - t.ν v * cos t.j)) 0 := by
  have hi := t.hasDerivAt_Δi
  have hq := t.hasDerivAt_Δq hp
  have hr := (t.hasDerivAt_rHat hp).differentiableAt.hasDerivAt
  have hl := (hi.cos.const_mul (-t.H v t.i)).fun_sub (hi.sin.const_mul (t.𝒜 v))
  have hm := (t.hasDerivAt_iHat.cos.fun_sub
    (hr.fun_mul (t.hasDerivAt_jHat hp).cos)).const_mul (t.ν v)
  have hs := (hr.div_const t.r).fun_mul
    ((hq.cos.const_mul (t.r * t.H v t.j)).fun_sub (hq.sin.const_mul (t.ℬ v)))
  rw [funext (t.Vstar_eq hp v)]
  refine ((hl.fun_add hm).fun_add hs).congr_deriv ?_
  have hne := (t.r_pos hp).ne'
  simp only [t.Δi_zero, t.Δq_zero hp, t.iHat_zero, t.jHat_zero hp, t.rHat_zero hp,
    sin_zero, cos_zero, neg_zero, mul_zero, zero_mul, mul_one, one_mul, sub_zero, div_self hne]
  rw [← mul_assoc (_ / t.r) t.r, div_mul_cancel₀ _ hne]
  ring

theorem rHat_rate_mul_sin (hp : P.Strict) :
    deriv t.rHat 0 * sin t.j = cos t.i * t.bi - t.r * cos t.j * t.bj := by
  obtain ⟨hi, hj⟩ := t.sines hp
  rw [(t.hasDerivAt_rHat hp).deriv]
  calc
    _ = (t.r * sin t.j) * cot t.i * t.bi - t.r * (cot t.j * sin t.j) * t.bj := by ring
    _ = _ := by
      rw [t.r_mul_sin hp, mul_comm (sin t.i), cot_eq_cos_div_sin, cot_eq_cos_div_sin,
        div_mul_cancel₀ _ hi.ne', div_mul_cancel₀ _ hj.ne']

theorem hasDerivAt_Vstar (hp : P.Strict) (v : ℝ) :
    HasDerivAt (t.Vstar v)
      (t.H' v t.i * t.bi - t.r * t.H' v t.j * t.bj - t.𝒜 v * t.bi - t.ℬ v * t.bq) 0 := by
  refine (t.hasDerivAt_Vstar_split hp v).congr_deriv ?_
  unfold H H'
  linear_combination t.β v * t.rHat_rate_mul_sin hp

theorem norm_eq (hp : P.Strict) {v : ℝ} (hv : 0 < v) (ξ : ℝ) :
    √(t.Ustar v ξ ^ 2 + t.Vstar v ξ ^ 2) =
      v / t.leftWeight * (t.curve ξ).X (P 0).w := by
  rw [Ustar, Vstar, Variables.X, mul_pow, mul_pow, ← mul_add, sqrt_mul (sq_nonneg _),
    sqrt_sq (div_pos hv (t.leftWeight_pos hp)).le]

theorem eventually_smooth_norm (hp : P.Strict) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun s => v / t.leftWeight * (t.curve s).X (P 0).w) ξ := by
  rw [← funext (t.norm_eq hp hv)]
  have hs := t.eventually_smooth_vector hp v
  have hpos : ∀ᶠ ξ in 𝓝 0, 0 < t.Ustar v ξ := by
    apply continuousAt_const.eventually_lt hs.self_of_nhds.1.continuousAt
    rw [t.Ustar_zero hp]
    exact t.W_pos hp hv
  filter_upwards [hs, hpos] with ξ h hu
  exact ((h.1.pow 2).add (h.2.pow 2)).sqrt
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg _)).ne'

theorem norm_derivatives (hp : P.Strict) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun ξ => v / t.leftWeight * (t.curve ξ).X (P 0).w) (deriv (t.Ustar v) 0) 0 ∧
    HasDerivAt (deriv fun ξ => v / t.leftWeight * (t.curve ξ).X (P 0).w)
      (deriv (deriv (t.Ustar v)) 0 + deriv (t.Vstar v) 0 ^ 2 / t.W v) 0 := by
  have hs := t.eventually_smooth_vector hp v
  have hu := hs.mono fun _ h => (h.1.differentiableAt (by simp)).hasDerivAt
  have hc := hs.mono fun _ h => (h.2.differentiableAt (by simp)).hasDerivAt
  have hpos : 0 < t.Ustar v 0 := by
    rw [t.Ustar_zero hp]
    exact t.W_pos hp hv
  have hd := balanced_norm_derivatives hu hc
    ((hs.self_of_nhds.1.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt
    ((hs.self_of_nhds.2.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt
    hpos (t.Vstar_zero hp v)
  rw [funext (t.norm_eq hp hv), t.Ustar_zero hp] at hd
  exact hd

def balanceCorrection (v ξ : ℝ) :=
  v / t.leftWeight * (t.curve ξ).X (P 0).w - t.Ustar v ξ

theorem balanceCorrection_zero (hp : P.Strict) (v : ℝ) : t.balanceCorrection v 0 = 0 := by
  rw [balanceCorrection, t.curve_zero hp, hp.coords_X, t.Ustar_zero hp, W,
    div_mul_eq_mul_div, sub_self]

theorem eventually_smooth_balanceCorrection (hp : P.Strict) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (t.balanceCorrection v) ξ := by
  filter_upwards [t.eventually_smooth_norm hp hv, t.eventually_smooth_vector hp v] with ξ hn h
  exact hn.sub h.1

theorem normalizedObjective_eq (v ξ : ℝ) :
    t.normalizedObjective v ξ =
      ((t.curve ξ).D (P 0).w / t.leftWeight - t.Ustar v ξ) - t.balanceCorrection v ξ := by
  rw [normalizedObjective, Variables.smoothPart, balanceCorrection, sub_div, div_mul_eq_mul_div]
  ring

theorem balanceCorrection_derivatives (hp : P.Strict) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (t.balanceCorrection v) 0 0 ∧
    HasDerivAt (deriv (t.balanceCorrection v))
      ((t.H' v t.i * t.bi - t.r * t.H' v t.j * t.bj - t.𝒜 v * t.bi - t.ℬ v * t.bq) ^ 2 /
        t.W v) 0 := by
  obtain ⟨hx, hx'⟩ := t.norm_derivatives hp hv
  have hs := t.eventually_smooth_vector hp v
  have hu := hs.self_of_nhds.1
  have hu' := (hu.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)
  refine ⟨(hx.fun_sub (hu.differentiableAt (by simp)).hasDerivAt).congr_deriv (sub_self _), ?_⟩
  refine ((hx'.fun_sub hu'.hasDerivAt).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [t.eventually_smooth_norm hp hv, hs] with ξ hn h
    exact deriv_fun_sub (hn.differentiableAt (by simp)) (h.1.differentiableAt (by simp))
  · rw [add_sub_cancel_left, (t.hasDerivAt_Vstar hp v).deriv]

end

end DelaunayDirect.SaturatedTrials.Pattern.FreeTrial
