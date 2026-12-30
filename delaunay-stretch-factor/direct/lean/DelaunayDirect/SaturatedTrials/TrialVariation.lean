import DelaunayDirect.SaturatedTrials.TrialData
import DelaunayDirect.SaturatedTrials.GuardInverse

namespace DelaunayDirect.SaturatedTrials.Pattern.FreeTrial

open Real Filter Topology GuardInverse
open scoped ContDiff

noncomputable section

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial)

def τ := P.ε t.right
def Δi (ξ : ℝ) := if P.Tight t.right then ξ else 0
def iHat (ξ : ℝ) := t.i + t.Δi ξ
def zHat (ξ : ℝ) := (t.z * sin t.i + t.Δi ξ) / sin (t.iHat ξ)

def rightParams (ξ : ℝ) := (t.τ * t.zHat ξ, value (t.τ * t.z) t.j)

def Δj (ξ : ℝ) :=
  if P.Tight t.right then solve t.j (t.rightParams ξ) - t.j else ξ

def jHat (ξ : ℝ) := t.j + t.Δj ξ
def rHat (ξ : ℝ) := sin (t.iHat ξ) / sin (t.jHat ξ)
def Δq (ξ : ℝ) := t.zHat ξ * sin (t.jHat ξ) - t.z * sin t.j

theorem abs_τ : |t.τ| = 1 := P.abs_ε t.right

theorem τ_mul_τ : t.τ * t.τ = 1 := by rw [← abs_mul_abs_self, t.abs_τ, one_mul]

theorem abs_τ_mul_z_le : |t.τ * t.z| ≤ 1 := by
  rw [abs_mul, t.abs_τ, one_mul]
  exact t.abs_z_lt.le

theorem Δi_slack (hr : ¬P.Tight t.right) : t.Δi = fun _ => 0 := by
  funext ξ
  rw [Δi, ite_eq_right hr]

theorem Δj_slack (hr : ¬P.Tight t.right) : t.Δj = fun ξ => ξ := by
  funext ξ
  rw [Δj, ite_eq_right hr]

theorem Δi_tight (hr : P.Tight t.right) : t.Δi = fun ξ => ξ := by
  funext ξ
  rw [Δi, ite_eq_left hr]

theorem Δj_tight (hr : P.Tight t.right) :
    t.Δj = fun ξ => solve t.j (t.rightParams ξ) - t.j := by
  funext ξ
  rw [Δj, ite_eq_left hr]

theorem jHat_tight (hr : P.Tight t.right) (ξ : ℝ) :
    t.jHat ξ = solve t.j (t.rightParams ξ) := by
  rw [jHat, t.Δj_tight hr, add_sub_cancel]

@[simp] theorem Δi_zero : t.Δi 0 = 0 := by simp [Δi]

@[simp] theorem iHat_zero : t.iHat 0 = t.i := by simp [iHat]

theorem zHat_zero (hp : P.Strict) : t.zHat 0 = t.z := by
  rw [zHat, t.Δi_zero, add_zero, t.iHat_zero, mul_div_cancel_right₀ _ (t.sines hp).1.ne']

theorem rightParams_zero (hp : P.Strict) :
    t.rightParams 0 = (t.τ * t.z, value (t.τ * t.z) t.j) := by
  rw [rightParams, t.zHat_zero hp]

theorem Δj_zero (hp : P.Strict) : t.Δj 0 = 0 := by
  by_cases hr : P.Tight t.right
  · simp only [t.Δj_tight hr, t.rightParams_zero hp,
      solve_self (A := t.j) (hp.trial_angles t.val).2 t.abs_τ_mul_z_le, sub_self]
  · rw [t.Δj_slack hr]

theorem jHat_zero (hp : P.Strict) : t.jHat 0 = t.j := by
  rw [jHat, t.Δj_zero hp, add_zero]

theorem rHat_zero (hp : P.Strict) : t.rHat 0 = t.r := by
  rw [rHat, t.iHat_zero, t.jHat_zero hp, t.r_eq hp]

theorem Δq_zero (hp : P.Strict) : t.Δq 0 = 0 := by
  rw [Δq, t.zHat_zero hp, t.jHat_zero hp, sub_self]

theorem variation_equations (hp : P.Strict) {ξ : ℝ}
    (hi : 0 < sin (t.iHat ξ)) (hj : 0 < sin (t.jHat ξ)) :
    t.zHat ξ * sin (t.iHat ξ) = t.z * sin t.i + t.Δi ξ ∧
    t.rHat ξ * t.Δq ξ = t.Δi ξ - t.z * sin t.j * (t.rHat ξ - t.r) := by
  have hz : t.zHat ξ * sin (t.iHat ξ) = t.z * sin t.i + t.Δi ξ :=
    div_mul_cancel₀ _ hi.ne'
  have hw : t.rHat ξ * sin (t.jHat ξ) = sin (t.iHat ξ) := div_mul_cancel₀ _ hj.ne'
  refine ⟨hz, ?_⟩
  rw [Δq]
  linear_combination hz + t.zHat ξ * hw - t.z * t.r_mul_sin hp

theorem right_partial (hp : P.Strict) :
    HasDerivAt (fun y => t.z * sin (t.j + y) - t.z * sin t.j - t.τ * y)
      (t.z * cos t.j - t.τ) 0 ∧ t.z * cos t.j - t.τ ≠ 0 := by
  constructor
  · have hy := hasDerivAt_id' (0 : ℝ)
    simpa only [add_zero, mul_one] using
      ((((hy.const_add t.j).sin.const_mul t.z).sub_const (t.z * sin t.j)).fun_sub
        (hy.const_mul t.τ))
  · intro he
    apply (denom_pos (A := t.j) (hp.trial_angles t.val).2 t.abs_τ_mul_z_le).ne'
    linear_combination -t.τ * he - t.τ_mul_τ

theorem smooth_Δi : ContDiff ℝ ∞ t.Δi := by
  by_cases hr : P.Tight t.right
  · rw [t.Δi_tight hr]
    exact contDiff_id
  · rw [t.Δi_slack hr]
    exact contDiff_const

theorem smooth_iHat : ContDiff ℝ ∞ t.iHat := contDiff_const.add t.smooth_Δi

theorem eventually_sin_iHat (hp : P.Strict) : ∀ᶠ ξ in 𝓝 0, 0 < sin (t.iHat ξ) := by
  apply continuousAt_const.eventually_lt t.smooth_iHat.sin.continuous.continuousAt
  rw [t.iHat_zero]
  exact (t.sines hp).1

theorem smooth_zHat {ξ : ℝ} (hi : 0 < sin (t.iHat ξ)) : ContDiffAt ℝ ∞ t.zHat ξ :=
  (contDiffAt_const.add t.smooth_Δi.contDiffAt).div t.smooth_iHat.contDiffAt.sin hi.ne'

theorem eventually_right (hp : P.Strict) :
    ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ t.Δj ξ ∧
      (P.Tight t.right → t.Δq ξ = t.τ * t.Δj ξ) := by
  by_cases hr : P.Tight t.right
  · have hm : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ t.rightParams ξ := by
      filter_upwards [t.eventually_sin_iHat hp] with ξ hi
      exact (contDiffAt_const.mul (t.smooth_zHat hi)).prodMk contDiffAt_const
    have hc := hm.self_of_nhds.continuousAt.tendsto
    rw [t.rightParams_zero hp] at hc
    have hj : t.j ∈ Set.Ioo 0 π := (hp.trial_angles t.val).2
    filter_upwards [hm, hc.eventually (eventually_smooth hj t.abs_τ_mul_z_le),
      hc.eventually (eventually_solve hj t.abs_τ_mul_z_le)] with ξ hmξ hs he
    constructor
    · rw [t.Δj_tight hr]
      exact (hs.comp ξ hmξ).sub contDiffAt_const
    · intro _
      have h : t.jHat ξ - t.τ * t.zHat ξ * sin (t.jHat ξ) = t.j - t.τ * t.z * sin t.j := by
        rw [t.jHat_tight hr]
        exact he
      have hq : t.Δj ξ = t.τ * t.Δq ξ := by
        unfold Δq
        unfold jHat at h ⊢
        linear_combination h
      rw [hq, ← mul_assoc, t.τ_mul_τ, one_mul]
  · rw [t.Δj_slack hr]
    exact Eventually.of_forall fun _ => ⟨contDiffAt_id, fun ht => (hr ht).elim⟩

structure VariationAt (ξ : ℝ) : Prop where
  angles : 0 < t.iHat ξ ∧ t.iHat ξ < t.jHat ξ ∧ t.jHat ξ < π
  sin_i : 0 < sin (t.iHat ξ)
  sin_j : 0 < sin (t.jHat ξ)
  ratio_pos : 0 < t.rHat ξ
  free : |t.zHat ξ| < 1
  label : t.zHat ξ * sin (t.iHat ξ) = t.z * sin t.i + t.Δi ξ
  turn : t.rHat ξ * t.Δq ξ = t.Δi ξ - t.z * sin t.j * (t.rHat ξ - t.r)
  tight : P.Tight t.right → t.Δq ξ = t.τ * t.Δj ξ
  smooth_Δj : ContDiffAt ℝ ∞ t.Δj ξ
  smooth_jHat : ContDiffAt ℝ ∞ t.jHat ξ
  smooth_zHat : ContDiffAt ℝ ∞ t.zHat ξ
  smooth_rHat : ContDiffAt ℝ ∞ t.rHat ξ
  smooth_Δq : ContDiffAt ℝ ∞ t.Δq ξ

theorem eventually_variation (hp : P.Strict) : ∀ᶠ ξ in 𝓝 0, t.VariationAt ξ := by
  have hi : ContinuousAt t.iHat 0 := t.smooth_iHat.continuous.continuousAt
  have hj : ContinuousAt t.jHat 0 :=
    continuousAt_const.add (t.eventually_right hp).self_of_nhds.1.continuousAt
  have hz := (t.smooth_zHat (t.eventually_sin_iHat hp).self_of_nhds).continuousAt
  obtain ⟨ha, hb, hc⟩ := t.angles hp
  have ha' : ∀ᶠ ξ in 𝓝 0, 0 < t.iHat ξ :=
    continuousAt_const.eventually_lt hi (by rw [t.iHat_zero]; exact ha)
  have hb' := hi.eventually_lt hj (by rw [t.iHat_zero, t.jHat_zero hp]; exact hb)
  have hc' : ∀ᶠ ξ in 𝓝 0, t.jHat ξ < π :=
    hj.eventually_lt continuousAt_const (by rw [t.jHat_zero hp]; exact hc)
  have hf : ∀ᶠ ξ in 𝓝 0, |t.zHat ξ| < 1 :=
    hz.abs.eventually_lt continuousAt_const (by rw [t.zHat_zero hp]; exact t.abs_z_lt)
  filter_upwards [ha', hb', hc', hf, t.eventually_right hp] with ξ h₁ h₂ h₃ hfξ hr
  have si := sin_pos_of_pos_of_lt_pi h₁ (h₂.trans h₃)
  have sj := sin_pos_of_pos_of_lt_pi (h₁.trans h₂) h₃
  obtain ⟨hl, hq⟩ := t.variation_equations hp si sj
  have hj' : ContDiffAt ℝ ∞ t.jHat ξ := contDiffAt_const.add hr.1
  have hz' := t.smooth_zHat si
  exact ⟨⟨h₁, h₂, h₃⟩, si, sj, div_pos si sj, hfξ, hl, hq, hr.2, hr.1, hj', hz',
    t.smooth_iHat.contDiffAt.sin.div hj'.sin sj.ne', (hz'.mul hj'.sin).sub contDiffAt_const⟩

def bi := deriv t.Δi 0
def bj := deriv t.Δj 0
def bq := deriv t.Δq 0

theorem hasDerivAt_Δi : HasDerivAt t.Δi t.bi 0 :=
  (t.smooth_Δi.contDiffAt.differentiableAt (by simp)).hasDerivAt

theorem hasDerivAt_iHat : HasDerivAt t.iHat t.bi 0 := t.hasDerivAt_Δi.const_add t.i

theorem hasDerivAt_Δj (hp : P.Strict) : HasDerivAt t.Δj t.bj 0 :=
  ((t.eventually_variation hp).self_of_nhds.smooth_Δj.differentiableAt (by simp)).hasDerivAt

theorem hasDerivAt_jHat (hp : P.Strict) : HasDerivAt t.jHat t.bj 0 :=
  (t.hasDerivAt_Δj hp).const_add t.j

theorem hasDerivAt_Δq (hp : P.Strict) : HasDerivAt t.Δq t.bq 0 :=
  ((t.eventually_variation hp).self_of_nhds.smooth_Δq.differentiableAt (by simp)).hasDerivAt

theorem hasDerivAt_zHat (hp : P.Strict) :
    HasDerivAt t.zHat ((1 - t.z * cos t.i) * t.bi / sin t.i) 0 := by
  have hi := (t.sines hp).1
  refine ((t.hasDerivAt_Δi.const_add (t.z * sin t.i)).fun_div t.hasDerivAt_iHat.sin
    (by rw [t.iHat_zero]; exact hi.ne')).congr_deriv ?_
  rw [t.iHat_zero, t.Δi_zero]
  field_simp
  ring

theorem hasDerivAt_rHat (hp : P.Strict) :
    HasDerivAt t.rHat (t.r * (cot t.i * t.bi - cot t.j * t.bj)) 0 := by
  obtain ⟨hi, hj⟩ := t.sines hp
  refine (t.hasDerivAt_iHat.sin.fun_div (t.hasDerivAt_jHat hp).sin
    (by rw [t.jHat_zero hp]; exact hj.ne')).congr_deriv ?_
  rw [t.iHat_zero, t.jHat_zero hp, t.r_eq hp, cot_eq_cos_div_sin, cot_eq_cos_div_sin]
  field_simp

theorem bq_eq (hp : P.Strict) :
    t.bq = (1 - t.z * cos t.i) * t.bi / sin t.i * sin t.j + t.z * (cos t.j * t.bj) := by
  have hd := ((t.hasDerivAt_zHat hp).fun_mul (t.hasDerivAt_jHat hp).sin).sub_const
    (t.z * sin t.j)
  simpa only [t.zHat_zero hp, t.jHat_zero hp] using (t.hasDerivAt_Δq hp).unique hd

theorem velocities_slack (hp : P.Strict) (hr : ¬P.Tight t.right) :
    t.bi = 0 ∧ t.bj = 1 ∧ t.bq = t.z * cos t.j := by
  have hi : t.bi = 0 :=
    t.hasDerivAt_Δi.unique (by rw [t.Δi_slack hr]; exact hasDerivAt_const _ _)
  have hj : t.bj = 1 :=
    (t.hasDerivAt_Δj hp).unique (by rw [t.Δj_slack hr]; exact hasDerivAt_id' _)
  exact ⟨hi, hj, by simp [t.bq_eq hp, hi, hj]⟩

theorem velocities_tight (hp : P.Strict) (hr : P.Tight t.right) :
    t.bi = 1 ∧ t.bq = t.τ * t.bj := by
  refine ⟨t.hasDerivAt_Δi.unique ?_, (t.hasDerivAt_Δq hp).unique ?_⟩
  · rw [t.Δi_tight hr]
    exact hasDerivAt_id' _
  · apply ((t.hasDerivAt_Δj hp).const_mul t.τ).congr_of_eventuallyEq
    exact (t.eventually_right hp).mono fun _ h => h.2 hr

end

end DelaunayDirect.SaturatedTrials.Pattern.FreeTrial
