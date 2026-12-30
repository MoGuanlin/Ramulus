import DelaunayDirect.SaturatedTrials.TrialHorizontal

namespace DelaunayDirect.SaturatedTrials.Pattern.FreeTrial

open Real Filter Topology
open scoped ContDiff

noncomputable section

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial) {v Y Ni Nj : ℝ}

theorem T_zero (hp : P.Strict)
    (hN : t.ℬ v / t.r + t.Lj v Y = t.DR / t.r + t.z * Y * sin t.j) (Nj : ℝ) :
    t.T v Y Nj 0 = t.Z v Y := by
  have hs := (t.sines hp).2.ne'
  apply mul_left_cancel₀ hs
  have he := t.sin_mul_T v Y Nj 0 (by simpa using hs)
  rw [add_zero, mul_zero, add_zero, sub_div] at he
  rw [Lj] at hN
  linear_combination he - hN

theorem smooth_T (v Y Nj : ℝ) {y : ℝ} (hy : sin (t.j + y) ≠ 0) :
    ContDiffAt ℝ ∞ (t.T v Y Nj) y := by
  have hj : ContDiffAt ℝ ∞ (fun u => t.j + u) y := contDiffAt_const.add contDiffAt_id
  exact ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
    (contDiffAt_const.mul hj.cos)).div hj.sin hy

theorem eventually_deriv_sin_mul_T (hp : P.Strict) (v Y Nj : ℝ) :
    (fun y => cos (t.j + y) * t.T v Y Nj y + sin (t.j + y) * deriv (t.T v Y Nj) y)
      =ᶠ[𝓝 0] fun y => Nj - t.Q v * sin (t.j + y) := by
  have hs : ∀ᶠ y in 𝓝 (0 : ℝ), sin (t.j + y) ≠ 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add t.j).sin.continuousAt.eventually_ne
      (by simpa using (t.sines hp).2.ne')
  have he : (fun y => sin (t.j + y) * t.T v Y Nj y) =ᶠ[𝓝 0] fun y =>
      (t.DR - t.ℬ v) / t.r + Y * t.z * sin t.j + Nj * y + t.Q v * cos (t.j + y) :=
    hs.mono fun y hy => t.sin_mul_T v Y Nj y hy
  filter_upwards [hs, he.deriv] with y hy hd
  have hj := (hasDerivAt_id' y).const_add t.j
  have hl := hj.sin.fun_mul ((t.smooth_T v Y Nj hy).differentiableAt (by simp)).hasDerivAt
  have hr := ((hasDerivAt_const_mul (x := y) Nj).const_add
    ((t.DR - t.ℬ v) / t.r + Y * t.z * sin t.j)).fun_add (hj.cos.const_mul (t.Q v))
  rw [hl.deriv, hr.deriv] at hd
  simpa only [mul_one, mul_neg, sub_eq_add_neg] using hd

theorem hasDerivAt_T (hp : P.Strict) (h₀ : t.T v Y Nj 0 = t.Z v Y)
    (hj : Nj = t.Q v * sin t.j + t.Z v Y * cos t.j) :
    HasDerivAt (t.T v Y Nj) 0 0 := by
  have hs := (t.sines hp).2.ne'
  have ht := t.smooth_T v Y Nj (y := 0) (by simpa using hs)
  refine (ht.differentiableAt (by simp)).hasDerivAt.congr_deriv ?_
  apply mul_left_cancel₀ hs
  have he := (t.eventually_deriv_sin_mul_T hp v Y Nj).eq_of_nhds
  simp only [add_zero, h₀] at he
  linear_combination he + hj

theorem sin_mul_deriv_deriv_T (hp : P.Strict) (h₀ : t.T v Y Nj 0 = t.Z v Y)
    (h₁ : HasDerivAt (t.T v Y Nj) 0 0) :
    sin t.j * deriv (deriv (t.T v Y Nj)) 0 = t.Lj v Y := by
  have ht := t.smooth_T v Y Nj (y := 0) (by simpa using (t.sines hp).2.ne')
  have h₂ := ((ht.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt
  have hj := (hasDerivAt_id' (0 : ℝ)).const_add t.j
  have hl := (hj.cos.fun_mul h₁).fun_add (hj.sin.fun_mul h₂)
  have hr := (hj.sin.const_mul (t.Q v)).const_sub Nj
  have he := hl.unique (hr.congr_of_eventuallyEq (t.eventually_deriv_sin_mul_T hp v Y Nj))
  rw [Lj]
  simp only [add_zero, h₀, h₁.deriv, mul_one, mul_zero, zero_add] at he
  linear_combination he

def horizontalPartialI (v Y Ni Nj x y : ℝ) :=
  -Ni + t.Q v * sin (t.i + x) + cos (t.i + x) * t.T v Y Nj y

def horizontalPartialJ (v Y Nj x y : ℝ) :=
  sin (t.i + x) * deriv (t.T v Y Nj) y

theorem eventually_hasDerivAt_horizontalMain (hp : P.Strict) (v Y Ni Nj : ℝ) :
    ∀ᶠ ξ in 𝓝 0, HasDerivAt (t.horizontalMain v Y Ni Nj)
      (t.horizontalPartialI v Y Ni Nj (t.Δi ξ) (t.Δj ξ) * deriv t.Δi ξ +
        t.horizontalPartialJ v Y Nj (t.Δi ξ) (t.Δj ξ) * deriv t.Δj ξ) ξ := by
  filter_upwards [t.eventually_variation hp] with ξ hξ
  have hi := (t.smooth_Δi.contDiffAt (x := ξ) |>.differentiableAt (by simp)).hasDerivAt
  have hj := (hξ.smooth_Δj.differentiableAt (by simp)).hasDerivAt
  have ht := (t.smooth_T v Y Nj (y := t.Δj ξ) hξ.sin_j.ne').differentiableAt (by simp)
  have ha := hi.const_add t.i
  have hl := (hi.const_mul (-Ni)).fun_sub (ha.cos.const_mul (t.Q v))
  refine (hl.fun_add (ha.sin.fun_mul (ht.hasDerivAt.comp ξ hj))).congr_deriv ?_
  simp only [horizontalPartialI, horizontalPartialJ, Function.comp_apply]
  ring

theorem horizontalPartials_zero (hi : Ni = t.Q v * sin t.i + t.Z v Y * cos t.i)
    (h₀ : t.T v Y Nj 0 = t.Z v Y) (h₁ : HasDerivAt (t.T v Y Nj) 0 0) :
    t.horizontalPartialI v Y Ni Nj 0 0 = 0 ∧ t.horizontalPartialJ v Y Nj 0 0 = 0 := by
  constructor
  · rw [horizontalPartialI, add_zero, h₀, hi]
    ring
  · rw [horizontalPartialJ, h₁.deriv, mul_zero]

theorem horizontalPartials_derivatives (hp : P.Strict) (Ni : ℝ)
    (h₀ : t.T v Y Nj 0 = t.Z v Y) (h₁ : HasDerivAt (t.T v Y Nj) 0 0)
    {x y : ℝ → ℝ} {a b : ℝ} (hx : HasDerivAt x a 0) (hy : HasDerivAt y b 0)
    (hx₀ : x 0 = 0) (hy₀ : y 0 = 0) :
    HasDerivAt (fun ξ => t.horizontalPartialI v Y Ni Nj (x ξ) (y ξ)) (t.Li v Y * a) 0 ∧
    HasDerivAt (fun ξ => t.horizontalPartialJ v Y Nj (x ξ) (y ξ)) (t.r * t.Lj v Y * b) 0 := by
  have hi := hx.const_add t.i
  constructor
  · have hl := (hi.sin.const_mul (t.Q v)).const_add (-Ni)
    refine (hl.fun_add (hi.cos.fun_mul (h₁.comp_of_eq 0 hy hy₀.symm))).congr_deriv ?_
    rw [Function.comp_apply, hx₀, hy₀, add_zero, h₀, Li]
    ring
  · have ht := t.smooth_T v Y Nj (y := 0) (by simpa using (t.sines hp).2.ne')
    have h₂ := ((ht.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt
    refine (hi.sin.fun_mul (h₂.comp_of_eq 0 hy hy₀.symm)).congr_deriv ?_
    rw [Function.comp_apply, hx₀, hy₀, add_zero, h₁.deriv, mul_zero, zero_add,
      ← t.r_mul_sin hp, mul_assoc, ← mul_assoc (sin t.j), t.sin_mul_deriv_deriv_T hp h₀ h₁,
      mul_assoc]

theorem horizontalMain_derivatives (hp : P.Strict)
    (hi : Ni = t.Q v * sin t.i + t.Z v Y * cos t.i)
    (hj : Nj = t.Q v * sin t.j + t.Z v Y * cos t.j)
    (hN : t.ℬ v / t.r + t.Lj v Y = t.DR / t.r + t.z * Y * sin t.j) :
    HasDerivAt (t.horizontalMain v Y Ni Nj) 0 0 ∧
    HasDerivAt (deriv (t.horizontalMain v Y Ni Nj))
      (t.Li v Y * t.bi ^ 2 + t.r * t.Lj v Y * t.bj ^ 2) 0 := by
  have h₀ := t.T_zero hp hN Nj
  have h₁ := t.hasDerivAt_T hp h₀ hj
  obtain ⟨hi₀, hj₀⟩ := t.horizontalPartials_zero hi h₀ h₁
  have hd := t.eventually_hasDerivAt_horizontalMain hp v Y Ni Nj
  constructor
  · exact hd.self_of_nhds.congr_deriv (by simp only [t.Δi_zero, t.Δj_zero hp, hi₀, hj₀,
      zero_mul, add_zero])
  · obtain ⟨hi', hj'⟩ := t.horizontalPartials_derivatives hp Ni h₀ h₁
      t.hasDerivAt_Δi (t.hasDerivAt_Δj hp) t.Δi_zero (t.Δj_zero hp)
    have si := t.smooth_Δi.contDiffAt (x := 0)
    have sj := (t.eventually_variation hp).self_of_nhds.smooth_Δj
    have ai := ((si.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt
    have aj := ((sj.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt
    have h₂ := (hi'.fun_mul ai).fun_add (hj'.fun_mul aj)
    refine (h₂.congr_of_eventuallyEq (hd.mono fun _ h => h.deriv)).congr_deriv ?_
    rw [t.Δi_zero, t.Δj_zero hp, hi₀, hj₀, t.hasDerivAt_Δi.deriv, (t.hasDerivAt_Δj hp).deriv]
    ring

end

end DelaunayDirect.SaturatedTrials.Pattern.FreeTrial
