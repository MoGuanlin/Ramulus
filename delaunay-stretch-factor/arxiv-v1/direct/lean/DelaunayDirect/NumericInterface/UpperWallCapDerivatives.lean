module

public import DelaunayDirect.NumericInterface.UpperWallSwitch
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace WallSpan

def bSlope (L : ℝ) : ℝ := (1 + cos (e L)) / (cos (b L) + cos (e L))

def eSlope (L : ℝ) : ℝ := (1 - cos (b L)) / (cos (b L) + cos (e L))

def angleSecond (L : ℝ) : ℝ :=
  (sin (b L) * bSlope L ^ 2 + sin (e L) * eSlope L ^ 2) / (cos (b L) + cos (e L))

def sinBSlope (L : ℝ) : ℝ := cos (b L) * bSlope L

def sinESlope (L : ℝ) : ℝ := cos (e L) * eSlope L

def sinBSecond (L : ℝ) : ℝ := cos (b L) * angleSecond L - sin (b L) * bSlope L ^ 2

def sinESecond (L : ℝ) : ℝ := cos (e L) * angleSecond L - sin (e L) * eSlope L ^ 2

variable {L : ℝ}

theorem hasDerivAt_bSlope (hL : L ∈ Ioc 0 1.1) : HasDerivAt bSlope (angleSecond L) L := by
  have hb := (hasDerivAt_b hL).cos
  have he := (hasDerivAt_e hL).cos
  refine ((he.const_add 1).fun_div (hb.fun_add he) (cos_sum_pos hL).ne').congr_deriv ?_
  unfold angleSecond bSlope eSlope
  field_simp [(cos_sum_pos hL).ne']
  ring

theorem hasDerivAt_eSlope (hL : L ∈ Ioc 0 1.1) : HasDerivAt eSlope (angleSecond L) L := by
  have hb := (hasDerivAt_b hL).cos
  have he := (hasDerivAt_e hL).cos
  refine ((hb.const_sub 1).fun_div (hb.fun_add he) (cos_sum_pos hL).ne').congr_deriv ?_
  unfold angleSecond bSlope eSlope
  field_simp [(cos_sum_pos hL).ne']
  ring

theorem hasDerivAt_sin_b (hL : L ∈ Ioc 0 1.1) :
    HasDerivAt (fun x => sin (b x)) (sinBSlope L) L :=
  (hasDerivAt_b hL).sin

theorem hasDerivAt_sin_e (hL : L ∈ Ioc 0 1.1) :
    HasDerivAt (fun x => sin (e x)) (sinESlope L) L :=
  (hasDerivAt_e hL).sin

theorem hasDerivAt_sinBSlope (hL : L ∈ Ioc 0 1.1) : HasDerivAt sinBSlope (sinBSecond L) L := by
  have hb : HasDerivAt b (bSlope L) L := hasDerivAt_b hL
  refine (hb.cos.fun_mul (hasDerivAt_bSlope hL)).congr_deriv ?_
  rw [sinBSecond]
  ring

theorem hasDerivAt_sinESlope (hL : L ∈ Ioc 0 1.1) : HasDerivAt sinESlope (sinESecond L) L := by
  have he : HasDerivAt e (eSlope L) L := hasDerivAt_e hL
  refine (he.cos.fun_mul (hasDerivAt_eSlope hL)).congr_deriv ?_
  rw [sinESecond]
  ring

theorem sinSlope_sum (hL : L ∈ Ioc 0 1.1) : sinBSlope L + sinESlope L = 1 := by
  unfold sinBSlope sinESlope bSlope eSlope
  field_simp [(cos_sum_pos hL).ne']
  ring

theorem sinSecond_sum (hL : L ∈ Ioc 0 1.1) : sinBSecond L + sinESecond L = 0 := by
  unfold sinBSecond sinESecond angleSecond
  field_simp [(cos_sum_pos hL).ne']
  ring

end WallSpan

open WallSpan

namespace ODERootData

variable (R : ODERootData)

theorem wallCap_eq_sines (θ ξ : ℝ) :
    R.wallCap θ ξ = -θ - ξ + sin (e (-θ - ξ)) * (R.g ξ - 1) -
      sin (b (-θ - ξ)) * (R.j θ + 1) := by
  rw [R.wallCap_eq_span rfl, mul_assoc, ← switch_cos_cap (θ := θ) (ξ := ξ) rfl,
    switch_cos rfl, g, j]
  ring

def wallCapSpanSlope (θ ξ : ℝ) : ℝ :=
  sinESlope (-θ - ξ) * R.g ξ - sinBSlope (-θ - ξ) * R.j θ

def wallCapTheta (θ ξ : ℝ) : ℝ :=
  -R.wallCapSpanSlope θ ξ - sin (b (-θ - ξ)) * R.jSlope θ

def wallCapXi (θ ξ : ℝ) : ℝ :=
  -R.wallCapSpanSlope θ ξ + sin (e (-θ - ξ)) * R.gSlope ξ

def wallCapSlope (θ ξ u v : ℝ) : ℝ := R.wallCapTheta θ ξ * u + R.wallCapXi θ ξ * v

variable {P Q : ℝ → ℝ} {x u v θ ξ : ℝ}

theorem hasFDerivAt_wallCap (hθ : θ ∈ Icc (-R.D) R.p) (hξ : ξ ∈ Icc (-R.D) R.p)
    (hL : -θ - ξ ∈ Ioc 0 1.1) :
    HasFDerivAt (fun z : ℝ × ℝ => R.wallCap z.1 z.2)
      (R.wallCapTheta θ ξ • ContinuousLinearMap.fst ℝ ℝ ℝ +
       R.wallCapXi θ ξ • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, ξ) := by
  have hp := hasFDerivAt_fst (𝕜 := ℝ) (p := (θ, ξ))
  have hq := hasFDerivAt_snd (𝕜 := ℝ) (p := (θ, ξ))
  have hl := hp.fun_neg.fun_sub hq
  have hs := (hasDerivAt_sin_b hL).comp_hasFDerivAt (θ, ξ) hl
  have ht := (hasDerivAt_sin_e hL).comp_hasFDerivAt (θ, ξ) hl
  have hj := (R.hasDerivAt_j hθ).comp_hasFDerivAt (θ, ξ) hp
  have hg := (R.hasDerivAt_g hξ).comp_hasFDerivAt (θ, ξ) hq
  simp_rw [R.wallCap_eq_sines]
  refine ((hl.fun_add (ht.fun_mul (hg.sub_const 1))).fun_sub
    (hs.fun_mul (hj.add_const 1))).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  simp [wallCapTheta, wallCapXi, wallCapSpanSlope]
  linear_combination (u + v) * sinSlope_sum hL

theorem hasDerivAt_wallCap (hP : HasDerivAt P u x) (hQ : HasDerivAt Q v x)
    (hθ : P x ∈ Icc (-R.D) R.p) (hξ : Q x ∈ Icc (-R.D) R.p)
    (hL : -P x - Q x ∈ Ioc 0 1.1) :
    HasDerivAt (fun r => R.wallCap (P r) (Q r)) (R.wallCapSlope (P x) (Q x) u v) x :=
  (R.hasFDerivAt_wallCap hθ hξ hL).comp_hasDerivAt_of_eq x (hP.prodMk hQ) rfl

theorem wallCap_partials (hθ : θ ∈ Icc (-R.D) R.p) (hξ : ξ ∈ Icc (-R.D) R.p)
    (hL : -θ - ξ ∈ Ioc 0 1.1) :
    deriv (fun y => R.wallCap y ξ) θ = R.wallCapTheta θ ξ ∧
    deriv (R.wallCap θ) ξ = R.wallCapXi θ ξ := by
  have hp := R.hasDerivAt_wallCap (hasDerivAt_id' θ) (hasDerivAt_const θ ξ) hθ hξ hL
  have hq := R.hasDerivAt_wallCap (hasDerivAt_const ξ θ) (hasDerivAt_id' ξ) hθ hξ hL
  simpa only [wallCapSlope, mul_one, mul_zero, add_zero, zero_add] using And.intro hp.deriv hq.deriv

theorem wallCap_gradient_star : R.wallCapTheta R.p R.q = 0 ∧ R.wallCapXi R.p R.q = 0 := by
  have hL := grid_subset (R.wallSpan_subset R.L_star_mem_wallSpan)
  obtain ⟨hp, hq⟩ := R.wallCap_partials R.p_mem R.q_mem (R.neg_p_sub_q.symm ▸ hL)
  rw [← hp, ← hq]
  exact ⟨(R.hasDerivAt_wallCap_star (hasDerivAt_id' R.p) (hasDerivAt_const R.p R.q) rfl rfl).deriv,
    (R.hasDerivAt_wallCap_star (hasDerivAt_const R.q R.p) (hasDerivAt_id' R.q) rfl rfl).deriv⟩

theorem wallCapSlope_star (u v : ℝ) : R.wallCapSlope R.p R.q u v = 0 := by
  rw [wallCapSlope, R.wallCap_gradient_star.1, R.wallCap_gradient_star.2, zero_mul, zero_mul,
    add_zero]

def wallCapSpanSecond (θ ξ : ℝ) : ℝ :=
  sinESecond (-θ - ξ) * R.g ξ - sinBSecond (-θ - ξ) * R.j θ

def wallCapThetaTheta (θ ξ : ℝ) : ℝ :=
  R.wallCapSpanSecond θ ξ + 2 * sinBSlope (-θ - ξ) * R.jSlope θ -
    sin (b (-θ - ξ)) * R.jSecond θ

def wallCapThetaXi (θ ξ : ℝ) : ℝ :=
  R.wallCapSpanSecond θ ξ + sinBSlope (-θ - ξ) * R.jSlope θ -
    sinESlope (-θ - ξ) * R.gSlope ξ

def wallCapXiXi (θ ξ : ℝ) : ℝ :=
  R.wallCapSpanSecond θ ξ - 2 * sinESlope (-θ - ξ) * R.gSlope ξ +
    sin (e (-θ - ξ)) * R.gSecond ξ

def wallCapQuadratic (θ ξ u v : ℝ) : ℝ :=
  R.wallCapThetaTheta θ ξ * u ^ 2 + 2 * R.wallCapThetaXi θ ξ * u * v +
    R.wallCapXiXi θ ξ * v ^ 2

theorem hasDerivAt_wallCapGradient (hP : HasDerivAt P u x) (hQ : HasDerivAt Q v x)
    (hθ : P x ∈ Icc (-R.D) R.p) (hξ : Q x ∈ Icc (-R.D) R.p)
    (hL : -P x - Q x ∈ Ioc 0 1.1) :
    HasDerivAt (fun r => R.wallCapTheta (P r) (Q r))
      (R.wallCapThetaTheta (P x) (Q x) * u + R.wallCapThetaXi (P x) (Q x) * v) x ∧
    HasDerivAt (fun r => R.wallCapXi (P r) (Q r))
      (R.wallCapThetaXi (P x) (Q x) * u + R.wallCapXiXi (P x) (Q x) * v) x := by
  have hl := hP.fun_neg.fun_sub hQ
  have hs := (hasDerivAt_sin_b hL).comp x hl
  have ht := (hasDerivAt_sin_e hL).comp x hl
  have hs' := (hasDerivAt_sinBSlope hL).comp x hl
  have ht' := (hasDerivAt_sinESlope hL).comp x hl
  have hj := (R.hasDerivAt_j hθ).comp x hP
  have hg := (R.hasDerivAt_g hξ).comp x hQ
  have hj' := (R.hasDerivAt_jSlope hθ).comp x hP
  have hg' := (R.hasDerivAt_gSlope hξ).comp x hQ
  have hd := ((ht'.fun_mul hg).fun_sub (hs'.fun_mul hj)).fun_neg
  refine ⟨(hd.fun_sub (hs.fun_mul hj')).congr_deriv ?_,
    (hd.fun_add (ht.fun_mul hg')).congr_deriv ?_⟩
  · simp only [Function.comp_apply, wallCapThetaTheta, wallCapThetaXi, wallCapSpanSecond, jSecond]
    ring
  · simp only [Function.comp_apply, wallCapThetaXi, wallCapXiXi, wallCapSpanSecond, gSecond]
    ring

theorem hasDerivAt_wallCapSlope (hP : HasDerivAt P u x) (hQ : HasDerivAt Q v x)
    (hθ : P x ∈ Icc (-R.D) R.p) (hξ : Q x ∈ Icc (-R.D) R.p)
    (hL : -P x - Q x ∈ Ioc 0 1.1) :
    HasDerivAt (fun r => R.wallCapSlope (P r) (Q r) u v)
      (R.wallCapQuadratic (P x) (Q x) u v) x := by
  obtain ⟨hp, hq⟩ := R.hasDerivAt_wallCapGradient hP hQ hθ hξ hL
  refine ((hp.mul_const u).fun_add (hq.mul_const v)).congr_deriv ?_
  rw [wallCapQuadratic]
  ring

theorem hasDerivAt_wallCap_affine (hθ : θ + x * u ∈ Icc (-R.D) R.p)
    (hξ : ξ + x * v ∈ Icc (-R.D) R.p) (hL : -(θ + x * u) - (ξ + x * v) ∈ Ioc 0 1.1) :
    HasDerivAt (fun r => R.wallCap (θ + r * u) (ξ + r * v))
      (R.wallCapSlope (θ + x * u) (ξ + x * v) u v) x ∧
    HasDerivAt (fun r => R.wallCapSlope (θ + r * u) (ξ + r * v) u v)
      (R.wallCapQuadratic (θ + x * u) (ξ + x * v) u v) x := by
  have hp : HasDerivAt (fun r => θ + r * u) u x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).mul_const u).const_add θ
  have hq : HasDerivAt (fun r => ξ + r * v) v x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).mul_const v).const_add ξ
  exact ⟨R.hasDerivAt_wallCap hp hq hθ hξ hL, R.hasDerivAt_wallCapSlope hp hq hθ hξ hL⟩

end ODERootData

end DelaunayDirect
