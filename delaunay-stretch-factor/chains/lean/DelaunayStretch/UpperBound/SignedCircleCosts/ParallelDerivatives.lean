module

public import DelaunayStretch.UpperBound.SignedCircleCosts.ParallelCenter
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set
open scoped ContDiff

variable {h ℓ : ℝ}

theorem contDiff_parallelRail (h : ℝ) : ContDiff ℝ ω (parallelRail h) := by
  have hq : ContDiff ℝ ω (fun t : ℝ => t / (2 * h)) := contDiff_id.div_const _
  have hs : ContDiff ℝ ω (fun t : ℝ => √(1 + (t / (2 * h)) ^ 2)) :=
    (contDiff_const.add (hq.pow 2)).sqrt fun t => by positivity
  exact (contDiff_const.mul hs).mul (contDiff_arctan.comp hq)

private theorem hasDerivAt_sqrt_mul_arctan (q : ℝ) :
    HasDerivAt (fun t => √(1 + t ^ 2) * arctan t)
      ((1 + q * arctan q) / √(1 + q ^ 2)) q := by
  have hp : 0 < 1 + q ^ 2 := by positivity
  have hs := ((hasDerivAt_pow 2 q).const_add 1).sqrt hp.ne'
  refine (hs.mul (hasDerivAt_arctan q)).congr_deriv ?_
  norm_num
  field_simp
  rw [sq_sqrt hp.le]
  ring

theorem hasDerivAt_parallelRail (hh : 0 < h) (ℓ : ℝ) :
    let q := ℓ / (2 * h)
    HasDerivAt (parallelRail h) ((1 + q * arctan q) / √(1 + q ^ 2)) ℓ := by
  have hq := (hasDerivAt_id' ℓ).div_const (2 * h)
  have hd := (hasDerivAt_sqrt_mul_arctan (ℓ / (2 * h))).comp ℓ hq
  unfold parallelRail
  simp_rw [mul_assoc (2 * h)]
  refine (hd.const_mul (2 * h)).congr_deriv ?_
  rw [mul_left_comm, mul_one_div_cancel (by positivity : 2 * h ≠ 0), mul_one]

@[simp] theorem deriv_parallelRail_zero (hh : 0 < h) : deriv (parallelRail h) 0 = 1 := by
  simpa using (hasDerivAt_parallelRail hh 0).deriv

theorem deriv_parallelRail_angle (hh : 0 < h) (ℓ : ℝ) :
    let θ := arctan (ℓ / (2 * h))
    deriv (parallelRail h) ℓ = cos θ + θ * sin θ := by
  dsimp only
  rw [(hasDerivAt_parallelRail hh ℓ).deriv, cos_arctan, sin_arctan]
  ring

theorem hasDerivAt_deriv_parallelRail (hh : 0 < h) (ℓ : ℝ) :
    let q := ℓ / (2 * h)
    HasDerivAt (deriv (parallelRail h))
      (arctan q / (2 * h * (1 + q ^ 2) ^ (3 / 2 : ℝ))) ℓ := by
  have hθ := ((hasDerivAt_id' ℓ).div_const (2 * h)).arctan
  rw [funext (deriv_parallelRail_angle hh)]
  refine (hθ.cos.add (hθ.mul hθ.sin)).congr_deriv ?_
  generalize ℓ / (2 * h) = q
  have hp : 0 < 1 + q ^ 2 := by positivity
  rw [cos_arctan, rpow_div_two_eq_sqrt 3 hp.le, rpow_ofNat]
  field_simp
  rw [sq_sqrt hp.le]
  ring

theorem deriv2_parallelRail_pos (hh : 0 < h) (hℓ : 0 < ℓ) :
    0 < deriv (deriv (parallelRail h)) ℓ := by
  rw [(hasDerivAt_deriv_parallelRail hh ℓ).deriv]
  exact div_pos (arctan_pos.mpr (by positivity)) (by positivity)

end DelaunayStretch.SignedCircleCosts
