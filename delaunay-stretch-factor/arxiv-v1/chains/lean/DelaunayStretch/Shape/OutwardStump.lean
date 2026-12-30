module

public import DelaunayStretch.Shape.OutwardMark
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Real Set SignedCircleCosts
open scoped ContDiff Topology

theorem x_rotateVector (θ : ℝ) (v : Pt) :
    x (rotateVector θ v) = projectedRotation (x v) (-y v) θ := by
  change cos θ * x v + sin θ * -y v = _
  rw [projectedRotation, mul_comm (cos θ), mul_comm (sin θ)]

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1))

def centerToSink : Pt := C.pos .sink - (C.disk i).center

theorem x_centerToSink_pos : 0 < x (C.centerToSink i) :=
  sub_pos.mpr (C.center_mem_query i).2

def stumpScale (a : ℝ) : ℝ := sin (C.thetaIn i) / sin a

def stumpTurn : ℝ → ℝ := twoRailTurn (levelSign C i.castSucc) (C.thetaIn i)

@[simp] theorem stumpTurn_base : C.stumpTurn i (C.thetaIn i) = 0 :=
  twoRailTurn_base _ _

theorem contDiff_stumpTurn : ContDiff ℝ ∞ (C.stumpTurn i) := by
  unfold stumpTurn twoRailTurn
  fun_prop

theorem HasPureLabels.stumpTurn_iff {C : DiskChain n} (hc : C.HasPureLabels)
    (i : Fin (n + 1)) (a τ : ℝ) :
    C.phiOut i + τ - C.phiIn i =
      levelSign C i.castSucc * sin a - levelSign C i.succ * sin (C.thetaOut i) ↔
      τ = C.stumpTurn i a :=
  twoRailTurn_iff (hc.turn i) a τ

theorem IsStump.eventually_stump_rails {C : DiskChain n} {i : Fin (n + 1)}
    (hs : C.IsStump i) :
    ∀ᶠ a in 𝓝 (C.thetaIn i),
      |C.phiOut i + C.stumpTurn i a - C.phiIn i| < C.thetaOut i - a := by
  have ht := (C.contDiff_stumpTurn i).continuous.continuousAt (x := C.thetaIn i)
  apply ((continuousAt_const.add ht).sub continuousAt_const).abs.eventually_lt
    (continuousAt_const.sub continuousAt_id)
  simpa only [Pi.sub_apply, Pi.add_apply, id_eq, stumpTurn_base, add_zero, meanRailAngle]
    using (C.isStump_iff_abs_phi_sub_lt i).mp hs

theorem stumpScale_mul_radius (a : ℝ) :
    C.stumpScale i a * (C.disk i).radius = C.h i.castSucc / sin a := by
  rw [stumpScale, div_mul_eq_mul_div, mul_comm (sin _), ← (C.diskGates i).entrance.width_eq]
  rfl

private theorem stump_mean (a : ℝ) :
    (C.h i.castSucc * (C.thetaOut i - a) + sin (C.thetaIn i) * C.outwardMean i.succ) / sin a =
      C.stumpScale i a * ((C.disk i).radius * (C.thetaOut i - a) + C.outwardMean i.succ) := by
  rw [mul_add, ← mul_assoc, C.stumpScale_mul_radius, stumpScale, add_div,
    div_mul_eq_mul_div, div_mul_eq_mul_div]

section ProperEntrance

variable {i} (hi : i ≠ 0)
include hi

theorem thetaIn_mem : C.thetaIn i ∈ Ioo 0 π := by
  obtain ⟨j, rfl⟩ := i.eq_succ_of_ne_zero hi
  rw [thetaIn_succ]
  exact (C.chordAngle_spec j (Or.inr rfl)).1

theorem sin_thetaIn_pos : 0 < sin (C.thetaIn i) :=
  sin_pos_of_mem_Ioo (C.thetaIn_mem hi)

theorem h_entrance_pos : 0 < C.h i.castSucc := by
  rw [← (C.diskGates i).entrance.width_eq]
  exact mul_pos (C.disk i).radius_pos (C.sin_thetaIn_pos hi)

theorem stumpScale_base : C.stumpScale i (C.thetaIn i) = 1 :=
  div_self (C.sin_thetaIn_pos hi).ne'

theorem contDiffAt_stumpScale : ContDiffAt ℝ ∞ (C.stumpScale i) (C.thetaIn i) :=
  contDiffAt_const.div contDiff_sin.contDiffAt (C.sin_thetaIn_pos hi).ne'

theorem eventually_stumpScale_pos :
    ∀ᶠ a in 𝓝 (C.thetaIn i), 0 < C.stumpScale i a :=
  continuousAt_const.eventually_lt (C.contDiffAt_stumpScale hi).continuousAt
    (by rw [C.stumpScale_base hi]; exact one_pos)

theorem center_sub_midpoint_eq_cot :
    (C.disk i).center - levelMidpoint C i.castSucc =
      (C.h i.castSucc * cot (C.thetaIn i)) • C.normal i.castSucc := by
  have g := (C.diskGates i).entrance
  rw [g.midpoint_eq_sub, sub_sub_cancel, g.normal_eq_of_width_pos (C.h_entrance_pos hi),
    ← g.width_eq, halfWidth, cot_eq_cos_div_sin, mul_assoc,
    mul_div_cancel₀ _ (C.sin_thetaIn_pos hi).ne']

def outwardStump : C.OutwardVariation i.castSucc where
  base := C.thetaIn i
  H a := (C.h i.castSucc * (C.thetaOut i - a) +
    sin (C.thetaIn i) * C.outwardMean i.succ) / sin a
  Z a := (C.h i.castSucc * cot a) • C.normal i.castSucc +
    C.stumpScale i a • rotateVector (C.stumpTurn i a) (C.centerToSink i)
  H_base := by
    rw [C.stump_mean, C.stumpScale_base hi, one_mul, C.outwardMean_castSucc, meanRailAngle]
  Z_base := by
    rw [C.stumpScale_base hi, C.stumpTurn_base, rotateVector_zero, one_smul,
      ← C.center_sub_midpoint_eq_cot hi, centerToSink, sub_add_sub_cancel', outwardVector]

@[simp] theorem outwardStump_base : (C.outwardStump hi).base = C.thetaIn i := rfl

theorem outwardStump_H (a : ℝ) :
    (C.outwardStump hi).H a =
      (C.h i.castSucc * (C.thetaOut i - a) + sin (C.thetaIn i) * C.outwardMean i.succ) /
        sin a := rfl

theorem outwardStump_Z (a : ℝ) :
    (C.outwardStump hi).Z a = (C.h i.castSucc * cot a) • C.normal i.castSucc +
      C.stumpScale i a • rotateVector (C.stumpTurn i a) (C.centerToSink i) := rfl

theorem outwardStump_H_split (a : ℝ) :
    (C.outwardStump hi).H a = C.h i.castSucc / sin a * (C.thetaOut i - a) +
      C.stumpScale i a * C.outwardMean i.succ := by
  rw [C.outwardStump_H, C.stump_mean, mul_add, ← mul_assoc, C.stumpScale_mul_radius]

theorem smooth_outwardStump : (C.outwardStump hi).Smooth := by
  have hs := (C.sin_thetaIn_pos hi).ne'
  have hr : ContDiffAt ℝ 2 (fun a => rotateVector (C.stumpTurn i a) (C.centerToSink i))
      (C.thetaIn i) :=
    ((contDiff_rotateVector _).comp (C.contDiff_stumpTurn i)).contDiffAt.of_le (by simp)
  rw [OutwardVariation.Smooth, C.outwardStump_base, funext (C.outwardStump_H hi),
    funext (C.outwardStump_Z hi)]
  constructor
  · fun_prop (disch := exact hs)
  · refine ContDiffAt.add (ContDiffAt.smul_const ?_ _)
      (((C.contDiffAt_stumpScale hi).of_le (by simp)).smul hr)
    simp only [cot_eq_cos_div_sin]
    fun_prop (disch := exact hs)

theorem x_outwardStump_Z (a : ℝ) :
    x ((C.outwardStump hi).Z a) = C.h i.castSucc * cot a * x (C.normal i.castSucc) +
      C.stumpScale i a *
        projectedRotation (x (C.centerToSink i)) (-y (C.centerToSink i)) (C.stumpTurn i a) := by
  rw [← x_rotateVector]
  rfl

theorem outwardStump_scaled_excess (k : ℝ) :
    let h := C.h i.castSucc
    let s₀ := sin (C.thetaIn i)
    let K := C.thetaOut i + s₀ * C.outwardMean i.succ / h
    let V := C.centerToSink i
    let J := sideExcess k (C.outwardStump hi).H (C.outwardStump hi).Z
    ∀ᶠ a in 𝓝 (C.thetaIn i), sin a * J a =
      h * k * (K - a) - cos a * (h * x (C.normal i.castSucc)) -
        projectedRotation (s₀ * x V) (s₀ * -y V) (C.stumpTurn i a) := by
  have hh := (C.h_entrance_pos hi).ne'
  dsimp only
  filter_upwards [continuous_sin.continuousAt.eventually_ne (C.sin_thetaIn_pos hi).ne']
    with a hs
  rw [sideExcess, C.outwardStump_H, C.x_outwardStump_Z, cot_eq_cos_div_sin, stumpScale,
    projectedRotation, projectedRotation]
  field_simp
  ring

variable {k : ℝ}

theorem outwardStump_curvature (ha : C.thetaIn i < π / 2)
    (hk : 0 < k) (hE : k ≤ x (C.normal i.castSucc))
    (hstat : deriv (sideExcess k (C.outwardStump hi).H (C.outwardStump hi).Z)
      (C.thetaIn i) = 0) :
    let a₀ := C.thetaIn i
    let μ := levelSign C i.castSucc
    let J := sideExcess k (C.outwardStump hi).H (C.outwardStump hi).Z
    deriv (deriv J) a₀ =
      (C.h i.castSucc * (x (C.normal i.castSucc) - k * sin a₀) / cos a₀ +
        μ ^ 2 * cos a₀ ^ 2 * (sin a₀ * x (C.centerToSink i))) / sin a₀ ∧
      0 < deriv (deriv J) a₀ := by
  have hh := C.h_entrance_pos hi
  simpa only [mul_sub, mul_assoc] using
    twoRail_curvature (C.outwardStump_scaled_excess hi k) hstat (C.thetaIn_mem hi).1 ha
      (mul_pos hh hk) (mul_le_mul_of_nonneg_left hE hh.le)
      (mul_pos (C.sin_thetaIn_pos hi) (C.x_centerToSink_pos i))

theorem positiveAtStationary_outwardStump (ha : C.thetaIn i < π / 2)
    (hk : 0 < k) (hE : k ≤ x (C.normal i.castSucc)) :
    (C.outwardStump hi).PositiveAtStationary k :=
  fun hstat => (C.outwardStump_curvature hi ha hk hE hstat).2

end ProperEntrance

end DiskChain
end DelaunayStretch
