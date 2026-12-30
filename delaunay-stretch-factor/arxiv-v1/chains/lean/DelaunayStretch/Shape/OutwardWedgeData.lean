module

public import DelaunayStretch.Shape.OutwardStumpRails
public import DelaunayStretch.UpperBound.SignedCircleCosts.WedgeMotion
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Real Set Side SignedCircleCosts
open scoped ContDiff Topology

namespace Wedge

variable {h u μ ν : ℝ}

theorem radius_mul_eq_mul_chord (hu : 0 < u) (h w : ℝ) :
    radius (2 * h) (2 * u) w * w = u * WedgeCurvature.chord (h / u) w := by
  have he : chordSq (2 * h) (2 * u) w =
      (2 * u) ^ 2 * (1 + (h / u) ^ 2 - 2 * (h / u) * cos w) := by
    unfold chordSq
    field_simp
    ring
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [← mul_assoc, ← f_eq_two_mul_radius, f, he, sqrt_mul (sq_nonneg _),
    sqrt_sq (mul_pos zero_lt_two hu).le, WedgeCurvature.chord]
  ring

theorem radius_mul_iff_chord (hu : 0 < u) (w : ℝ) :
    radius (2 * h) (2 * u) w * w = h * μ + u * ν ↔
      WedgeCurvature.chord (1 / (u / h)) w = μ * (1 / (u / h)) + ν := by
  rw [radius_mul_eq_mul_chord hu, one_div_div]
  conv_rhs =>
    rw [← mul_right_inj' hu.ne', mul_add, mul_left_comm u μ, mul_div_cancel₀ _ hu.ne',
      mul_comm μ]

end Wedge

theorem SignedCircleCosts.wedgeTerminal_eq_rotateVector (v : Pt) (p t₀ : ℝ)
    (w : ℝ → ℝ) (t : ℝ) :
    let A : Pt := !₂[-sin p, cos p]
    wedgeTerminal (x v) (y v) p t₀ w t =
      A + exp (t - t₀) • rotateVector (w t - w t₀) (v - A) := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [wedgeTerminal, wedgeProjection, projectedRotation, rotateVector, quarterTurn, x, y] <;>
    ring

namespace DiskChain

variable {n : ℕ} {C : DiskChain n} {i : Fin (n + 1)}

def wedgeRatio (C : DiskChain n) (i : Fin (n + 1)) : ℝ := C.h i.succ / C.h i.castSucc

def wedgeLogRatio (C : DiskChain n) (i : Fin (n + 1)) : ℝ := log (C.wedgeRatio i)

namespace IsWedge

variable (hw : C.IsWedge i)
include hw

theorem widths_pos : 0 < C.h i.castSucc ∧ 0 < C.h i.succ :=
  ⟨half_pos hw.chords_pos.1, half_pos hw.chords_pos.2⟩

theorem wedgeRatio_pos : 0 < C.wedgeRatio i :=
  div_pos hw.widths_pos.2 hw.widths_pos.1

theorem two_thirds_le_wedgeRatio_iff :
    2 / 3 ≤ C.wedgeRatio i ↔ 2 * C.h i.castSucc / 3 ≤ C.h i.succ := by
  rw [wedgeRatio, le_div_iff₀ hw.widths_pos.1, div_mul_eq_mul_div]

theorem exp_wedgeLogRatio : exp (C.wedgeLogRatio i) = C.wedgeRatio i :=
  exp_log hw.wedgeRatio_pos

theorem width_mul_exp_wedgeLogRatio :
    C.h i.castSucc * exp (C.wedgeLogRatio i) = C.h i.succ := by
  rw [hw.exp_wedgeLogRatio, wedgeRatio, mul_div_cancel₀ _ hw.widths_pos.1.ne']

end IsWedge

namespace HasPureLabels

variable (hc : C.HasPureLabels)
include hc

theorem wedge_acute (hw : C.IsWedge i) : C.meanRailAngle i ∈ Ioo 0 (π / 2) := by
  have hb := C.hasPureLabels_iff_gate_bounds.mp hc
  simp only [C.two_mul_h] at hb
  exact (hw.bounds_of_gate_bounds (hb _) (hb _)).2.2.2

theorem upper_wedge_mean (hz : C.rail i upper = 0) :
    (C.disk i).radius * C.meanRailAngle i =
      C.h i.castSucc * levelSign C i.castSucc + C.h i.succ * (-levelSign C i.succ) := by
  have hd := C.d_succ i
  rw [← width_mul_levelSign hc.1, ← width_mul_levelSign hc.1, hz,
    ← opposite_upper, C.rail_opposite_eq i hz] at hd
  linarith only [hd]

theorem upper_wedge_chord (hz : C.rail i upper = 0) :
    WedgeCurvature.chord (1 / C.wedgeRatio i) (C.meanRailAngle i) =
      levelSign C i.castSucc * (1 / C.wedgeRatio i) + (-levelSign C i.succ) := by
  have hw : C.IsWedge i := ⟨upper, hz⟩
  apply (Wedge.radius_mul_iff_chord hw.widths_pos.2 _).mp
  rw [C.two_mul_h, C.two_mul_h, hw.radius_eq, hc.upper_wedge_mean hz]

end HasPureLabels

def wedgeVector (C : DiskChain n) (i : Fin (n + 1)) : Pt :=
  (C.h i.castSucc)⁻¹ • C.outwardVector i.castSucc

section ProperEntrance

variable (C) (hi : i ≠ 0)
include hi

theorem upper_entrance_tip :
    C.pos (tag i.castSucc upper) = levelMidpoint C i.castSucc +
      C.h i.castSucc • (!₂[-sin (C.phiIn i), cos (C.phiIn i)] : Pt) := by
  obtain ⟨j, rfl⟩ := i.eq_succ_of_ne_zero hi
  have ht := (C.gate_endpoints j).1
  rw [C.normal_eq_angle] at ht
  rw [Fin.castSucc_succ, phiIn_succ, levelMidpoint, tag_gate, tag_gate]
  exact ht

theorem width_smul_wedgeVector :
    C.h i.castSucc • C.wedgeVector i = C.outwardVector i.castSucc :=
  smul_inv_smul₀ (C.h_entrance_pos hi).ne' _

theorem y_wedgeVector_lt_cos : y (C.wedgeVector i) < cos (C.phiIn i) := by
  have ht : 0 < y (C.pos (tag i.castSucc upper)) := by
    obtain ⟨j, rfl⟩ := i.eq_succ_of_ne_zero hi
    rw [Fin.castSucc_succ, tag_gate]
    exact (C.straddle j).1
  rw [C.upper_entrance_tip hi] at ht
  change 0 < y (levelMidpoint C i.castSucc) + C.h i.castSucc * cos (C.phiIn i) at ht
  change (C.h i.castSucc)⁻¹ * (y (C.pos .sink) - y (levelMidpoint C i.castSucc)) < _
  rw [C.sink_axis, inv_mul_lt_iff₀ (C.h_entrance_pos hi)]
  linarith only [ht]

end ProperEntrance

structure WedgeOpening (C : DiskChain n) (i : Fin (n + 1)) where
  labels : C.HasPureLabels
  upper_zero : C.rail i upper = 0
  angle : ℝ → ℝ
  base : angle (C.wedgeLogRatio i) = C.meanRailAngle i
  smooth : ContDiffAt ℝ ω angle (C.wedgeLogRatio i)
  near : ∀ᶠ t in 𝓝 (C.wedgeLogRatio i), angle t ∈ Ioo 0 (π / 2) ∧
    WedgeCurvature.chord (exp (-t)) (angle t) =
      levelSign C i.castSucc * exp (-t) + (-levelSign C i.succ)

namespace WedgeOpening

variable (W : C.WedgeOpening i)
include W

theorem wedge : C.IsWedge i := ⟨upper, W.upper_zero⟩

def normalizedMean (C : DiskChain n) (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  levelSign C i.castSucc + exp t * (-levelSign C i.succ + C.outwardMean i.succ / C.h i.succ)

def normalizedTerminal : ℝ → Pt :=
  wedgeTerminal (x (C.wedgeVector i)) (y (C.wedgeVector i)) (C.phiIn i)
    (C.wedgeLogRatio i) W.angle

theorem normalizedTerminal_base :
    W.normalizedTerminal (C.wedgeLogRatio i) = C.wedgeVector i := by
  rw [normalizedTerminal, wedgeTerminal_base]
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

theorem normalizedMean_split (t : ℝ) :
    C.h i.castSucc * normalizedMean C i t =
      C.h i.castSucc * levelSign C i.castSucc + C.h i.castSucc * exp t * (-levelSign C i.succ) +
        exp (t - C.wedgeLogRatio i) * C.outwardMean i.succ := by
  rw [normalizedMean, exp_sub, W.wedge.exp_wedgeLogRatio, wedgeRatio, div_div_eq_mul_div]
  ring

theorem normalizedMean_base :
    C.h i.castSucc * normalizedMean C i (C.wedgeLogRatio i) = C.outwardMean i.castSucc := by
  rw [W.normalizedMean_split, W.wedge.width_mul_exp_wedgeLogRatio, sub_self, exp_zero,
    one_mul, C.outwardMean_castSucc, W.labels.upper_wedge_mean W.upper_zero]

def outwardWedge : C.OutwardVariation i.castSucc where
  base := C.wedgeLogRatio i
  H t := C.h i.castSucc * normalizedMean C i t
  Z t := C.h i.castSucc • W.normalizedTerminal t
  H_base := W.normalizedMean_base
  Z_base := by rw [W.normalizedTerminal_base, C.width_smul_wedgeVector W.wedge.internal.1]

@[simp] theorem outwardWedge_base : W.outwardWedge.base = C.wedgeLogRatio i := rfl

theorem outwardWedge_H (t : ℝ) :
    W.outwardWedge.H t =
      C.h i.castSucc * levelSign C i.castSucc + C.h i.castSucc * exp t * (-levelSign C i.succ) +
        exp (t - C.wedgeLogRatio i) * C.outwardMean i.succ :=
  W.normalizedMean_split t

theorem outwardWedge_Z (t : ℝ) :
    let A := C.pos (tag i.castSucc upper)
    W.outwardWedge.Z t = A - levelMidpoint C i.castSucc +
      exp (t - C.wedgeLogRatio i) •
        rotateVector (W.angle t - C.meanRailAngle i) (C.pos .sink - A) := by
  have hi := W.wedge.internal.1
  have ht : C.h i.castSucc • (!₂[-sin (C.phiIn i), cos (C.phiIn i)] : Pt) =
      C.pos (tag i.castSucc upper) - levelMidpoint C i.castSucc := by
    rw [C.upper_entrance_tip hi, add_sub_cancel_left]
  change C.h i.castSucc • W.normalizedTerminal t = _
  rw [normalizedTerminal, wedgeTerminal_eq_rotateVector, W.base, smul_add, ht,
    smul_comm (C.h i.castSucc), ← rotateVector_smul, smul_sub, ht,
    C.width_smul_wedgeVector hi, outwardVector, sub_sub_sub_cancel_right]

theorem smooth_outwardWedge : W.outwardWedge.Smooth := by
  have hw : ContDiffAt ℝ 2 W.angle (C.wedgeLogRatio i) := W.smooth.of_le (by simp)
  have hz : ContDiffAt ℝ 2 W.normalizedTerminal (C.wedgeLogRatio i) :=
    contDiffAt_wedgeTerminal hw _ _ _
  exact ⟨contDiffAt_const.mul (contDiffAt_const.add (contDiff_exp.contDiffAt.mul
    contDiffAt_const)), (contDiffAt_const (c := C.h i.castSucc)).smul hz⟩

theorem sideExcess_outwardWedge (k : ℝ) :
    sideExcess k W.outwardWedge.H W.outwardWedge.Z =
      fun t => C.h i.castSucc * sideExcess k (normalizedMean C i) W.normalizedTerminal t := by
  funext t
  change k * (C.h i.castSucc * normalizedMean C i t) - C.h i.castSucc * x (W.normalizedTerminal t) =
    C.h i.castSucc * (k * normalizedMean C i t - x (W.normalizedTerminal t))
  rw [mul_sub, mul_left_comm k]

theorem positiveAtStationary_outwardWedge {k : ℝ}
    (hp : let J := sideExcess k (normalizedMean C i) W.normalizedTerminal
          deriv J (C.wedgeLogRatio i) = 0 → 0 < deriv (deriv J) (C.wedgeLogRatio i)) :
    W.outwardWedge.PositiveAtStationary k := by
  have hh := W.wedge.widths_pos.1
  rw [OutwardVariation.PositiveAtStationary, W.outwardWedge_base, W.sideExcess_outwardWedge,
    deriv_const_mul_field', deriv_const_mul_field', mul_eq_zero, or_iff_right hh.ne']
  exact fun h => mul_pos hh (hp h)

end WedgeOpening

end DiskChain
end DelaunayStretch
