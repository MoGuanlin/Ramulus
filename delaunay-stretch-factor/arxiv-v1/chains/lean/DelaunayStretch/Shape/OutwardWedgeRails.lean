module

public import DelaunayStretch.Shape.OutwardWedgeRedraw
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Real Set Side SignedCircleCosts
open scoped Topology

variable {n : ℕ} {C D : DiskChain n} {i : Fin (n + 1)}
  {W : C.WedgeOpening i} {t : ℝ} {e : Pt ≃ᵃⁱ[ℝ] Pt}

theorem upper_wedge_turn_iff_mean (hz : D.rail i upper = 0) {μ ν : ℝ} :
    D.phiOut i - D.phiIn i = μ * sin (D.thetaIn i) - ν * sin (D.thetaOut i) ↔
      (D.disk i).radius * D.meanRailAngle i = D.h i.castSucc * μ + D.h i.succ * (-ν) := by
  rw [(D.diskGates i).turn_iff_rail_difference, hz, ← opposite_upper, D.rail_opposite_eq i hz]
  constructor <;> intro h <;> linarith only [h]

namespace WedgeOpening

structure AlignedRedraw (W : C.WedgeOpening i) (D : DiskChain n) (t : ℝ)
    (e : Pt ≃ᵃⁱ[ℝ] Pt) : Prop where
  entrance : ∀ s, D.pos (tag i.castSucc s) = e (C.pos (tag i.castSucc s))
  incident : D.disk i = (W.redraw t).map e
  exterior : C.OutwardSimilarity D i.succ (W.similarity t) e

namespace AlignedRedraw

variable (hr : W.AlignedRedraw D t e)
include hr

theorem h_entrance : D.h i.castSucc = C.h i.castSucc := by
  rw [h, h, g, g, hr.entrance, hr.entrance, e.dist_map]

theorem h_exit : D.h i.succ = C.h i.castSucc * exp t := by
  rw [hr.exterior.h_eq _ le_rfl, W.similarity_width]

theorem upper_zero : D.rail i upper = 0 := by
  rw [D.rail_eq_zero_iff, hr.entrance, hr.exterior.pos _ le_rfl, W.similarity_upper]

theorem outwardVector :
    D.outwardVector i.castSucc = e.linearIsometryEquiv (W.outwardWedge.Z t) := by
  have hm : levelMidpoint D i.castSucc = e (levelMidpoint C i.castSucc) := by
    rw [levelMidpoint, hr.entrance, hr.entrance]
    exact (e.toAffineEquiv.map_midpoint _ _).symm
  rw [DiskChain.outwardVector, hr.exterior.sink, hm, ← W.similarity_sink]
  exact (e.map_vsub _ _).symm

section Opening

variable (ht : W.angle t ∈ Ioo 0 π)
include ht

theorem meanRailAngle : D.meanRailAngle i = W.angle t := by
  rw [← D.wedge_tip_angle i hr.upper_zero, opposite_upper, hr.entrance, hr.entrance,
    hr.exterior.pos _ le_rfl]
  exact (e.toAffineIsometry.angle_map _ _ _).trans (W.tip_angle ht)

theorem radius : (D.disk i).radius =
    Wedge.radius (2 * C.h i.castSucc) (2 * (C.h i.castSucc * exp t)) (W.angle t) := by
  rw [hr.incident]
  exact W.redraw_radius ht

theorem incident_turn_iff_chord :
    D.phiOut i - D.phiIn i =
        levelSign C i.castSucc * sin (D.thetaIn i) - levelSign C i.succ * sin (D.thetaOut i) ↔
      WedgeCurvature.chord (exp (-t)) (W.angle t) =
        levelSign C i.castSucc * exp (-t) + (-levelSign C i.succ) := by
  have hu := mul_pos W.wedge.widths_pos.1 (exp_pos t)
  rw [upper_wedge_turn_iff_mean hr.upper_zero, hr.meanRailAngle ht, hr.radius ht,
    hr.h_entrance, hr.h_exit, Wedge.radius_mul_iff_chord hu,
    mul_div_cancel_left₀ _ W.wedge.widths_pos.1.ne', one_div, ← exp_neg]

end Opening

theorem outwardTurns_iff :
    D.OutwardTurns (levelSign C) i.castSucc ↔
      D.phiOut i - D.phiIn i =
        levelSign C i.castSucc * sin (D.thetaIn i) - levelSign C i.succ * sin (D.thetaOut i) := by
  rw [outwardTurns_castSucc_iff (D.diskGates i), hr.exterior.outwardTurns_iff,
    and_iff_left (W.labels.fractionTurns.outwardTurns _)]

theorem outwardMean_iff :
    D.outwardMean i.castSucc = W.outwardWedge.H t ↔ D.OutwardTurns (levelSign C) i.castSucc := by
  rw [hr.outwardTurns_iff, upper_wedge_turn_iff_mean hr.upper_zero, D.outwardMean_castSucc,
    hr.exterior.outwardMean, W.similarity_scale, W.outwardWedge_H, add_left_inj,
    hr.h_entrance, hr.h_exit]

theorem realizes_iff_chord (ht : W.angle t ∈ Ioo 0 π) :
    W.outwardWedge.Realizes D t e.linearIsometryEquiv ↔
      WedgeCurvature.chord (exp (-t)) (W.angle t) =
        levelSign C i.castSucc * exp (-t) + (-levelSign C i.succ) := by
  rw [← hr.incident_turn_iff_chord ht, ← hr.outwardTurns_iff]
  exact ⟨fun h => h.turns, fun h => ⟨h, hr.outwardMean_iff.mpr h, hr.outwardVector⟩⟩

end AlignedRedraw

variable (W)

theorem eventually_realizes_outwardWedge :
    ∀ᶠ t in 𝓝 (C.wedgeLogRatio i), ∀ (D : DiskChain n) (e : Pt ≃ᵃⁱ[ℝ] Pt),
      W.AlignedRedraw D t e → W.outwardWedge.Realizes D t e.linearIsometryEquiv := by
  filter_upwards [W.eventually_angle, W.near] with t ht he D e hr
  exact (hr.realizes_iff_chord ht).mpr he.2

end WedgeOpening

end DelaunayStretch.DiskChain
