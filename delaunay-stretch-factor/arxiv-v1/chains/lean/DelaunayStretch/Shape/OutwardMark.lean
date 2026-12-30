module

public import DelaunayStretch.Shape.BudgetSecondVariation
public import DelaunayStretch.UpperBound.SignedCircleCosts.RailCurvature
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Side SignedCircleCosts
open scoped Topology

variable {n m : ℕ} {C D : DiskChain n} {i : Fin (n + 1)} {δ k : ℝ}
  {marks : Finset (Fin (n + 1))}

namespace Eligible

variable (he : C.Eligible i)
include he

theorem outwardMean_eq :
    C.outwardMean i.castSucc =
      parallelRail (C.h i.castSucc) (midpointDistance C i) + C.outwardMean i.succ := by
  rw [C.outwardMean_castSucc, ← C.mean_rail_eq, he.rail_eq, he.rail_eq, add_self_div_two]

theorem outwardVector_eq :
    C.outwardVector i.castSucc =
      midpointDistance C i • C.normal i.castSucc + C.outwardVector i.succ := by
  rw [C.outwardVector_castSucc, he.midpoint_displacement]

def outwardMark : C.OutwardVariation i.castSucc where
  base := midpointDistance C i
  H ℓ := parallelRail (C.h i.castSucc) ℓ + C.outwardMean i.succ
  Z ℓ := ℓ • C.normal i.castSucc + C.outwardVector i.succ
  H_base := he.outwardMean_eq.symm
  Z_base := he.outwardVector_eq.symm

@[simp] theorem outwardMark_base : he.outwardMark.base = midpointDistance C i := rfl

theorem outwardMark_H (ℓ : ℝ) :
    he.outwardMark.H ℓ = parallelRail (C.h i.castSucc) ℓ + C.outwardMean i.succ := rfl

theorem outwardMark_Z (ℓ : ℝ) :
    he.outwardMark.Z ℓ = ℓ • C.normal i.castSucc + C.outwardVector i.succ := rfl

theorem outwardMark_Z_add (δ : ℝ) :
    he.outwardMark.Z (midpointDistance C i + δ) =
      C.outwardVector i.castSucc + δ • C.normal i.castSucc := by
  rw [he.outwardMark_Z, he.outwardVector_eq, add_smul, add_right_comm]

theorem smooth_outwardMark : he.outwardMark.Smooth :=
  ⟨((contDiff_parallelRail _).contDiffAt.of_le (by simp)).add contDiffAt_const,
    (contDiffAt_id.smul_const _).add contDiffAt_const⟩

theorem outwardMark_curvature (hk : 0 < k) :
    let V := he.outwardMark
    let Q := deriv (deriv (sideExcess k V.H V.Z)) V.base
    Q = k * deriv (deriv (parallelRail (C.h i.castSucc))) V.base ∧ 0 < Q := by
  apply mark_curvature (C := x (C.normal i.castSucc)) he.h_pos he.midpointDistance_pos hk
  · filter_upwards with ℓ
    rw [he.outwardMark_H, he.outwardMark_H]
    ring
  · filter_upwards with ℓ
    rw [he.outwardMark_Z, he.outwardMark_Z]
    change ℓ * x (C.normal i.castSucc) + x (C.outwardVector i.succ) =
      midpointDistance C i * x (C.normal i.castSucc) + x (C.outwardVector i.succ) + _
    ring

theorem positiveAtStationary_outwardMark (hk : 0 < k) :
    he.outwardMark.PositiveAtStationary k :=
  fun _ => (he.outwardMark_curvature hk).2

theorem outwardTurns_iff_of_eligible (hd : D.Eligible i) :
    D.OutwardTurns (levelSign C) i.castSucc ↔ D.OutwardTurns (levelSign C) i.succ := by
  rw [outwardTurns_castSucc_iff (D.diskGates i), (D.diskGates i).turn_iff_rail_difference,
    hd.rail_eq, hd.rail_eq, levelSign_eq_of_eligible he, hd.2.2.1, sub_self, sub_self,
    and_iff_right rfl]

end Eligible

structure OutwardMarkTranslation (C D : DiskChain n) (i : Fin (n + 1))
    (δ : ℝ) (e : Pt ≃ᵃⁱ[ℝ] Pt) : Prop where
  direct : LinearEquiv.det e.linear = 1
  entrance : ∀ s, D.pos (tag i.castSucc s) = e (C.pos (tag i.castSucc s))
  shifted : ∀ l, i.castSucc < l → ∀ s,
    D.pos (tag l s) = e (C.markShift i δ (C.pos (tag l s)))
  exterior : ∀ j, i < j → D.disk j = (C.disk j).map ((C.markShift i δ).trans e)

namespace OutwardMarkTranslation

variable {e : Pt ≃ᵃⁱ[ℝ] Pt} (ht : C.OutwardMarkTranslation D i δ e)
include ht

theorem eligible (he : C.Eligible i) : D.Eligible i := by
  refine (D.eligible_iff_formalChord i).mpr ⟨he.1, he.2.1, ?_⟩
  have hq : ∀ p q, e p - e q = e.linearIsometryEquiv (p - q) :=
    fun p q => (e.map_vsub p q).symm
  rw [formalChord, formalChord, ht.entrance, ht.entrance, ht.shifted _ i.castSucc_lt_succ,
    ht.shifted _ i.castSucc_lt_succ, hq, hq, C.markShift_apply, C.markShift_apply,
    add_sub_add_right_eq_sub]
  exact congrArg e.linearIsometryEquiv ((C.eligible_iff_formalChord i).mp he).2.2

theorem h_eq {l : Fin (n + 2)} (hl : i.castSucc ≤ l) : D.h l = C.h l := by
  rw [h, h, g, g]
  rcases hl.eq_or_lt with rfl | hlt
  · rw [ht.entrance, ht.entrance, e.dist_map]
  · rw [ht.shifted _ hlt, ht.shifted _ hlt, e.dist_map, (C.markShift i δ).dist_map]

theorem midpointDistance_eq (he : C.Eligible i) (hp : 0 < midpointDistance C i + δ) :
    midpointDistance D i = midpointDistance C i + δ := by
  rw [← (ht.eligible he).dist_tips upper, ht.entrance, ht.shifted _ i.castSucc_lt_succ,
    e.dist_map, he.dist_markShift_exit, abs_of_pos hp]

theorem rail_eq {j : Fin (n + 1)} (hj : i < j) (s : Side) : D.rail j s = C.rail j s :=
  C.rail_eq_of_rigid D j j s (e := (C.markShift i δ).trans e) ht.direct
    (ht.exterior j hj) (ht.shifted _ (Fin.castSucc_lt_castSucc_iff.mpr hj) s)
    (ht.shifted _ (Fin.castSucc_lt_succ_iff.mpr hj.le) s)

theorem outwardTurns (he : C.Eligible i) (hc : C.OutwardTurns (levelSign C) i.succ) :
    D.OutwardTurns (levelSign C) i.castSucc := by
  rw [he.outwardTurns_iff_of_eligible (ht.eligible he)]
  apply hc.of_scaled_rails (r := 1)
  · intro l hl
    rw [one_mul, ht.h_eq (i.castSucc_lt_succ.le.trans hl)]
  · intro j hj s
    rw [one_mul, ht.rail_eq (Fin.succ_lt_succ_iff.mp hj)]

theorem outwardMean (he : C.Eligible i) (hp : 0 < midpointDistance C i + δ) :
    D.outwardMean i.castSucc = he.outwardMark.H (midpointDistance C i + δ) := by
  have hm : D.outwardMean i.succ = 1 * C.outwardMean i.succ := by
    apply outwardMean_of_scaled_rails
    intro j hj s
    rw [one_mul, ht.rail_eq (Fin.succ_lt_succ_iff.mp hj)]
  rw [(ht.eligible he).outwardMean_eq, ht.midpointDistance_eq he hp,
    ht.h_eq le_rfl, hm, one_mul, he.outwardMark_H]

theorem outwardVector (he : C.Eligible i) :
    D.outwardVector i.castSucc =
      e.linearIsometryEquiv (he.outwardMark.Z (midpointDistance C i + δ)) := by
  have hs : D.pos .sink = e (C.markShift i δ (C.pos .sink)) := by
    simpa only [tag_last] using ht.shifted _ i.castSucc_lt_last upper
  have hm : levelMidpoint D i.castSucc = e (levelMidpoint C i.castSucc) := by
    rw [levelMidpoint, ht.entrance, ht.entrance]
    exact (e.toAffineEquiv.map_midpoint _ _).symm
  rw [he.outwardMark_Z_add, DiskChain.outwardVector, DiskChain.outwardVector,
    hs, hm, ← add_sub_right_comm, ← C.markShift_apply]
  exact (e.map_vsub _ _).symm

theorem realizes (he : C.Eligible i) (hc : C.OutwardTurns (levelSign C) i.succ)
    (hp : 0 < midpointDistance C i + δ) :
    he.outwardMark.Realizes D (midpointDistance C i + δ) e.linearIsometryEquiv :=
  ⟨ht.outwardTurns he hc, ht.outwardMean he hp, ht.outwardVector he⟩

end OutwardMarkTranslation

end DelaunayStretch.DiskChain
