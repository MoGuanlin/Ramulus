module

public import DelaunayStretch.UpperBound.SignedCircleCosts.OutwardBlocks
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set Side Ladder

variable {n : ℕ} {A : DiskChain n} {c : Fin (n + 1)} {a φ b ψ : ℝ}

def midpointDistance (A : DiskChain n) (c : Fin (n + 1)) : ℝ :=
  dist (levelMidpoint A c.castSucc) (levelMidpoint A c.succ)

theorem midpointDistance_pos_of_width_eq (hw : A.h c.castSucc = A.h c.succ) :
    0 < midpointDistance A c := by
  obtain ⟨hl, hr⟩ := center_between_midpoints_of_width_eq hw
  exact dist_pos.mpr fun h => (hl.trans hr).ne (congrArg x h)

def parallelRail (h ℓ : ℝ) : ℝ :=
  let q := ℓ / (2 * h)
  2 * h * √(1 + q ^ 2) * arctan q

@[simp] theorem parallelRail_zero (h : ℝ) : parallelRail h 0 = 0 := by
  simp [parallelRail]

theorem GateAt.normal_eq_of_width_pos {j : Fin (n + 2)} {O : Disk}
    (g : GateAt A j O a φ) (hp : 0 < A.h j) :
    A.normal j = !₂[cos φ, sin φ] := by
  cases j using Fin.cases with
  | zero => simp [DiskChain.h] at hp
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [DiskChain.h] at hp
    | cast k => exact g.normal_eq

namespace DiskGates

variable (g : DiskGates A c a φ b ψ)
include g

theorem eligible_iff :
    A.Eligible c ↔ 0 < A.h c.castSucc ∧ A.h c.castSucc = A.h c.succ ∧ ψ = φ := by
  constructor
  · rintro ⟨h₀, _, hw, hn⟩
    have hp : 0 < A.h c.castSucc := by
      obtain ⟨k, rfl⟩ := c.eq_succ_of_ne_zero h₀
      rw [Fin.castSucc_succ]
      exact half_pos (A.g_pos k)
    rw [g.entrance.normal_eq_of_width_pos hp,
      g.exit.normal_eq_of_width_pos (hp.trans_eq hw)] at hn
    exact ⟨hp, hw, injOn_sin (abs_le.mp g.exit.forward.le)
      (abs_le.mp g.entrance.forward.le) (congrArg y hn.symm)⟩
  · rintro ⟨hp, hw, rfl⟩
    have hq := hp.trans_eq hw
    refine ⟨?_, ?_, hw, (g.entrance.normal_eq_of_width_pos hp).trans
      (g.exit.normal_eq_of_width_pos hq).symm⟩
    · rintro rfl
      simp [DiskChain.h] at hp
    · rintro rfl
      simp [DiskChain.h] at hq

variable (he : A.Eligible c)
include he

theorem eligible_entrance : a ∈ Ioo 0 (π / 2) := by
  obtain ⟨hp, hw, _⟩ := g.eligible_iff.mp he
  refine ⟨g.entrance.gate.angle.1.lt_of_ne ?_, g.acute_of_width_le hw.le⟩
  rintro rfl
  rw [← g.entrance.width_eq] at hp
  simp [halfWidth] at hp

private theorem eligible_displacement_radial :
    levelMidpoint A c.succ - levelMidpoint A c.castSucc =
      (2 * ((A.disk c).radius * cos a)) • (!₂[cos φ, sin φ] : Pt) := by
  obtain ⟨_, hw, hd⟩ := g.eligible_iff.mp he
  rw [g.midpoint_displacement, hd, g.width_eq_iff.mp hw, cos_pi_sub, ← sub_smul,
    smul_smul, sub_neg_eq_add, ← two_mul, mul_left_comm]

theorem eligible_midpointDistance :
    midpointDistance A c = 2 * ((A.disk c).radius * cos a) := by
  have hc := cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans (g.eligible_entrance he).1,
      (g.eligible_entrance he).2⟩
  have hn : ‖(!₂[cos φ, sin φ] : Pt)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow]
    exact cos_sq_add_sin_sq φ
  rw [midpointDistance, dist_comm, dist_eq_norm, g.eligible_displacement_radial he,
    norm_smul, hn, mul_one, Real.norm_eq_abs,
    abs_of_pos (mul_pos zero_lt_two (mul_pos (A.disk c).radius_pos hc))]

theorem eligible_displacement :
    levelMidpoint A c.succ - levelMidpoint A c.castSucc =
      midpointDistance A c • (!₂[cos φ, sin φ] : Pt) := by
  rw [g.eligible_midpointDistance he, g.eligible_displacement_radial he]

theorem eligible_tip_displacement (s : Side) :
    A.pos (tag c.succ s) - A.pos (tag c.castSucc s) =
      midpointDistance A c • (!₂[cos φ, sin φ] : Pt) := by
  obtain ⟨_, hw, hd⟩ := g.eligible_iff.mp he
  rw [← g.eligible_displacement he, ← g.exit.tips, ← g.entrance.tips,
    g.exit.midpoint_eq, g.entrance.midpoint_eq, hd, g.width_eq_iff.mp hw]
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [tip, chordPoint, halfWidth, sin_pi_sub]

theorem eligible_center :
    (A.disk c).center = midpoint ℝ (levelMidpoint A c.castSucc) (levelMidpoint A c.succ) := by
  obtain ⟨_, hw, hd⟩ := g.eligible_iff.mp he
  rw [g.entrance.midpoint_eq_sub, g.exit.midpoint_eq_sub, hd, g.width_eq_iff.mp hw,
    cos_pi_sub, mul_neg, neg_smul, sub_neg_eq_add, midpoint_sub_add]

theorem eligible_ratio :
    midpointDistance A c / (2 * A.h c.castSucc) = cot a := by
  rw [g.eligible_midpointDistance he, ← g.entrance.width_eq, halfWidth,
    mul_div_mul_left _ _ two_ne_zero, mul_div_mul_left _ _ (A.disk c).radius_pos.ne',
    cot_eq_cos_div_sin]

private theorem eligible_arctan :
    arctan (midpointDistance A c / (2 * A.h c.castSucc)) = π / 2 - a := by
  obtain ⟨ha, ha'⟩ := g.eligible_entrance he
  have ht : cot a = tan (π / 2 - a) := by
    rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub, cot_eq_cos_div_sin]
  rw [g.eligible_ratio he, ht, arctan_tan
    ((neg_lt_zero.mpr pi_div_two_pos).trans (sub_pos.mpr ha')) (sub_lt_self _ ha)]

theorem eligible_opening :
    b - a = 2 * arctan (midpointDistance A c / (2 * A.h c.castSucc)) := by
  rw [g.eligible_arctan he, g.width_eq_iff.mp he.2.2.1]
  ring

theorem eligible_radius :
    (A.disk c).radius = A.h c.castSucc *
      √(1 + (midpointDistance A c / (2 * A.h c.castSucc)) ^ 2) := by
  let q := midpointDistance A c / (2 * A.h c.castSucc)
  have hp : 0 < √(1 + q ^ 2) := sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  have hc : sin a = 1 / √(1 + q ^ 2) := by
    rw [← cos_arctan, show arctan q = _ from g.eligible_arctan he, cos_pi_div_two_sub]
  change _ = A.h c.castSucc * √(1 + q ^ 2)
  rw [← g.entrance.width_eq, halfWidth, hc, mul_assoc, one_div, inv_mul_cancel₀ hp.ne', mul_one]

theorem eligible_rail (s : Side) :
    A.rail c s = parallelRail (A.h c.castSucc) (midpointDistance A c) := by
  have hm : A.rail c s = (A.disk c).radius * (b - a) := by
    cases s <;> simp only [g.rail_upper, g.rail_lower, (g.eligible_iff.mp he).2.2,
      sub_self, sub_zero, add_zero]
  rw [hm, g.eligible_radius he, g.eligible_opening he, parallelRail]
  ring

end DiskGates

theorem d_eq_of_eligible (he : A.Eligible c) : A.d c.succ = A.d c.castSucc := by
  obtain ⟨a, φ, b, ψ, g⟩ := exists_diskGates A c
  rw [A.d_succ, g.eligible_rail he, g.eligible_rail he, sub_self, add_zero]

theorem levelSign_eq_of_eligible (he : A.Eligible c) :
    levelSign A c.succ = levelSign A c.castSucc := by
  rw [levelSign, levelSign, d_eq_of_eligible he, he.2.2.1]

namespace DiskGates

variable (g : DiskGates A c a φ b ψ) (he : A.Eligible c)
include g he

theorem eligible_terminal_vector :
    A.pos .sink - A.pos .source =
      (levelMidpoint A c.castSucc - A.pos .source) +
        midpointDistance A c • (!₂[cos φ, sin φ] : Pt) +
      (A.pos .sink - levelMidpoint A c.succ) := by
  rw [← g.eligible_displacement he, sub_add_sub_cancel', sub_add_sub_cancel']

end DiskGates

end DelaunayStretch.SignedCircleCosts
