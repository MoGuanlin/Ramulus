module

public import DelaunayDirect.LowerGP.PlanarStep
public import DelaunayDirect.LowerNumericInterface
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

structure OrdinaryStep (R : ODERootData) (h ℓ L z : ℝ) : Prop where
  phase : z ∈ Icc (-R.D) R.p
  length : L ∈ Icc ℓ 2
  mesh : h ∈ Ioo 0 (ℓ / 4)

namespace OrdinaryStep

def param (R : ODERootData) (z : ℝ) : ℝ := arcsin (R.sigma z)

def phaseInc (R : ODERootData) (h L z : ℝ) : ℝ :=
  R.sigma z * loss h L (param R z) / L

def Accepts (R : ODERootData) (h L z : ℝ) : Prop :=
  z < R.p ∧ z + phaseInc R h L z ≤ R.p

def side (h r : ℝ) : Side := if r < 2 * h then .B else .A

theorem side_of_lt {h r : ℝ} (hr : r < 2 * h) : side h r = .B := ite_eq_left hr

theorem side_of_le {h r : ℝ} (hr : 2 * h ≤ r) : side h r = .A := ite_eq_right (not_lt.mpr hr)

theorem cos_param (R : ODERootData) (z : ℝ) :
    cos (param R z) = ODE.c (R.sigma z) := cos_arcsin _

variable {R : ODERootData} {h ℓ L z : ℝ} (S : OrdinaryStep R h ℓ L z)
local notation "a" => param R z
local notation "L'" => nextLength h L a
local notation "Δz" => phaseInc R h L z
include S

theorem scale_pos : 0 < ℓ := by linarith only [S.mesh.1, S.mesh.2]

theorem sin_param : sin a = R.sigma z := by
  obtain ⟨h₀, h₁⟩ := R.state z S.phase
  exact sin_arcsin (neg_one_lt_zero.trans h₀).le h₁.le

theorem param_mem : a ∈ Ioo 0 (π / 2) :=
  ⟨arcsin_pos.mpr (R.state z S.phase).1, arcsin_lt_pi_div_two.mpr (R.state z S.phase).2⟩

theorem step : Step h L a :=
  ⟨S.mesh.1, by linarith only [S.mesh.1, S.mesh.2, S.length.1], S.param_mem.1, S.param_mem.2.le⟩

theorem fraction_mem : loss h L a / L ∈ Ioo 0 (1 / 2) := by
  refine ⟨div_pos S.step.loss_mem.1 S.step.length_pos, (div_lt_iff₀ S.step.length_pos).mpr ?_⟩
  linarith only [S.step.loss_mem.2, S.mesh.2, S.length.1, S.step.length_pos]

theorem half_lt_nextLength : L / 2 < L' := by
  have hu := (div_lt_iff₀ S.step.length_pos).mp S.fraction_mem.2
  rw [loss] at hu
  linarith only [hu]

theorem log_le_two_mul_fraction : log (L / L') ≤ 2 * (loss h L a / L) := by
  calc
    _ ≤ L / L' - 1 := log_le_sub_one_of_pos (div_pos S.step.length_pos S.step.nextLength_pos)
    _ = loss h L a / L' := div_sub_one S.step.nextLength_pos.ne'
    _ ≤ loss h L a / (L / 2) := div_le_div_of_nonneg_left S.step.loss_mem.1.le
      (half_pos S.step.length_pos) S.half_lt_nextLength.le
    _ = _ := by rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc]

theorem fraction_le (C : DirectLowerNumericCert R) : loss h L a / L ≤ Δz / 0.55 := by
  rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 0.55), phaseInc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (C.sigma_bounds z S.phase).1.le S.fraction_mem.1.le

theorem log_le (C : DirectLowerNumericCert R) : log (L / L') ≤ 2 * Δz / 0.55 := by
  rw [mul_div_assoc]
  exact S.log_le_two_mul_fraction.trans (mul_le_mul_of_nonneg_left (S.fraction_le C) zero_le_two)

theorem mul_phaseInc : L * Δz = R.sigma z * loss h L a :=
  mul_div_cancel₀ _ S.step.length_pos.ne'

theorem phaseInc_pos : 0 < Δz :=
  div_pos (mul_pos (R.state z S.phase).1 S.step.loss_mem.1) S.step.length_pos

theorem phaseInc_le : Δz ≤ h / ℓ := by
  have hx := mul_le_of_le_one_left S.step.loss_mem.1.le (R.state z S.phase).2.le
  exact div_le_div₀ S.mesh.1.le (hx.trans S.step.loss_mem.2.le) S.scale_pos S.length.1

theorem cos_param_lower (C : DirectLowerNumericCert R) : √(1 - 0.89 ^ 2) ≤ cos a := by
  rw [param, cos_arcsin]
  exact sqrt_le_sqrt (sub_le_sub_left
    (pow_le_pow_left₀ (R.state z S.phase).1.le (C.sigma_bounds z S.phase).2.le 2) _)

theorem phaseInc_lower (C : DirectLowerNumericCert R) :
    0.55 * √(1 - 0.89 ^ 2) * h / 2 ≤ Δz := by
  have hx := (R.state z S.phase).1.le
  refine div_le_div₀ (mul_nonneg hx S.step.loss_mem.1.le) ?_ S.step.length_pos S.length.2
  rw [mul_assoc, mul_comm _ h]
  refine mul_le_mul (C.sigma_bounds z S.phase).1.le ?_ (mul_nonneg S.mesh.1.le (sqrt_nonneg _)) hx
  exact (mul_le_mul_of_nonneg_left (S.cos_param_lower C) S.mesh.1.le).trans
    S.step.mul_cos_lt_loss.le

theorem accepts_iff : Accepts R h L z ↔ z + Δz ≤ R.p :=
  ⟨And.right, fun hp => ⟨(lt_add_of_pos_right z S.phaseInc_pos).trans_le hp, hp⟩⟩

theorem next_phase_mem (hp : Accepts R h L z) : z + Δz ∈ Icc (-R.D) R.p :=
  ⟨S.phase.1.trans (le_add_of_nonneg_right S.phaseInc_pos.le), hp.2⟩

theorem gap_of_reject (hp : ¬ Accepts R h L z) : R.p - z ∈ Ico 0 (h / ℓ) := by
  have ht := lt_of_not_ge (mt S.accepts_iff.mpr hp)
  exact ⟨sub_nonneg.mpr S.phase.2, (sub_lt_iff_lt_add'.mpr ht).trans_le S.phaseInc_le⟩

variable {H : Ends ℝ}
local notation "m" => side h (H.slack L)
local notation "H'" => H.advance m h

theorem slack_change_of_lt (hr : H.slack L < 2 * h) :
    (H').slack L' - H.slack L ∈ Ioo 0 h := by
  rw [Ends.slack_advance, side_of_lt hr, Side.sign, one_mul]
  exact ⟨sub_pos.mpr S.step.loss_mem.2, sub_lt_self _ S.step.loss_mem.1⟩

theorem slack_change_of_le (hr : 2 * h ≤ H.slack L) :
    (H').slack L' - H.slack L ∈ Ioo (-(2 * h)) (-h) := by
  rw [Ends.slack_advance, side_of_le hr, Side.sign, neg_one_mul]
  exact ⟨by linarith only [S.step.loss_mem.2], sub_lt_self _ S.step.loss_mem.1⟩

theorem slack_mem (hr : H.slack L ∈ Ico 0 (3 * h)) : (H').slack L' ∈ Ico 0 (3 * h) := by
  rcases lt_or_ge (H.slack L) (2 * h) with ht | ht
  · obtain ⟨hl, hu⟩ := S.slack_change_of_lt ht
    exact ⟨by linarith only [hr.1, hl], by linarith only [ht, hu]⟩
  · obtain ⟨hl, hu⟩ := S.slack_change_of_le ht
    exact ⟨by linarith only [ht, hl], by linarith only [hr.2, hu, S.mesh.1]⟩

end OrdinaryStep

end DelaunayDirect.LowerGP
