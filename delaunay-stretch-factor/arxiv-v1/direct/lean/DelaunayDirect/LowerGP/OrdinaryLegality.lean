module

public import DelaunayDirect.LowerGP.OrdinaryEstimates
public import DelaunayDirect.LowerGP.OrdinaryPath
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

variable {R : ODERootData}

namespace OrdinaryStep

variable {h ℓ L z : ℝ} (S : OrdinaryStep R h ℓ L z)
local notation "a" => param R z
local notation "d" => turn h L a
local notation "Δz" => phaseInc R h L z
local notation "b" => param R (z + Δz)
include S

theorem phaseInterval_subset (hp : Accepts R h L z) : Icc z (z + Δz) ⊆ Icc (-R.D) R.p :=
  Icc_subset_Icc S.phase.1 hp.2

theorem sin_next_param (hp : Accepts R h L z) : sin b = R.sigma (z + Δz) := by
  obtain ⟨hl, hu⟩ := R.state _ (S.next_phase_mem hp)
  exact sin_arcsin (neg_one_lt_zero.trans hl).le hu.le

theorem exists_sin_gap_eq (hp : Accepts R h L z) :
    ∃ t ∈ Ioo z (z + Δz),
      sin b - sin (a - d) = (1 + ODE.G R.U_star t (R.sigma t)) * Δz := by
  have hsub := S.phaseInterval_subset hp
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope R.sigma
    (fun u => ODE.G R.U_star u (R.sigma u)) (lt_add_of_pos_right z S.phaseInc_pos)
    (fun u hu => (R.ode u (hsub hu)).continuousAt.continuousWithinAt)
    (fun u hu => R.ode u (hsub (Ioo_subset_Icc_self hu)))
  refine ⟨t, ht, ?_⟩
  rw [add_sub_cancel_left] at he
  rw [S.sin_next_param hp, S.sin_param_sub_turn, add_mul, one_mul,
    (eq_div_iff S.phaseInc_pos.ne').mp he, sub_sub_eq_add_sub, add_comm _ Δz, add_sub_assoc]

variable (C : DirectLowerNumericCert R)
include C

theorem sin_gap_mem (hp : Accepts R h L z) : sin b - sin (a - d) ∈ Ioo 0 Δz := by
  obtain ⟨t, ht, he⟩ := S.exists_sin_gap_eq hp
  have ht' := S.phaseInterval_subset hp (Ioo_subset_Icc_self ht)
  rw [he]
  exact ⟨mul_pos (C.one_add_G_pos ht') S.phaseInc_pos,
    mul_lt_of_lt_one_left S.phaseInc_pos (add_lt_of_neg_right _ (C.speed_bounds t ht').2)⟩

theorem next_param_mem (hp : Accepts R h L z) : b ∈ Ioo (a - d) a := by
  have hd : a - d ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans S.step.sub_turn_mem.1.le, S.step.sub_turn_mem.2.le⟩
  have hb : b ∈ Icc (-(π / 2)) (π / 2) := arcsin_mem_Icc _
  obtain ⟨hl, hu⟩ := S.sin_gap_mem C hp
  refine ⟨(strictMonoOn_sin.lt_iff_lt hd hb).mp (sub_pos.mp hl),
    (strictMonoOn_sin.lt_iff_lt hb (arcsin_mem_Icc _)).mp ?_⟩
  rw [S.sin_param_sub_turn, sub_lt_comm, sub_lt_sub_iff_right] at hu
  exact hu.trans_eq S.sin_param.symm

theorem sigma_div_length_lt (hp : Accepts R h L z) :
    R.sigma z / L < R.sigma (z + Δz) / nextLength h L a := by
  have hs := sub_pos.mp (S.sin_gap_mem C hp).1
  rw [S.sin_next_param hp] at hs
  rw [div_lt_div_iff₀ S.step.length_pos S.step.nextLength_pos, mul_comm (R.sigma z),
    ← S.sin_param, S.step.nextLength_mul_sin, mul_comm _ L]
  exact mul_lt_mul_of_pos_left hs S.step.length_pos

end OrdinaryStep

open OrdinaryStep

namespace OrdinaryRun.Valid

variable {B : OrdinaryRun R} {ℓ₀ : ℝ} (V : B.Valid ℓ₀) {i : ℕ}
local notation "a" => param R (B.phase i)
local notation "d" => turn B.h (B.length i) a
include V

theorem param_succ_mem (hi : i < B.stop) : param R (B.phase (i + 1)) ∈ Ioo (a - d) a :=
  (V.ordinaryStep hi.le).next_param_mem V.cert (V.accepts_of_lt_stop hi)

theorem param_strictAntiOn : StrictAntiOn (fun j => param R (B.phase j)) (Iic B.stop) :=
  strictAntiOn_Iic_of_succ_lt fun _ hi => (V.param_succ_mem hi).2

theorem sigma_div_length_strictMonoOn :
    StrictMonoOn (fun j => R.sigma (B.phase j) / B.length j) (Iic B.stop) :=
  strictMonoOn_Iic_of_lt_succ fun _ hi =>
    (V.ordinaryStep hi.le).sigma_div_length_lt V.cert (V.accepts_of_lt_stop hi)

end OrdinaryRun.Valid

end DelaunayDirect.LowerGP
