module

public import DelaunayDirect.NumericInterface.UpperTrace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODERootData

variable (R : ODERootData) {z a : ℝ}

def A_0 : ℝ := arcsin R.s

def E_0 : ℝ := arcsin R.t_star

def B_0 : ℝ := π / 2 - R.D

def C_star : ℝ := R.A_0 - R.s

theorem C_star_eq : R.C_star = R.E_0 + R.t_star := by
  have h := R.contact
  unfold ODE.C at h
  unfold C_star A_0 E_0
  linarith

theorem sin_B_0 : sin R.B_0 = R.D := by rw [B_0, sin_pi_div_two_sub, R.cos_D]

theorem B_0_mem : R.B_0 ∈ Ioo (0 : ℝ) (π / 2) := by
  unfold B_0
  exact ⟨by linarith [R.D_mem.2, two_le_pi], sub_lt_self _ R.D_mem.1⟩

theorem gamma_mem (hz : z ∈ Icc (-R.D) R.p) : R.gamma z ∈ Ioo (0 : ℝ) (π / 2) :=
  ⟨arcsin_pos.mpr (R.state _ hz).1, arcsin_lt_pi_div_two.mpr (R.state _ hz).2⟩

theorem angle_order :
    0 < R.E_0 ∧ R.E_0 < R.C_star ∧ R.C_star < R.A_0 ∧ R.A_0 < R.B_0 ∧
      R.B_0 < R.gamma (-R.D) ∧ R.gamma (-R.D) < π / 2 := by
  obtain ⟨ht, hts, _⟩ := R.control_order
  have hb := R.box
  simp only [ODE.InRootBox, abs_le] at hb
  have hB : R.B_0 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans R.B_0_mem.1, R.B_0_mem.2⟩
  refine ⟨arcsin_pos.mpr ht, ?_, sub_lt_self _ (ht.trans hts), ?_, ?_,
    (R.gamma_mem ⟨le_rfl, R.p_mem.1⟩).2⟩
  · rw [R.C_star_eq]
    exact lt_add_of_pos_right _ ht
  · rw [A_0, arcsin_lt_iff_lt_sin' (mem_Ioc_of_Ioo hB), R.sin_B_0]
    linarith [R.D_bracket.1]
  · rw [gamma, R.initial, lt_arcsin_iff_sin_lt' (mem_Ico_of_Ioo hB), R.sin_B_0]
    linarith [R.D_bracket.2]

theorem slope_denoms (ha : a ∈ Ioo (0 : ℝ) (π / 2)) : 0 < 1 + cos a ∧ 0 < 1 - cos a := by
  have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ha.1, ha.2⟩
  have hc' : cos a < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl ha.2.le ha.1
  exact ⟨add_pos zero_lt_one hc, sub_pos.mpr hc'⟩

end ODERootData

end DelaunayDirect
