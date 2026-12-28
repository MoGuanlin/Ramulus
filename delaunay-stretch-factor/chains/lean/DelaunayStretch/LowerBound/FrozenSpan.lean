module

public import DelaunayStretch.LowerBound.FrozenContact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Calibration

variable (R : ODERootData) {n : ℕ}

theorem switchFlow_displacement (j : ℕ) :
    (switchFlow R j).X = switchRadius R j * (R.t * sin (-R.q) - R.s * sin R.p) ∧
    (switchFlow R j).Y = switchRadius R j * (R.s * cos R.p - R.t * cos (-R.q)) := by
  have hx := congrArg cos R.switch_short_eq
  have hy := congrArg sin R.switch_short_eq
  simp only [railShortAngle, cos_add, sin_add, cos_arcsin,
    sin_arcsin (neg_one_lt_zero.trans R.s_mem.1).le R.s_mem.2.le,
    sin_arcsin (neg_one_lt_zero.trans R.t_mem.1).le R.t_mem.2.le] at hx hy
  simp only [switchFlow, d]
  constructor
  · linear_combination -switchRadius R j * hx
  · linear_combination -switchRadius R j * hy

private theorem switch_phases : -(π / 2) < R.p ∧ R.p < -R.q ∧ -R.q < π / 2 := by
  obtain ⟨hq, hqp, hp⟩ := R.phase_order
  exact ⟨by linarith only [hq, hqp, R.D_mem.2, pi_gt_three],
    by linarith only [hp, hqp], by linarith only [hq, R.D_mem.2, pi_gt_three]⟩

theorem switch_contact_sub (j : Fin n) :
    let v := switchInput R j
    let e := (-1 : ℝ) ^ j.val
    restartContact R j.succ - contactX R e v R.p =
      (v.h * cos R.p - (R.y₀ - v.Y) / e) * (tan (-R.q) - tan R.p) := by
  intro v e
  obtain ⟨hl, hm, hu⟩ := switch_phases R
  have hp := cos_pos_of_mem_Ioo ⟨hl, hm.trans hu⟩
  have hq := cos_pos_of_mem_Ioo ⟨hl.trans hm, hu⟩
  have he : |e| = 1 := abs_neg_one_pow _
  have he' : (-1 : ℝ) ^ j.val ≠ 0 := pow_ne_zero _ (by norm_num)
  have hout : restartContact R j.succ = contactX R e (advance j v (switchFlow R j)) (-R.q) := by
    simp only [restartContact, restart_succ, Fin.val_succ, pow_succ, v, switchInput, e,
      contactX, mul_one, neg_mul, mul_neg]
  have hw : v.h = switchRadius R j * R.s := (switch_widths R j).1
  obtain ⟨hx, hy⟩ := switchFlow_displacement R j
  rw [hout, contactX_eq_div R he, contactX_eq_div R he, hw]
  simp only [advance, e, ← sub_sub, sub_div, mul_div_cancel_left₀ _ he', hx, hy,
    ← tan_mul_cos hp.ne', ← tan_mul_cos hq.ne']
  ring

def terminalX (n : ℕ) : ℝ :=
  let v := frozenWing R n
  R.D * sin R.D + v.X + R.cycleWidth n * terminalJ R.q (R.frozenTerminalControl n v.Y)

variable {R} (C : LowerNumericCertificate R)
include C

theorem switch_input_lt_restart (j : Fin n) :
    contactX R ((-1) ^ j.val) (switchInput R j) R.p < restartContact R j.succ := by
  rw [← sub_pos, switch_contact_sub]
  obtain ⟨hl, hm, hu⟩ := switch_phases R
  refine mul_pos (sub_pos.mpr ?_) (sub_pos.mpr (tan_lt_tan_of_lt_of_lt_pi_div_two hl hu hm))
  have hc : CrossesQuery R (switchInput R j) R.p := mesh_end_query_crossing C j.succ
  refine (le_abs_self _).trans_lt ?_
  rw [abs_div, abs_neg_one_pow, div_one, abs_lt]
  exact ⟨by linarith only [hc.1], by linarith only [hc.2]⟩

theorem strictMono_restartContact (n : ℕ) : StrictMono (restartContact R (n := n)) :=
  Fin.strictMono_iff_lt_succ.mpr fun j =>
    (restart_lt_switch_input C j).trans (switch_input_lt_restart C j)

theorem terminal_progress (n : ℕ) :
    terminalX R n - restartContact R (Fin.last n) ∈ Ioo (0 : ℝ) (R.cycleWidth n) := by
  have ha := terminalControls_subset_coarse (Ioo_subset_Icc_self (wing_terminal_control C n).1)
  have he : terminalX R n = restartContact R (Fin.last n) +
      R.cycleWidth n * terminalB R.q (R.frozenTerminalControl n (frozenWing R n).Y) :=
    C.frozen_terminal_endpoint_x _ (referenceWing_query R n) (wing_block_error C n).y
  rw [he, add_sub_cancel_left]
  exact (terminal_cap_bounds (R.cycleWidth_pos n) (Ioo_subset_Icc_self (wing_terminal_box C n).1)
    (Ioo_subset_Icc_self ha)).2

theorem frozen_span_gt (n : ℕ) :
    8 / 5 < R.twoWingSpan n (frozenWing R n).X (frozenWing R n).Y := by
  have h := (root_lt_restart_zero C n).trans_le
    ((strictMono_restartContact C n).monotone (Fin.zero_le (Fin.last n)))
  have hr := R.root_contact_span
  rw [R.rootLeftContact_eq] at hr
  change 8 / 5 < 2 * terminalX R n
  linarith only [hr, h, (terminal_progress C n).1]

end DelaunayStretch.LowerBound
