module

public import DelaunayStretch.LowerBound.FrozenSpan
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Calibration

variable (R : ODERootData) {n : ℕ}

namespace FrozenMesh

variable {R} (M : FrozenMesh R n) {θ : ℝ}

theorem hasDerivWithinAt_ref_balance (hθ : θ ∈ Icc (-R.D) R.p) :
    HasDerivWithinAt (fun x => (M.refFlow x).H - R.U_star * (M.refFlow x).X +
      (M.refFlow x).h * R.f x) 0 (Icc (-R.D) R.p) θ := by
  obtain ⟨_, hh, hH, hX, _⟩ := railFlow_equations R.ode M.start_mem M.u hθ
  have hf := (R.hasDerivAt_f hθ).hasDerivWithinAt (s := Icc (-R.D) R.p)
  refine ((hH.fun_sub (hX.const_mul R.U_star)).fun_add (hh.fun_mul hf)).congr_deriv ?_
  have hz := (R.ode θ hθ).1
  simp only [railFlow, ODERootData.f, Calibration.f, F]
  field_simp [hz.1.ne', (d_pos hz).ne']
  ring

theorem ref_balance (hθ : θ ∈ Icc M.a M.b) :
    (M.refFlow θ).H - R.U_star * (M.refFlow θ).X =
      M.u * R.f M.a - (M.refFlow θ).h * R.f θ := by
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ ht => M.hasDerivWithinAt_ref_balance ht) (fun _ _ => (norm_zero (E := ℝ)).le)
    M.start_mem (M.domain hθ)
  apply eq_sub_iff_add_eq.mpr
  simpa only [refFlow, railFlow_start, mul_zero, sub_zero, zero_add, zero_mul,
    norm_le_zero_iff, sub_eq_zero] using he

theorem refEnd_balance :
    M.refEnd.H - R.U_star * M.refEnd.X = M.u * R.f M.a - M.refEnd.h * R.f M.b :=
  M.ref_balance (right_mem_Icc.mpr M.ordered.le)

end FrozenMesh

theorem advance_balance (j : ℕ) (u v : RailState) :
    (advance j u v).H - R.U_star * (advance j u v).X =
      (u.H - R.U_star * u.X) + (v.H - R.U_star * v.X) := by
  simp only [advance, mul_add, add_sub_add_comm]

theorem switchFlow_balance (j : Fin n) :
    (switchFlow R j).H - R.U_star * (switchFlow R j).X =
      (cycleMesh R j).refEnd.h * R.f R.p - R.cycleWidth (j + 1) * R.f R.q := by
  rw [(switch_widths R j).2.1, switch_output_eq, mul_assoc, mul_assoc (switchRadius R j),
    ← mul_sub, R.switch_balance]
  simp only [switchFlow, R.arcsin_sub, cos_neg]
  ring

theorem restart_balance (k : Fin (n + 1)) :
    (restart R FrozenMesh.refEnd k).H - R.U_star * (restart R FrozenMesh.refEnd k).X =
      R.D * R.f (-R.D) - R.cycleWidth k * R.f R.q := by
  induction k using Fin.induction with
  | zero =>
    rw [restart_zero, advance_balance, Fin.val_zero, R.cycleWidth_zero]
    simp only [rightRoot, mul_zero, sub_zero, zero_add]
    exact (prefixMesh R n).refEnd_balance
  | succ j ih =>
    rw [restart_succ, advance_balance, advance_balance, ih, Fin.val_castSucc, Fin.val_succ,
      FrozenMesh.refEnd_balance, switchFlow_balance]
    simp only [cycleMesh, sub_add_sub_cancel]

theorem referenceWing_balance (n : ℕ) :
    (referenceWing R n).H - R.U_star * (referenceWing R n).X =
      R.D * R.f (-R.D) - R.cycleWidth n * R.f R.q :=
  restart_balance R (Fin.last n)

def frozenMean (n : ℕ) : ℝ :=
  R.twoWingMean n (frozenWing R n).H (frozenWing R n).Y

def frozenSpan (n : ℕ) : ℝ :=
  R.twoWingSpan n (frozenWing R n).X (frozenWing R n).Y

def frozenRatio (n : ℕ) : ℝ := frozenMean R n / frozenSpan R n

variable {R} (C : LowerNumericCertificate R)
include C

theorem frozen_residual_bounds (n : ℕ) :
    frozenMean R n - R.U_star * frozenSpan R n ∈
      Ioo (-6001 / 10 ^ 6 * R.cycleWidth n) (-4999 / 10 ^ 6 * R.cycleWidth n) ∧
      -4999 / 10 ^ 6 * R.cycleWidth n < 0 := by
  have h := wing_block_error C n
  exact C.twoWing_residual_bounds (referenceWing_balance R n) (referenceWing_query R n)
    h.mean h.x h.y

theorem frozen_span_pos (n : ℕ) : 0 < frozenSpan R n :=
  lt_trans (by norm_num) (frozen_span_gt C n)

theorem frozen_ratio_mem_width (n : ℕ) :
    frozenRatio R n ∈ Ioo (R.U_star - 12 * R.cycleWidth n) R.U_star := by
  obtain ⟨⟨hl, hu⟩, hneg⟩ := frozen_residual_bounds C n
  have hs : 8 / 5 < frozenSpan R n := frozen_span_gt C n
  have hc : 6001 / 10 ^ 6 < 12 * frozenSpan R n := by linarith only [hs]
  have hp := frozen_span_pos C n
  rw [frozenRatio, mem_Ioo, lt_div_iff₀ hp, div_lt_iff₀ hp]
  exact ⟨by linarith only [hl, mul_lt_mul_of_pos_right hc (R.cycleWidth_pos n)],
    sub_neg.mp (hu.trans hneg)⟩

end DelaunayStretch.LowerBound
