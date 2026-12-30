module

public import DelaunayStretch.Shape.MarkedRailCriticality
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder Real Set Side

variable {m n : ℕ} {marks : Finset (Fin (n + 1))} {i : Fin (n + 1)}

variable (C : DiskChain n)

theorem two_mul_h (l : Fin (n + 2)) : 2 * C.h l = C.g l :=
  mul_div_cancel₀ _ two_ne_zero

def HasPureLabels : Prop :=
  C.d (Fin.last (n + 1)) = 0 ∧ ∀ j : Fin n, |C.d j.castSucc.succ| ≤ C.g j.castSucc.succ

theorem hasPureLabels_iff_gate_bounds :
    C.HasPureLabels ↔ ∀ l, |C.d l| ≤ 2 * C.h l := by
  simp only [C.two_mul_h]
  constructor
  · rintro ⟨hend, hg⟩ l
    cases l using Fin.cases with
    | zero => simp
    | succ i =>
      cases i using Fin.lastCases with
      | last => simp [hend]
      | cast j => exact hg j
  · intro h
    exact ⟨by simpa using h (Fin.last (n + 1)), fun _ => h _⟩

theorem hasPureLabels_iff_active_purePaths :
    C.HasPureLabels ↔ ∀ s, Active C.weight (purePath s) := by
  unfold HasPureLabels
  rw [← C.critical_rails_iff_pure_labels]
  simp only [active_purePath_iff C.weight_nonneg]
  exact forall_comm

variable {C}

namespace HasPureLabels

variable (h : C.HasPureLabels)
include h

theorem active_purePath (s : Side) : Active C.weight (purePath s) :=
  C.hasPureLabels_iff_active_purePaths.mp h s

theorem critical_rung_iff_abs_d_eq (j : Fin n) :
    Critical C.weight (.rung j) ↔ |C.d j.castSucc.succ| = C.g j.castSucc.succ :=
  C.critical_rung_iff_abs_d_eq (C.critical_rails_iff_pure_labels.mpr h) j

end HasPureLabels

theorem IsWedge.abs_d_sub_eq (hw : C.IsWedge i) :
    |C.d i.succ - C.d i.castSucc| = 2 * (C.disk i).radius * C.meanRailAngle i := by
  rw [C.d_succ, add_sub_cancel_left, hw.abs_rail_sub_eq_f, Wedge.f_eq_two_mul_radius,
    hw.radius_eq]

theorem IsWedge.bounds_of_gate_bounds (hw : C.IsWedge i)
    (hin : |C.d i.castSucc| ≤ C.g i.castSucc) (hout : |C.d i.succ| ≤ C.g i.succ) :
    let r := (C.disk i).radius
    let w := C.meanRailAngle i
    2 * r * w = |C.d i.succ - C.d i.castSucc| ∧
    |C.d i.succ - C.d i.castSucc| ≤ 2 * r * (sin (C.thetaIn i) + sin (C.thetaOut i)) ∧
    w ≤ 2 * cos (w / 2) ∧ w ∈ Ioo 0 (π / 2) := by
  have hf := hw.f_le_add_of_gate_bounds hin hout
  have hc := (hw.angle_le_sin_add_sin hf).trans (Wedge.sin_sub_add_sin_le hw.angle_mem _)
  refine ⟨hw.abs_d_sub_eq.symm, ?_, hc, Wedge.acute_of_le_two_mul_cos hw.angle_mem hc⟩
  rw [C.d_succ, add_sub_cancel_left, hw.abs_rail_sub_eq_f, mul_add, ← C.g_entrance_eq,
    ← C.g_exit_eq]
  exact hf

namespace IsBudgetMaximizer

variable (h : C.IsBudgetMaximizer m marks)
include h

theorem pure_labels : C.HasPureLabels :=
  C.critical_rails_iff_pure_labels.mp h.critical_rail

theorem d_last_eq_zero : C.d (Fin.last (n + 1)) = 0 := h.pure_labels.1

theorem abs_d_le_g (l : Fin (n + 2)) : |C.d l| ≤ C.g l :=
  (C.pure_labels_of_critical_rails h.critical_rail).2 l

theorem critical_rung_iff_abs_d_eq (j : Fin n) :
    Critical C.weight (.rung j) ↔ |C.d j.castSucc.succ| = C.g j.castSucc.succ :=
  h.pure_labels.critical_rung_iff_abs_d_eq j

theorem wedge_bounds (hw : C.IsWedge i) :
    let r := (C.disk i).radius
    let w := C.meanRailAngle i
    2 * r * w = |C.d i.succ - C.d i.castSucc| ∧
    |C.d i.succ - C.d i.castSucc| ≤ 2 * r * (sin (C.thetaIn i) + sin (C.thetaOut i)) ∧
    w ≤ 2 * cos (w / 2) ∧ w ∈ Ioo 0 (π / 2) :=
  hw.bounds_of_gate_bounds (h.abs_d_le_g _) (h.abs_d_le_g _)

theorem wedge_acute (hw : C.IsWedge i) : C.meanRailAngle i ∈ Ioo 0 (π / 2) :=
  (h.wedge_bounds hw).2.2.2

end IsBudgetMaximizer
end DelaunayStretch.DiskChain
