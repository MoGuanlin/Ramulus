module

public import DelaunayDirect.WeakPrice.IntegratedErrors.DirectionApproximation
public import DelaunayDirect.WeakPrice.IntegratedErrors.ResidualIntegrability
import Mathlib.Analysis.Convex.Measure

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory

namespace Grid

variable {n : ℕ} {C : Cell n} {P : Params}

theorem unitCenter_eq_average (i : Fin n) :
    unitCenter i = (unitNode i.castSucc + unitNode i.succ) / 2 := by
  simp only [unitCenter, unitNode, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

private theorem abs_sub_average_le {a b x : ℝ} (hx : x ∈ Icc a b) :
    |x - (a + b) / 2| ≤ (b - a) / 2 := by
  rw [abs_le]
  constructor <;> linarith only [hx.1, hx.2]

theorem abs_sub_unitCenter_le {i : Fin n} {x : ℝ}
    (hx : x ∈ Icc (unitNode i.castSucc) (unitNode i.succ)) :
    |x - unitCenter i| ≤ 1 / (n : ℝ) / 2 := by
  rw [unitCenter_eq_average]
  simpa only [unitNode_step] using abs_sub_average_le hx

theorem abs_sub_labelCenter_le {j : Fin n} {k : ℝ}
    (hk : k ∈ Icc (labelNode j.castSucc) (labelNode j.succ)) :
    |k - (2 * unitCenter j - 1)| ≤ 1 / (n : ℝ) := by
  have he : 2 * unitCenter j - 1 = (labelNode j.castSucc + labelNode j.succ) / 2 := by
    rw [unitCenter_eq_average, labelNode, labelNode]
    ring
  rw [he]
  refine (abs_sub_average_le hk).trans_eq ?_
  rw [labelNode_step]
  ring

theorem abs_sub_cellCenter_le (hP : P ∈ cellBox C) :
    |P.1 - (cellCenter C).1| ≤ 1 / (n : ℝ) ∧
    |P.2.1 - (cellCenter C).2.1| ≤ 1 / (n : ℝ) ∧
    |P.2.2 - (cellCenter C).2.2| ≤ 1 / (n : ℝ) := by
  have hh : 1 / (n : ℝ) / 2 ≤ 1 / (n : ℝ) := half_le_self (by positivity)
  exact ⟨(abs_sub_unitCenter_le hP.1).trans hh, abs_sub_labelCenter_le hP.2.1,
    (abs_sub_unitCenter_le hP.2.2).trans hh⟩

theorem cell_errors_le {T : ℝ} (hP : P ∈ cellBox C) (hT : 0 ≤ T) :
    (36 + T) * |P.1 - (cellCenter C).1| + |P.2.1 - (cellCenter C).2.1| +
        6 * |P.2.2 - (cellCenter C).2.2| + 2 / (n : ℝ) * (8 + T / 4) ≤
      (100 + 2 * T) / (n : ℝ) := by
  obtain ⟨ht, hk, hz⟩ := abs_sub_cellCenter_le hP
  calc
    _ ≤ (36 + T) * (1 / (n : ℝ)) + 1 / (n : ℝ) + 6 * (1 / (n : ℝ)) +
        2 / (n : ℝ) * (8 + T / 4) := by gcongr
    _ = (59 + 3 / 2 * T) / (n : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hT]) (Nat.cast_nonneg n)

theorem isCompact_cellBox (C : Cell n) : IsCompact (cellBox C) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem convex_cellBox (C : Cell n) : Convex ℝ (cellBox C) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

theorem cellBox_ae_eq_interior (C : Cell n) :
    cellBox C =ᵐ[volume] interior (cellBox C) :=
  (interior_ae_eq_of_null_frontier
    ((convex_cellBox C).addHaar_frontier (volume.prod (volume.prod volume)))).symm

theorem ae_mem_interior_cellBox (C : Cell n) :
    ∀ᵐ P ∂volume.restrict (cellBox C), P ∈ interior (cellBox C) :=
  (ae_restrict_iff' (measurableSet_cellBox C)).mpr (cellBox_ae_eq_interior C).subset

end Grid

open Grid

namespace Trial.Feasible

variable {m : ℕ} {p : Trial m} {C : Cell (m ^ 2)} {P : Params}

theorem H_interpolant_le_slack_add_error (hp : p.Feasible) (hP : P ∈ interior (cellBox C))
    {v : ℝ × ℝ} (hv : v ∈ upperSemicircle) :
    H v P (p.interpolant P) (dt p.interpolant P) (dk p.interpolant P) (dz p.interpolant P) p.V ≤
      p.s C + (100 + 2 * cellMaxT p.values C) / (m : ℝ) ^ 2 := by
  refine (hp.H_interpolant_le_add_direction_error hP hv).trans ?_
  rw [add_assoc (p.s C)]
  have h := cell_errors_le (interior_subset hP) (cellMaxT_nonneg p.values C)
  simpa only [Nat.cast_pow] using add_le_add (le_refl (p.s C)) h

theorem E_interpolant_le_slack_add_error (hp : p.Feasible) (hP : P ∈ interior (cellBox C)) :
    E p.interpolant p.V P ≤ p.s C + (100 + 2 * cellMaxT p.values C) / (m : ℝ) ^ 2 := by
  have hT := cellMaxT_nonneg p.values C
  refine (E_le_iff (add_nonneg (hp.s_nonneg C) (by positivity))).mpr ?_
  exact fun _ hv => hp.H_interpolant_le_slack_add_error hP hv

theorem ae_cell_residual_bounds (hp : p.Feasible) (C : Cell (m ^ 2)) :
    ∀ᵐ P ∂volume.restrict (cellBox C),
      E p.interpolant p.V P ≤ p.s C + (100 + 2 * cellMaxT p.values C) / (m : ℝ) ^ 2 ∧
      M p.interpolant P ≤ p.monoSlack C := by
  filter_upwards [ae_mem_interior_cellBox C] with P hP
  exact ⟨hp.E_interpolant_le_slack_add_error hP, hp.M_interpolant_le_monoSlack hP⟩

theorem ae_E_add_M_cellBox_le (hp : p.Feasible) (C : Cell (m ^ 2)) :
    ∀ᵐ P ∂volume.restrict (cellBox C), E p.interpolant p.V P + M p.interpolant P ≤
      p.s C + p.monoSlack C + (100 + 2 * cellMaxT p.values C) / (m : ℝ) ^ 2 := by
  filter_upwards [hp.ae_cell_residual_bounds C] with P h
  rw [add_right_comm (p.s C)]
  exact add_le_add h.1 h.2

theorem integral_E_add_M_cellBox_le (hp : p.Feasible) (C : Cell (m ^ 2)) :
    (∫ P in cellBox C, E p.interpolant p.V P + M p.interpolant P) ≤
      cellVolume (m ^ 2) *
        (p.s C + p.monoSlack C + (100 + 2 * cellMaxT p.values C) / (m : ℝ) ^ 2) := by
  rw [← volume_real_cellBox C, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_ae_restrict (hp.integrableOn_E_add_M.mono_set (cellBox_subset_Q C))
    (integrableOn_const (isCompact_cellBox C).measure_lt_top.ne) (hp.ae_E_add_M_cellBox_le C)

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
