module

public import DelaunayStretch.Shape.BudgetUnusedGate

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Side
open scoped Topology

variable {m n : ℕ} {C : DiskChain n} {marks : Finset (Fin (n + 1))} {j : Fin n}

theorem Admissible.ordinary_of_wedge (ha : C.Admissible m marks) {i : Fin (n + 1)}
    (hw : C.IsWedge i) : i ∉ marks :=
  fun hi => (C.isStump_iff_not_isWedge i).mp (ha.eligible i hi).isStump hw

namespace IsBudgetMaximizer

variable (h : C.IsBudgetMaximizer m marks)
include h

theorem isLocalMin_twoStumpRotation_span (h₁ : j.castSucc ∉ marks) (h₂ : j.succ ∉ marks)
    (hn : ¬ Critical C.weight (.rung j)) (hl : C.IsStump j.castSucc) (hr : C.IsStump j.succ)
    {a b : ℝ} (hb : (C.disk j.castSucc).radius * a + (C.disk j.succ).radius * b = 0) :
    IsLocalMin (C.twoStumpRotation j a b).span 0 :=
  h.isMinFilter_span_of_fixed_throughLengths hn le_rfl
    (C.eventually_admissible_twoStumpRotation j a b hl hr)
    (Eventually.of_forall (C.twoStumpRotation_rigid j a b)) h₁ h₂
    (C.eventually_twoStumpRotation_throughLength j a b hb)

theorem critical_rung_of_stumps (h₁ : j.castSucc ∉ marks) (h₂ : j.succ ∉ marks)
    (hl : C.IsStump j.castSucc) (hr : C.IsStump j.succ) : Critical C.weight (.rung j) := by
  by_contra hn
  apply C.not_isLocalMin_twoStumpRotation_span j (C.disk j.succ).radius
    (-(C.disk j.castSucc).radius) (C.disk j.succ).radius_pos.ne'
  apply h.isLocalMin_twoStumpRotation_span h₁ h₂ hn hl hr
  rw [mul_neg, mul_comm, add_neg_cancel]

end IsBudgetMaximizer

structure UnusedOrdinaryGate (C : DiskChain n) (m : ℕ) (marks : Finset (Fin (n + 1)))
    (j : Fin n) : Prop where
  maximizer : C.IsBudgetMaximizer m marks
  left_ordinary : j.castSucc ∉ marks
  right_ordinary : j.succ ∉ marks
  unused : ¬ Critical C.weight (.rung j)

namespace UnusedOrdinaryGate

variable (h : C.UnusedOrdinaryGate m marks j)
include h

theorem symmetry (σ : Symmetry) :
    (C.symmetry σ).UnusedOrdinaryGate m (σ.mapMarks marks) (σ.index j) := by
  refine ⟨h.maximizer.symmetry σ, ?_, ?_, mt (C.critical_symmetry_rung_iff σ j).mp h.unused⟩
  all_goals cases σ <;> simp [Fin.rev_castSucc, Fin.rev_succ, h.left_ordinary, h.right_ordinary]

theorem isWedge_or_isWedge : C.IsWedge j.castSucc ∨ C.IsWedge j.succ := by
  by_contra! hs
  exact h.unused (h.maximizer.critical_rung_of_stumps h.left_ordinary h.right_ordinary
    ((C.isStump_iff_not_isWedge _).mpr hs.1) ((C.isStump_iff_not_isWedge _).mpr hs.2))

end UnusedOrdinaryGate
end DelaunayStretch.DiskChain
