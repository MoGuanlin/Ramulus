module

public import DelaunayStretch.Shape.TwoAcuteContraction
public import DelaunayStretch.UpperBound.Projections.UpperClosure
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set SignedCircleCosts

variable {n m : ℕ} {C : DiskChain n} {marks : Finset (Fin (n + 1))}

namespace DiskChain

def OutwardWingShape (C : DiskChain n) : Prop :=
  ∀ j : Fin n, C.h j.castSucc.succ < C.h j.castSucc.castSucc →
    (C.thetaIn j.succ < π / 2 → C.IsWedge j.succ) ∧
    (IsSwitch C j.succ ∨ C.thetaIn j.succ < π / 2 → C.h j.succ.succ / C.h j.castSucc.succ < 2 / 3)

structure MaximizerShape (C : DiskChain n) (marks : Finset (Fin (n + 1))) : Prop where
  eligible : ∀ i ∈ marks, C.Eligible i
  spare : marks.card ≤ 1
  labels : C.HasPureLabels
  saturated : ∀ j : Fin n, j.castSucc ∉ marks → j.succ ∉ marks →
    |C.d j.castSucc.succ| = C.g j.castSucc.succ
  widths : ∃ c : Fin (n + 1), StrictMonoOn C.h (Iio c.succ) ∧
    StrictAntiOn C.h (Ioi c.castSucc) ∧ marks ⊆ {c}
  right : C.OutwardWingShape
  left : (C.symmetry .reverse).OutwardWingShape

namespace IsBudgetMaximizer

variable (h : C.IsBudgetMaximizer m marks)
include h

theorem marked_widths_max {i : Fin (n + 1)} (hi : i ∈ marks) (l : Fin (n + 2)) :
    C.h l ≤ C.h i.castSucc ∧ C.h l ≤ C.h i.succ := by
  have he := (h.eligible i hi).2.2.1
  have hc := h.two_acute_contraction_unconditional.center_of_tie he
  exact ⟨(hc.max_width_iff _).mpr (.inl ⟨rfl, he.ge⟩) l,
    (hc.max_width_iff _).mpr (.inr ⟨rfl, he.le⟩) l⟩

variable (hρ : 159 / 100 < B_m m)
include hρ

theorem saturated_of_width_lt {j : Fin n} {l : Fin (n + 2)}
    (hj : C.h j.castSucc.succ < C.h l) : |C.d j.castSucc.succ| = C.g j.castSucc.succ := by
  apply h.abs_d_eq_g_of_ordinary hρ
  · exact fun hi => hj.not_ge (h.marked_widths_max hi l).2
  · rw [← Fin.castSucc_succ] at hj
    exact fun hi => hj.not_ge (h.marked_widths_max hi l).1

theorem outward_wing_shape : C.OutwardWingShape := by
  intro j hd
  have hn := ((h.two_acute_contraction_unconditional.adjacent j).resolve_left
    (fun hl => hd.not_ge hl.width_lt.le)).width_lt
  have hs : SaturatedGates C j.succ := by
    intro k hk
    apply h.saturated_of_width_lt hρ (l := j.castSucc.castSucc)
    rw [← Fin.castSucc_succ] at hd
    exact hk.elim (fun he => he.symm ▸ hd) (fun he => he.symm ▸ hn.trans hd)
  have gr := (C.diskGates j.succ).entrance
  have hac (ha : C.thetaIn j.succ < π / 2) :
      C.IsWedge j.succ ∧ C.h j.succ.succ < 2 * C.h j.succ.castSucc / 3 := by
    rw [Fin.castSucc_succ] at gr ⊢
    refine (h.two_acute_contracting_wedge (C.diskGates j.castSucc).exit gr
      ((C.diskGates j.castSucc).reverse_acute_of_width_le hd.le) ha).resolve_left ?_
    intro hl
    linarith only [hd, hl.2, levelWidth_nonneg C j.castSucc.succ]
  refine ⟨fun ha => (hac ha).1, fun htest => ?_⟩
  rw [← Fin.castSucc_succ]
  refine (hs.right_switch_or_acute h.d_last_eq_zero ?_ (htest.imp_right gr.acute_iff.mp)).2
  intro ha
  obtain ⟨hw, hy⟩ := hac (gr.acute_iff.mpr ha)
  exact ⟨hw.zero_rail_or, hy⟩

theorem maximizer_shape : C.MaximizerShape marks := by
  obtain ⟨c, hc, _⟩ := h.two_acute_contraction_unconditional.exists_center
  exact ⟨h.eligible, h.card_marks_le_one, h.pure_labels, h.abs_d_eq_g_of_ordinary hρ,
    ⟨c, hc.increasing, hc.decreasing, hc.marks_subset h.admissible⟩,
    h.outward_wing_shape hρ, (h.symmetry .reverse).outward_wing_shape hρ⟩

end IsBudgetMaximizer

theorem exists_budgetMaximizer_with_shape (hm : 1 ≤ m) (hρ : 159 / 100 < B_m m) :
    ∃ n, ∃ (C : DiskChain n) (marks : Finset (Fin (n + 1))),
      C.IsNormalized ∧ C.IsBudgetMaximizer m marks ∧ C.MaximizerShape marks := by
  obtain ⟨n, C, marks, hn, h⟩ := exists_budgetMaximizer hm
  exact ⟨n, C, marks, hn, h, h.maximizer_shape hρ⟩

end DiskChain

theorem attained_with_shape (m : ℕ) (hm : 2 ≤ m) (hρ : 159 / 100 < B_m m) :
    UpperClosure.AttainedWithShape m (B_m m) := by
  obtain ⟨n, C, marks, _, h, hs⟩ :=
    DiskChain.exists_budgetMaximizer_with_shape (one_le_two.trans hm) hρ
  exact ⟨n, C, marks, h.admissible, h.ratio, hs.labels.1, hs.labels.2, hs.saturated,
    h.two_acute_contraction_unconditional⟩

end DelaunayStretch
