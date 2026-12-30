module

public import DelaunayDirect.DelaunayCompletion.CapLift

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.StraightCap

open Real
open scoped EuclideanGeometry

variable (C : StraightCap) {k j : ℕ} {P Q : Pt}

theorem lower_interpolates (hp : P ∈ C.rowSites (k + 1)) :
    InterpolatesSqNorm (C.stripPlane k) (C.A k) (C.B k) P :=
  ⟨C.stripPlane_on_row (C.A_mem_row k) (Or.inl rfl),
    C.stripPlane_on_row (C.B_mem_row k) (Or.inl rfl),
    C.stripPlane_on_row hp (Or.inr rfl)⟩

theorem upper_interpolates (hp : P ∈ C.rowSites k) :
    InterpolatesSqNorm (C.stripPlane k) (C.A (k + 1)) P (C.B (k + 1)) :=
  ⟨C.stripPlane_on_row (C.A_mem_row (k + 1)) (Or.inr rfl),
    C.stripPlane_on_row hp (Or.inl rfl),
    C.stripPlane_on_row (C.B_mem_row (k + 1)) (Or.inr rfl)⟩

theorem apex_interpolates : InterpolatesSqNorm (C.stripPlane 0) C.Z (C.B 1) (C.A 1) := by
  have h := C.upper_interpolates (C.B_mem_row 0)
  rw [C.B_zero] at h
  exact ⟨h.second, h.third, h.first⟩

theorem single_strip (hm : C.m = 1) :
    InterpolatesSqNorm (C.stripPlane 0) C.Z C.Y C.X ∧ Set.Ico 1 C.m = ∅ := by
  obtain ⟨ha, hb, _, he⟩ := C.single_face hm
  exact ⟨by simpa only [ha, hb] using C.apex_interpolates, he⟩

theorem orient_above_row (hk : 0 < k) (hj : k < j) (hp : P ∈ C.rowSites j) :
    0 < orient (C.A k) (C.B k) P := by
  rw [C.orient_row, C.height_of_mem_row hp]
  exact mul_pos (C.width_pos hk) (sub_pos.mpr (C.height_strictMono hj))

theorem orient_below_row (hk : 0 < k) (hj : j < k) (hp : P ∈ C.rowSites j) :
    orient (C.A k) (C.B k) P < 0 := by
  rw [C.orient_row, C.height_of_mem_row hp]
  exact mul_neg_of_pos_of_neg (C.width_pos hk) (sub_neg.mpr (C.height_strictMono hj))

theorem row_strict_fold (hk : k ∈ Set.Ico 1 C.m)
    (hp : P ∈ C.rowSites (k + 1)) (hq : Q ∈ C.rowSites (k - 1)) :
    ∠ (C.A k) P (C.B k) + ∠ (C.A k) Q (C.B k) < π := by
  have habove := C.orient_above_row hk.1 (Nat.lt_succ_self k) hp
  have hbelow := C.orient_below_row hk.1 (Nat.sub_lt hk.1 Nat.one_pos) hq
  apply ((C.lower_interpolates hp).strict_fold_iff habove hbelow).mp
  have he := C.row_excess hq
  rw [Nat.sub_add_cancel hk.1] at he
  rw [← sub_pos, he]
  exact mul_pos two_pos (sq_pos_of_pos C.step_pos)

theorem prescribed_row_strict_fold (hk : k ∈ Set.Ico 1 C.m) :
    ∠ (C.A k) (C.A (k + 1)) (C.B k) + ∠ (C.A k) (C.B (k - 1)) (C.B k) < π :=
  C.row_strict_fold hk (C.A_mem_row _) (C.B_mem_row _)

theorem other_trapezoid_pos (hk : k ∈ Set.Ico 1 C.m) :
    0 < orient (C.A k) (C.B k) (C.B (k + 1)) ∧
    0 < orient (C.A k) (C.B (k + 1)) (C.A (k + 1)) := by
  refine ⟨C.orient_above_row hk.1 (Nat.lt_succ_self k) (C.B_mem_row _), ?_⟩
  rw [← orient_cyclic (C.A (k + 1)), orient_swap, neg_pos]
  exact C.orient_below_row (Nat.succ_pos k) (Nat.lt_succ_self k) (C.A_mem_row k)

theorem diagonal_ties (hk : k ∈ Set.Ico 1 C.m) :
    ∠ (C.B k) (C.A k) (C.A (k + 1)) + ∠ (C.B k) (C.B (k + 1)) (C.A (k + 1)) = π ∧
    ∠ (C.A k) (C.A (k + 1)) (C.B (k + 1)) + ∠ (C.A k) (C.B k) (C.B (k + 1)) = π := by
  have h₀ := C.lower_interpolates (C.A_mem_row (k + 1))
  have h₁ := C.upper_interpolates (C.B_mem_row k)
  constructor
  · obtain ⟨hl, hu⟩ := C.trapezoid_pos hk
    rw [orient_cyclic] at hl
    rw [orient_reverse, neg_pos] at hu
    have hL : InterpolatesSqNorm (C.stripPlane k) (C.B k) (C.A (k + 1)) (C.A k) :=
      ⟨h₀.second, h₀.third, h₀.first⟩
    exact (hL.fold_criterion hl hu).2.mp h₁.third
  · obtain ⟨hl, hu⟩ := C.other_trapezoid_pos hk
    rw [orient_swap, neg_pos] at hl
    have hL : InterpolatesSqNorm (C.stripPlane k) (C.A k) (C.B (k + 1)) (C.A (k + 1)) :=
      ⟨h₀.first, h₁.third, h₀.third⟩
    exact (hL.fold_criterion hu hl).2.mp h₀.second

end DelaunayDirect.DelaunayCompletion.StraightCap
