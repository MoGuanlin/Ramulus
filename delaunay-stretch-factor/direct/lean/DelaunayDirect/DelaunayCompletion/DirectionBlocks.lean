module

public import DelaunayDirect.DelaunayCompletion.BoundaryArea
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Ring

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Real

theorem det₂_sum_right {α : Type*} (u : Pt) (s : Finset α) (v : α → Pt) :
    det₂ u (∑ i ∈ s, v i) = ∑ i ∈ s, det₂ u (v i) := by
  let f : Pt →+ ℝ := AddMonoidHom.mk' (det₂ u) fun p q => by
    simp only [det₂, x, y, PiLp.add_apply]
    ring
  exact map_sum f v s

namespace IndexedFaces

variable {ι : Type*} {F : Finset (ι × ι × ι)} {M n : ℕ}
  {V : ℤ → ι} {P : ι → Pt} {h : ℝ} {β : ℤ → ℝ} {a : ℕ → ℤ}

namespace LiftedBoundary

variable (c : LiftedBoundary F M V P h β)
include c

theorem sum_vectors_prefix (r : ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range m, h • unitDir (β (r + i)) = P (V (r + m)) - P (V r) := by
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc, c.vector]
    using Finset.sum_range_sub (fun i : ℕ => P (V (r + i))) m

theorem not_in_halfPlane (s : FaceSigns F P) (r : ℤ) (θ : ℝ) :
    ¬∀ i ∈ Finset.range M, 0 ≤ det₂ (unitDir θ) (h • unitDir (β (r + i))) := by
  intro nonneg
  have hz := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp (by
    rw [← det₂_sum_right, c.sum_vectors]
    simp [det₂, x, y])
  apply c.boundary.noncollinear_period s r
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨P (V r), unitDir θ, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  have he : det₂ (unitDir θ) (P (V (r + m)) - P (V r)) = 0 := by
    rw [← c.sum_vectors_prefix, det₂_sum_right]
    exact Finset.sum_eq_zero fun i hi => hz i (Finset.range_mono (le_of_lt hm) hi)
  have hv := EdgeFrame.resolve (unitDir θ) (P (V (r + m)) - P (V r))
  rw [he, zero_smul, add_zero, norm_unitDir, one_pow, one_smul] at hv
  exact ⟨_, sub_eq_iff_eq_add.mp hv.symm⟩

theorem gap_lt_pi (mono : Monotone β) (s : FaceSigns F P) (r : ℤ) :
    β r - β (r - 1) < π := by
  by_contra! big
  apply c.not_in_halfPlane s r (β r)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have upper := mono (show r + i ≤ r - 1 + M by omega)
  rw [c.sorting.turn] at upper
  rw [det₂_unitDir_smul]
  exact mul_nonneg c.step_pos.le (sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr (mono (by omega))) (by linarith))

theorem cut_iff (mono : Monotone β) (s : FaceSigns F P) (r : ℤ) :
    β (r - 1) < β r ↔ unitDir (β (r - 1)) ≠ unitDir (β r) := by
  constructor
  · intro lt eq
    have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr lt) (c.gap_lt_pi mono s r)
    have hd := det₂_unitDir_smul (β (r - 1)) (β r) 1
    rw [eq, one_smul, one_mul] at hd
    exact hp.ne' (hd.symm.trans (by unfold det₂; ring))
  · exact fun ne => lt_of_le_of_ne (mono (by omega)) fun eq => ne (congrArg unitDir eq)

end LiftedBoundary

structure DirectionBlocks (M : ℕ) (β : ℤ → ℝ) (n : ℕ) (a : ℕ → ℤ) : Prop where
  count_le : n ≤ M
  strict : StrictMono a
  period : ∀ i, a (i + n) = a i + M
  turn : ∀ i, β (a (i + n)) = β (a i) + 2 * π
  cut : ∀ i, β (a i - 1) < β (a i)
  constant : ∀ i k, k ∈ Set.Ico (a i) (a (i + 1)) → β k = β (a i)
  gap : ∀ i, β (a (i + 1)) - β (a i) ∈ Set.Ioo 0 π

private theorem unique_interval (inc : StrictMono a) {k : ℤ}
    (lo : a 0 ≤ k) (hi : k < a n) :
    ∃! i, i < n ∧ k ∈ Set.Ico (a i) (a (i + 1)) := by
  have ex : ∃ i, k < a (i + 1) := ⟨n, hi.trans (inc (Nat.lt_succ_self n))⟩
  let i := Nat.find ex
  have right : k < a (i + 1) := Nat.find_spec ex
  have left : a i ≤ k := by
    cases he : i with
    | zero => exact lo
    | succ j => exact le_of_not_gt (Nat.find_min ex (show j < i by omega))
  refine ⟨i, ⟨inc.lt_iff_lt.mp (left.trans_lt hi), left, right⟩, ?_⟩
  rintro j ⟨_, hj, hj'⟩
  exact le_antisymm (Nat.le_of_lt_succ (inc.lt_iff_lt.mp (hj.trans_lt right)))
    (Nat.le_of_lt_succ (inc.lt_iff_lt.mp (left.trans_lt hj')))

namespace DirectionBlocks

variable (b : DirectionBlocks M β n a)
include b

theorem strict_angles : StrictMono (fun i => β (a i)) :=
  strictMono_nat_of_lt_succ fun i => sub_pos.mp (b.gap i).1

theorem three_le : 3 ≤ n := by
  by_contra! small
  have le : β (a (0 + n)) ≤ β (a 2) := b.strict_angles.monotone (by omega)
  rw [b.turn] at le
  linarith [(b.gap 0).2, (b.gap 1).2]

theorem wrap_gap : β (a 0) + 2 * π - β (a (n - 1)) ∈ Set.Ioo 0 π := by
  have hn := b.three_le
  rw [← b.turn, show 0 + n = n - 1 + 1 by omega]
  exact b.gap _

theorem partition {k : ℤ} (hk : k ∈ Set.Ico (a 0) (a 0 + M)) :
    ∃! i, i < n ∧ k ∈ Set.Ico (a i) (a (i + 1)) :=
  unique_interval b.strict hk.1 (by simpa only [← b.period, zero_add] using hk.2)

theorem direction_injOn : Set.InjOn (fun i => unitDir (β (a i))) (Set.Iio n) := by
  have bounds (i : ℕ) (hi : i < n) :
      β (a i) ∈ Set.Ico (β (a 0)) (β (a 0) + 2 * π) := by
    rw [← b.turn]
    exact ⟨b.strict_angles.monotone (Nat.zero_le _), b.strict_angles (by omega)⟩
  intro i hi j hj he
  obtain ⟨li, ui⟩ := bounds i hi
  obtain ⟨lj, uj⟩ := bounds j hj
  change unitDir (β (a i)) = unitDir (β (a j)) at he
  apply b.strict_angles.injective
  change β (a i) = β (a j)
  rw [← sub_eq_zero, ← cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith),
    ← inner_unitDir, he, inner_unitDir, sub_self, cos_zero]

theorem mem_iff_direction_eq {k : ℤ} (hk : k ∈ Set.Ico (a 0) (a 0 + M))
    {i : ℕ} (hi : i < n) :
    k ∈ Set.Ico (a i) (a (i + 1)) ↔ unitDir (β k) = unitDir (β (a i)) := by
  refine ⟨fun hki => congrArg unitDir (b.constant i k hki), fun he => ?_⟩
  obtain ⟨j, ⟨hj, hkj⟩, _⟩ := b.partition hk
  rw [b.constant j k hkj] at he
  exact (b.direction_injOn hj hi he : j = i) ▸ hkj

theorem closed (c : LiftedBoundary F M V P h β) (i : ℕ) :
    V (a (i + n)) = V (a i) := by
  rw [b.period, c.boundary.periodic]

theorem subdivision (c : LiftedBoundary F M V P h β) (i : ℕ) {k : ℤ}
    (hk : k ∈ Set.Icc (a i) (a (i + 1))) :
    P (V k) - P (V (a i)) = (((k - a i : ℤ) : ℝ) * h) • unitDir (β (a i)) := by
  let m := (k - a i).toNat
  have hm : (m : ℤ) = k - a i := Int.toNat_of_nonneg (sub_nonneg.mpr hk.1)
  have hv := c.sum_vectors_prefix (a i) m
  rw [show a i + m = k by omega] at hv
  rw [← hv, ← hm, Int.cast_natCast, mul_smul, Nat.cast_smul_eq_nsmul]
  conv_rhs => rw [← Finset.card_range m, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hi := hk.2
  rw [b.constant i (a i + j) ⟨by omega, by omega⟩]

theorem vector (c : LiftedBoundary F M V P h β) (i : ℕ) :
    ∃ L : ℝ, 0 < L ∧ P (V (a (i + 1))) - P (V (a i)) = L • unitDir (β (a i)) := by
  have lt := b.strict (Nat.lt_succ_self i)
  exact ⟨_, mul_pos (Int.cast_pos.mpr (sub_pos.mpr lt)) c.step_pos,
    b.subdivision c i ⟨lt.le, le_rfl⟩⟩

end DirectionBlocks

private theorem exists_next (mono : Monotone β) (turn : ∀ k : ℤ, β (k + M) = β k + 2 * π)
    (r : ℤ) : ∃ t, IsLeast {k | β r < β k} t := by
  exact Int.exists_least_of_bdd (P := fun k => β r < β k)
    ⟨r, fun _ hlt => (mono.reflect_lt hlt).le⟩
    ⟨r + M, by rw [turn]; linarith [pi_pos]⟩

private theorem next_period (turn : ∀ k : ℤ, β (k + M) = β k + 2 * π)
    {f : ℤ → ℤ} (hf : ∀ r, IsLeast {k | β r < β k} (f r)) (r : ℤ) :
    f (r + M) = f r + M := by
  refine (hf _).unique ⟨?_, ?_⟩
  · change β (r + M) < β (f r + M)
    rw [turn, turn, add_lt_add_iff_right]
    exact (hf r).1
  · intro k hk
    have he := turn (k - M)
    rw [sub_add_cancel] at he
    change β (r + M) < β k at hk
    rw [turn, he, add_lt_add_iff_right] at hk
    exact le_sub_iff_add_le.mp ((hf r).2 hk)

namespace LiftedBoundary

variable (c : LiftedBoundary F M V P h β) (mono : Monotone β) (s : FaceSigns F P)
include c mono

theorem exists_cut : ∃ r ∈ Set.Ico (0 : ℤ) M, β (r - 1) < β r := by
  obtain ⟨r, hr⟩ := exists_next mono c.sorting.turn (-1)
  have rise : β (-1) < β r := hr.1
  have lo := mono.reflect_lt rise
  have hi : r ≤ -1 + M := hr.2 (by
    change β (-1) < β (-1 + M)
    rw [c.sorting.turn]
    linarith [pi_pos])
  have le : β (r - 1) ≤ β (-1) := le_of_not_gt fun hlt =>
    (show r - 1 < r by omega).not_ge (hr.2 hlt)
  exact ⟨r, ⟨by omega, by omega⟩, le.trans_lt rise⟩

include s

theorem directionBlocks_at {r : ℤ} (start : β (r - 1) < β r) :
    ∃ n a, a 0 = r ∧ DirectionBlocks M β n a := by
  choose f hf using exists_next mono c.sorting.turn
  let a : ℕ → ℤ := fun i => f^[i] r
  have a0 : a 0 = r := rfl
  have succ (i : ℕ) : a (i + 1) = f (a i) := Function.iterate_succ_apply' f i r
  have first (i : ℕ) : IsLeast {k | β (a i) < β k} (a (i + 1)) := by
    rw [succ]
    exact hf _
  have rise (i : ℕ) : β (a i) < β (a (i + 1)) := (first i).1
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun i => mono.reflect_lt (rise i)
  have flat (i : ℕ) (k : ℤ) (hk : k ∈ Set.Ico (a i) (a (i + 1))) : β k = β (a i) :=
    le_antisymm (le_of_not_gt fun lt => hk.2.not_ge ((first i).2 lt)) (mono hk.1)
  have last (i : ℕ) : β (a (i + 1) - 1) = β (a i) := by
    have lt : a i < a (i + 1) := inc (Nat.lt_succ_self i)
    exact flat i _ ⟨by omega, by omega⟩
  have cut (i : ℕ) : β (a i - 1) < β (a i) := by
    cases i with
    | zero => exact start
    | succ j => exact (last j).trans_lt (rise j)
  have growth (i : ℕ) : r + i ≤ a i := by
    induction i with
    | zero => simp [a0]
    | succ j ih =>
      have lt : a j < a (j + 1) := inc (Nat.lt_succ_self j)
      omega
  have pos := c.boundary.pos
  have end_cut : β (r + M - 1) < β (r + M) := by
    rw [show r + M - 1 = r - 1 + M by omega, c.sorting.turn, c.sorting.turn,
      add_lt_add_iff_right]
    exact start
  obtain ⟨i, ⟨hi, lo, up⟩, _⟩ := unique_interval inc (n := M) (k := r + M - 1)
    (by omega) (by have := growth M; omega)
  have stop : a (i + 1) = r + M :=
    le_antisymm ((first i).2 ((mono lo).trans_lt end_cut)) (by omega)
  have period (j : ℕ) : a (j + (i + 1)) = a j + M := by
    induction j with
    | zero => rw [zero_add, a0, stop]
    | succ j ih =>
      rw [Nat.succ_add, succ, ih, next_period c.sorting.turn hf, succ j]
  refine ⟨i + 1, a, a0, hi, inc, period, ?_, cut, flat, ?_⟩
  · intro j
    rw [period, c.sorting.turn]
  · intro j
    exact ⟨sub_pos.mpr (rise j), by rw [← last j]; exact c.gap_lt_pi mono s _⟩

theorem directionBlocks :
    ∃ n a, a 0 ∈ Set.Ico (0 : ℤ) M ∧ DirectionBlocks M β n a := by
  obtain ⟨r, hr, start⟩ := c.exists_cut mono
  obtain ⟨n, a, a0, b⟩ := c.directionBlocks_at mono s start
  exact ⟨n, a, a0.symm ▸ hr, b⟩

end LiftedBoundary

theorem SortedDisk.directionBlocks [DecidableEq ι] {b : ℕ} {s : ExchangeState ι}
    {rs : List ℤ} {ws : List ι} (d : SortedDisk F P b M h β s rs ws) :
    ∃ n a, a 0 ∈ Set.Ico (0 : ℤ) M ∧ DirectionBlocks M (SortingRun.replay M β rs) n a :=
  d.lifted.directionBlocks d.monotone d.signs

end IndexedFaces
end DelaunayDirect.DelaunayCompletion
