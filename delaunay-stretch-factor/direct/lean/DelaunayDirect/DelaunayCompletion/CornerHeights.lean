module

public import DelaunayDirect.DelaunayCompletion.DirectionBlocks
import Mathlib.Data.Nat.Periodic
import Mathlib.Order.SuccPred.Archimedean

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open Real

variable {ι : Type*} {F : Finset (ι × ι × ι)} {M n : ℕ}
  {V : ℤ → ι} {P : ι → Pt} {h : ℝ} {β : ℤ → ℝ} {a : ℕ → ℤ}

def cornerHeight (V : ℤ → ι) (P : ι → Pt) (β : ℤ → ℝ) (a : ℕ → ℤ) (i j : ℕ) : ℝ :=
  det₂ (unitDir (β (a i))) (P (V (a j)) - P (V (a i)))

namespace DirectionBlocks

local notation "H" => cornerHeight V P β a

variable (b : DirectionBlocks M β n a) (c : LiftedBoundary F M V P h β)
  {i j : ℕ}

include b

theorem last_angle (i : ℕ) : π < β (a (i + n - 1)) - β (a i) := by
  have hn := b.three_le
  have g := (b.gap (i + n - 1)).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i + n), b.turn] at g
  linarith

include c

theorem height_increment (i j : ℕ) :
    ∃ L : ℝ, 0 < L ∧ H i (j + 1) - H i j = L * sin (β (a j) - β (a i)) := by
  obtain ⟨L, pos, vec⟩ := b.vector c j
  refine ⟨L, pos, ?_⟩
  rw [cornerHeight, cornerHeight, ← det₂_sub_right, sub_sub_sub_cancel_right,
    vec, det₂_unitDir_smul]

theorem height_endpoints (i : ℕ) :
    H i i = 0 ∧ H i (i + 1) = 0 ∧ H i (i + n) = 0 := by
  have start : H i i = 0 := by simp [cornerHeight, det₂, x, y]
  obtain ⟨_, _, step⟩ := b.height_increment c i i
  refine ⟨start, by simpa only [start, sub_zero, sub_self, sin_zero, mul_zero] using step, ?_⟩
  rw [cornerHeight, b.closed c]
  exact start

theorem height_step_sign (lo : i < j) (hi : j < i + n) :
    (H i j < H i (j + 1) ↔ β (a j) - β (a i) < π) ∧
    (H i j = H i (j + 1) ↔ β (a j) - β (a i) = π) ∧
    (H i (j + 1) < H i j ↔ π < β (a j) - β (a i)) := by
  obtain ⟨L, pos, step⟩ := b.height_increment c i j
  have lower : 0 < β (a j) - β (a i) := sub_pos.mpr (b.strict_angles lo)
  have upper : β (a j) < β (a (i + n)) := b.strict_angles hi
  rw [b.turn] at upper
  rcases lt_trichotomy (β (a j) - β (a i)) π with lt | eq | gt
  · have up := sub_pos.mp (step.trans_gt (mul_pos pos (sin_pos_of_pos_of_lt_pi lower lt)))
    simp [up, up.ne, up.not_gt, lt, lt.ne, lt.not_gt]
  · rw [eq, sin_pi, mul_zero] at step
    simp [eq, sub_eq_zero.mp step]
  · have neg : sin (β (a j) - β (a i)) < 0 := by
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have down := sub_neg.mp (step.trans_lt (mul_neg_of_pos_of_neg pos neg))
    simp [down, down.ne', down.not_gt, gt, gt.ne', gt.not_gt]

theorem height_first_last (i : ℕ) :
    H i (i + 1) < H i (i + 2) ∧ H i (i + n) < H i (i + n - 1) := by
  have hn := b.three_le
  refine ⟨(b.height_step_sign c (Nat.lt_succ_self i) (by omega)).1.mpr (b.gap i).2, ?_⟩
  have last := (b.height_step_sign c (i := i) (j := i + n - 1)
    (by omega) (by omega)).2.2.mpr (b.last_angle i)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i + n)] at last

theorem height_rise_fall (i : ℕ) :
    ∃ k, i + 1 < k ∧ k < i + n ∧
      MonotoneOn (H i) (Set.Icc (i + 1) k) ∧ AntitoneOn (H i) (Set.Icc k (i + n)) := by
  have ex : ∃ k, π ≤ β (a k) - β (a i) := ⟨_, (b.last_angle i).le⟩
  let k := Nat.find ex
  have reach : π ≤ β (a k) - β (a i) := Nat.find_spec ex
  have lo : i + 1 < k :=
    b.strict_angles.lt_iff_lt.mp ((sub_lt_sub_iff_right _).mp ((b.gap i).2.trans_le reach))
  have hi : k ≤ i + n - 1 := Nat.find_min' ex (b.last_angle i).le
  refine ⟨k, lo, by omega, monotoneOn_of_le_succ Set.ordConnected_Icc ?_,
    antitoneOn_of_succ_le Set.ordConnected_Icc ?_⟩
  · intro j _ hj hj'
    have left : i < j := hj.1
    have right : j < k := hj'.2
    exact ((b.height_step_sign c left (by omega)).1.mpr
      (lt_of_not_ge (Nat.find_min ex right))).le
  · intro j _ hj hj'
    have left : k ≤ j := hj.1
    have right : j < i + n := hj'.2
    have past := reach.trans (sub_le_sub (b.strict_angles.monotone left) le_rfl)
    exact le_of_not_gt fun up =>
      past.not_gt ((b.height_step_sign c (i := i) (by omega) right).1.mp up)

theorem height_pos (lo : i + 1 < j) (hi : j < i + n) : 0 < H i j := by
  obtain ⟨_, head, tail⟩ := b.height_endpoints c i
  obtain ⟨first, last⟩ := b.height_first_last c i
  obtain ⟨k, hk, hk', up, down⟩ := b.height_rise_fall c i
  rcases le_total j k with hj | hj
  · rw [← head]
    exact first.trans_le (up ⟨by omega, hk⟩ ⟨lo.le, hj⟩ lo)
  · rw [← tail]
    exact last.trans_le (down ⟨hj, hi.le⟩ ⟨by omega, by omega⟩ (by omega))

theorem corner_left (lo : i + 1 < j) (hi : j < i + n) :
    0 < orient (P (V (a i))) (P (V (a (i + 1)))) (P (V (a j))) := by
  obtain ⟨L, pos, vec⟩ := b.vector c i
  rw [orient_eq_det₂, vec, det₂_smul_left]
  exact mul_pos pos (b.height_pos c lo hi)

theorem corner_ne (lo : i < j) (hi : j < i + n) : P (V (a i)) ≠ P (V (a j)) := by
  rcases (Nat.succ_le_of_lt lo).eq_or_lt with eq | lt
  · subst j
    obtain ⟨L, pos, vec⟩ := b.vector c i
    exact dist_pos.mp ((dist_of_sub_eq_unitDir pos.le vec).trans_gt pos)
  · have left := b.corner_left c lt hi
    rw [orient_swap] at left
    exact ne_of_orient_ne_zero (neg_pos.mp left).ne

theorem corner_injOn (r : ℕ) :
    Set.InjOn (fun i => P (V (a i))) (Set.Ico r (r + n)) := by
  rintro i ⟨li, ui⟩ j ⟨lj, uj⟩ eq
  rcases lt_trichotomy i j with lt | same | gt
  · exact (b.corner_ne c lt (by omega) eq).elim
  · exact same
  · exact (b.corner_ne c gt (by omega) eq.symm).elim

theorem corner_periodic : Function.Periodic (fun i => P (V (a i))) n :=
  fun i => congrArg P (b.closed c i)

theorem corner_image (r : ℕ) :
    (fun i => P (V (a i))) '' Set.Ico r (r + n) = Set.range (fun i => P (V (a i))) := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro _ ⟨j, rfl⟩
  have hn := b.three_le
  induction r with
  | zero =>
    have hj := Nat.mod_lt j (by omega : 0 < n)
    exact ⟨j % n, ⟨Nat.zero_le _, by omega⟩, (b.corner_periodic c).map_mod_nat j⟩
  | succ r ih =>
    obtain ⟨k, ⟨lo, hi⟩, eq⟩ := ih
    rcases lo.eq_or_lt with same | lt
    · subst k
      exact ⟨r + n, ⟨by omega, by omega⟩, (b.corner_periodic c r).trans eq⟩
    · exact ⟨k, ⟨lt, by omega⟩, eq⟩

theorem corner_left_of_ne (i : ℕ) {q : Pt} (hq : q ∈ Set.range (fun j => P (V (a j))))
    (tail : q ≠ P (V (a i))) (head : q ≠ P (V (a (i + 1)))) :
    0 < orient (P (V (a i))) (P (V (a (i + 1)))) q := by
  rw [← b.corner_image c i] at hq
  obtain ⟨j, ⟨lo, hi⟩, rfl⟩ := hq
  have ne : j ≠ i := fun eq => tail (by rw [eq])
  have ne' : j ≠ i + 1 := fun eq => head (by rw [eq])
  exact b.corner_left c (by omega) hi

end DirectionBlocks

theorem SortedDisk.corner_heights [DecidableEq ι] {b : ℕ} {s : ExchangeState ι}
    {rs : List ℤ} {ws : List ι} (d : SortedDisk F P b M h β s rs ws) :
    let t := s.run M rs ws
    let γ := SortingRun.replay M β rs
    ∃ n a, a 0 ∈ Set.Ico (0 : ℤ) M ∧ DirectionBlocks M γ n a ∧
      let p := fun i => t.P (t.V (a i))
      (∀ i j, i + 1 < j → j < i + n → 0 < cornerHeight t.V t.P γ a i j) ∧
      (∀ r, Set.InjOn p (Set.Ico r (r + n))) ∧
      ∀ i, ∀ q ∈ Set.range p, q ≠ p i → q ≠ p (i + 1) → 0 < orient (p i) (p (i + 1)) q := by
  obtain ⟨n, a, start, blocks⟩ := d.directionBlocks
  exact ⟨n, a, start, blocks, fun _ _ lo hi => blocks.height_pos d.lifted lo hi,
    blocks.corner_injOn d.lifted, fun i _ hq => blocks.corner_left_of_ne d.lifted i hq⟩

end DelaunayDirect.DelaunayCompletion.IndexedFaces
