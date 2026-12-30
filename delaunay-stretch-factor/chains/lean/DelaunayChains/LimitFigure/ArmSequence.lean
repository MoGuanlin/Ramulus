import DelaunayChains.LimitFigure.RunBounds
import DelaunayChains.LimitFigure.RunStep

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

def armArg (fig : LimitFigureBounds) (y : ℕ → ℝ × ℝ) : ℕ → ℝ
  | 0 => -fig.H
  | n + 1 => j_arg fig.wfun (y n).1 (y n).2

structure Arm (fig : LimitFigureBounds) where
  y : ℕ → ℝ × ℝ
  s : ℕ → ℝ → ℝ
  mem : ∀ n, y n ∈ boxB
  continuous : ∀ n, ContinuousOn (s n) (Icc (armArg fig y n) (y n).1)
  control : ∀ n, ∀ x ∈ Icc (armArg fig y n) (y n).1, IsControl fig.C_star x (s n x)

def switchState (fig : LimitFigureBounds) (y : ℝ × ℝ) (p : RunState) : RunState :=
  let u := y.1 + y.2 - fig.wfun y.2
  let h := rho_ratio fig.wfun y.2 * p.h
  ⟨h, p.X + 2 * h * sin u, p.F + 2 * h⟩

namespace Arm

variable {fig : LimitFigureBounds} (A : Arm fig)

abbrev a (n : ℕ) : ℝ := armArg fig A.y n
abbrev g (n : ℕ) : ℝ := (A.y n).1

@[simp] theorem a_zero : A.a 0 = -fig.H := rfl

theorem a_succ (n : ℕ) : A.a (n + 1) = j_arg fig.wfun (A.g n) (A.y n).2 := rfl

theorem a_lt_g (n : ℕ) : A.a n < A.g n := by
  cases n with
  | zero =>
    obtain ⟨hl, hr⟩ := switch_order fig (A.mem 0) (A.mem 0)
    exact hl.trans hr
  | succ n => exact (switch_order fig (A.mem n) (A.mem (n + 1))).2

theorem a_mem (n : ℕ) : A.a n ∈ J_anchor fig.H := by
  cases n with
  | zero => exact ⟨le_rfl, (A.a_lt_g 0).le.trans (g_mem_anchor fig (A.mem 0)).2⟩
  | succ n => exact j_mem_anchor fig (A.mem n)

theorem interval_subset (n : ℕ) : Icc (A.a n) (A.g n) ⊆ J_anchor fig.H :=
  Icc_subset_Icc (A.a_mem n).1 (g_mem_anchor fig (A.mem n)).2

theorem span (n : ℕ) : A.g n - A.a n ∈ Ioc (0 : ℝ) (456 / 1000) :=
  ⟨sub_pos.mpr (A.a_lt_g n), run_span_le fig (A.a_mem n) (g_mem_anchor fig (A.mem n))⟩

def start : ℕ → RunState
  | 0 => ⟨fig.H, 2 * fig.H * sin fig.H, 2 * fig.H⟩
  | n + 1 => switchState fig (A.y n) (runFlow (A.a n) (A.s n) (start n) (A.g n))

def run (n : ℕ) : ℝ → RunState := runFlow (A.a n) (A.s n) (A.start n)

abbrev finish (n : ℕ) : RunState := A.run n (A.g n)

@[simp] theorem start_zero : A.start 0 = ⟨fig.H, 2 * fig.H * sin fig.H, 2 * fig.H⟩ := rfl

theorem start_succ (n : ℕ) : A.start (n + 1) = switchState fig (A.y n) (A.finish n) := rfl

@[simp] theorem run_initial (n : ℕ) : A.run n (A.a n) = A.start n :=
  runFlow_initial _ _ _

theorem isRun (n : ℕ) :
    IsRun fig.C_star (A.a n) (A.g n) (A.s n) (fun x => (A.run n x).h)
      (fun x => (A.run n x).X) (fun x => (A.run n x).F) :=
  runFlow_isRun (A.start n) (A.continuous n) (A.control n)

theorem start_height_succ (n : ℕ) :
    (A.start (n + 1)).h = rho_ratio fig.wfun (A.y n).2 * (A.finish n).h := rfl

theorem start_height_pos (n : ℕ) : 0 < (A.start n).h := by
  induction n with
  | zero => exact fig.hH_root.1
  | succ n ih =>
    rw [A.start_height_succ]
    exact mul_pos (fig.hstrip_rho _ (A.mem n)).1 (runHeight_pos ih (A.a n) (A.s n) (A.g n))

theorem run_height_pos (n : ℕ) (x : ℝ) : 0 < (A.run n x).h :=
  runHeight_pos (A.start_height_pos n) (A.a n) (A.s n) x

theorem run_height_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (A.a n) (A.g n)) :
    (A.run n x).h ≤ (A.start n).h :=
  (runFlow_bounds (A.start_height_pos n) (A.continuous n) (A.control n) hx).2.1

theorem height_decay (n : ℕ) : (A.start (n + 1)).h < 5 / 100 * (A.start n).h := by
  rw [A.start_height_succ]
  have hb := A.run_height_le n (right_mem_Icc.mpr (A.a_lt_g n).le)
  exact (mul_lt_mul_of_pos_right (fig.hstrip_rho _ (A.mem n)).2
    (A.run_height_pos n (A.g n))).trans_le (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem start_height_le (n : ℕ) : (A.start n).h ≤ fig.H * (5 / 100) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (A.height_decay n).le.trans ?_
    rw [pow_succ, ← mul_assoc, mul_comm (5 / 100 : ℝ)]
    exact mul_le_mul_of_nonneg_right ih (by norm_num)

theorem run_increments (n : ℕ) {x : ℝ} (hx : x ∈ Icc (A.a n) (A.g n)) :
    |(A.run n x).X - (A.start n).X| ≤ (A.run n x).F - (A.start n).F ∧
    (A.run n x).F - (A.start n).F < (A.start n).h := by
  have hp := A.run_height_pos n (A.a n)
  have hi := (A.isRun n).increments hp (left_mem_Icc.mpr (A.a_lt_g n).le) hx hx.1
  have hl := (A.isRun n).label_sub_lt_height hp fig (A.interval_subset n) hx
  simpa only [run_initial] using And.intro hi.1 hl

theorem switch_increments (n : ℕ) :
    |(A.start (n + 1)).X - (A.finish n).X| ≤ (A.start (n + 1)).F - (A.finish n).F ∧
    (A.start (n + 1)).F - (A.finish n).F = 2 * (A.start (n + 1)).h := by
  have hp := A.start_height_pos (n + 1)
  rw [A.start_succ] at hp ⊢
  simp only [switchState, add_sub_cancel_left, and_true] at hp ⊢
  have hn := (mul_pos zero_lt_two hp).le
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (abs_sin_le_one _)

def gain (n : ℕ) : ℝ := (A.start (n + 1)).F - (A.start n).F

theorem step_increments (n : ℕ) :
    |(A.start (n + 1)).X - (A.start n).X| ≤ A.gain n ∧
    A.gain n ≤ 11 / 10 * (A.start n).h := by
  obtain ⟨hr, hf⟩ := A.run_increments n (right_mem_Icc.mpr (A.a_lt_g n).le)
  obtain ⟨hs, he⟩ := A.switch_increments n
  unfold gain
  unfold finish at hs he
  constructor
  · refine (abs_sub_le _ (A.run n (A.g n)).X _).trans ?_
    linarith only [hr, hs]
  · linarith only [hf, he, A.height_decay n]

theorem gain_nonneg (n : ℕ) : 0 ≤ A.gain n := (abs_nonneg _).trans (A.step_increments n).1

end Arm

end

end DelaunayChains.LimitFigure
