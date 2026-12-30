module

public import DelaunayDirect.LowerGP.OrdinaryStop
public import DelaunayDirect.LowerGP.StepAngles
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set EuclideanGeometry OrdinaryStep

structure OrdinaryPath {R : ODERootData} (B : OrdinaryRun R) where
  P₀ : Ends Point
  H₀ : Ends ℝ
  θ₀ : ℝ
  ν : ℝ
  active₀ : P₀.Active B.L₀ θ₀ ν
  slack₀ : H₀.slack B.L₀ ∈ Ico 0 (2 * B.h)

namespace OrdinaryPath

variable {R : ODERootData} {B : OrdinaryRun R} (W : OrdinaryPath B)

def labels : ℕ → Ends ℝ
  | 0 => W.H₀
  | i + 1 =>
    let H := labels i
    H.advance (side B.h (H.slack (B.length i))) B.h

def slack (i : ℕ) : ℝ := (W.labels i).slack (B.length i)

def move (i : ℕ) : Side := side B.h (W.slack i)

def angle : ℕ → ℝ
  | 0 => W.θ₀
  | i + 1 => angle i + (W.move i).sign * turn B.h (B.length i) (param R (B.phase i))

def points : ℕ → Ends Point
  | 0 => W.P₀
  | i + 1 => (points i).step (W.move i) B.h (B.length i) (param R (B.phase i)) (W.angle i) W.ν

@[simp] theorem labels_zero : W.labels 0 = W.H₀ := rfl

@[simp] theorem slack_zero : W.slack 0 = W.H₀.slack B.L₀ := rfl

@[simp] theorem angle_zero : W.angle 0 = W.θ₀ := rfl

@[simp] theorem points_zero : W.points 0 = W.P₀ := rfl

@[simp] theorem move_zero : W.move 0 = .B := side_of_lt W.slack₀.2

variable (i : ℕ)
local notation "m" => W.move i
local notation "a" => param R (B.phase i)
local notation "d" => turn B.h (B.length i) a

theorem labels_succ : W.labels (i + 1) = (W.labels i).advance m B.h := rfl

theorem moving_label : (W.labels (i + 1)).moving m = (W.labels i).moving m + B.h := by
  rw [labels_succ, Ends.moving_advance]

theorem mean_inc : (W.labels (i + 1)).mean - (W.labels i).mean = B.h / 2 := by
  rw [labels_succ, Ends.mean_advance]

theorem mean_eq : (W.labels i).mean = W.H₀.mean + i * B.h / 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [eq_add_of_sub_eq' (W.mean_inc i), ih, Nat.cast_succ, add_mul, one_mul, add_div, add_assoc]

theorem slack_inc :
    W.slack (i + 1) - W.slack i = (W.move i).sign * B.h - loss B.h (B.length i) a := by
  rw [slack, labels_succ, B.length_succ, slack, Ends.slack_advance]

theorem angle_succ : W.angle (i + 1) = W.angle i + (W.move i).sign * d := rfl

theorem points_succ :
    W.points (i + 1) = (W.points i).step m B.h (B.length i) a (W.angle i) W.ν := rfl

def bearing : ℝ := direction m (W.angle i) W.ν a d

theorem moving_point :
    (W.points (i + 1)).moving m = (W.points i).moving m + displacement B.h (W.bearing i) := by
  rw [points_succ, Ends.moving_step, bearing]

theorem midX_inc :
    (W.points (i + 1)).midX - (W.points i).midX = B.h / 2 * cos (W.bearing i) := by
  rw [points_succ, Ends.midX_step, bearing]

variable {i} {ℓ₀ : ℝ} (V : B.Valid ℓ₀)
include V

theorem slack_mem (hi : i ≤ B.stop) : W.slack i ∈ Ico 0 (3 * B.h) := by
  induction i with
  | zero =>
    rw [slack_zero]
    exact ⟨W.slack₀.1, W.slack₀.2.trans (by linarith only [V.mesh.1])⟩
  | succ i ih =>
    have hp := (Nat.le_succ i).trans hi
    rw [slack, labels_succ, B.length_succ]
    exact (V.ordinaryStep hp).slack_mem (ih hp)

theorem active (hi : i ≤ B.stop) :
    (W.points i).Active (B.length i) (W.angle i) W.ν := by
  induction i with
  | zero => exact W.active₀
  | succ i ih =>
    have hp := (Nat.le_succ i).trans hi
    rw [points_succ, B.length_succ, angle_succ]
    exact (ih hp).step (V.ordinaryStep hp).step _

theorem dist_eq (hi : i ≤ B.stop) : dist (W.points i).A (W.points i).B = B.length i :=
  (W.active V hi).dist_eq

theorem label_bounds (hi : i ≤ B.stop) :
    (W.labels i).A - (W.labels i).B ∈ Ioc 0 (B.length i) := by
  obtain ⟨hl, hu⟩ := W.slack_mem V hi
  rw [slack, Ends.slack] at hl hu
  exact ⟨by linarith only [hu, V.mesh.1, V.mesh.2, (V.length_mem hi).1], sub_nonneg.mp hl⟩

theorem active_label_le (hi : i ≤ B.stop) :
    |(W.labels i).A - (W.labels i).B| ≤ dist (W.points i).A (W.points i).B := by
  obtain ⟨hp, hl⟩ := W.label_bounds V hi
  rw [W.dist_eq V hi, abs_of_pos hp]
  exact hl

theorem boundary_angle (hi : i < B.stop) :
    ∠ ((W.points i).moving m) ((W.points i).fixed m) ((W.points (i + 1)).moving m) = d := by
  rw [points_succ]
  exact (W.active V hi.le).angle_fixed (V.ordinaryStep hi.le).step m

theorem oppositeAngle_old (hi : i < B.stop) :
    (W.points i).oppositeAngle ((W.points (i + 1)).moving m) = π - a := by
  rw [points_succ]
  exact (W.active V hi.le).oppositeAngle_old (V.ordinaryStep hi.le).step m

theorem oppositeAngle_new (hi : i < B.stop) :
    (W.points (i + 1)).oppositeAngle ((W.points i).moving m) = a - d := by
  rw [points_succ]
  exact (W.active V hi.le).oppositeAngle_new (V.ordinaryStep hi.le).step m

theorem last_angle (hne : 1 ≤ B.stop) :
    let j := B.stop - 1
    let b := param R (B.phase j)
    (W.points B.stop).oppositeAngle ((W.points j).moving (W.move j)) =
      b - turn B.h (B.length j) b := by
  have he := W.oppositeAngle_new V (Nat.sub_lt hne Nat.one_pos)
  rw [Nat.sub_add_cancel hne] at he
  exact he

end OrdinaryPath

end DelaunayDirect.LowerGP
