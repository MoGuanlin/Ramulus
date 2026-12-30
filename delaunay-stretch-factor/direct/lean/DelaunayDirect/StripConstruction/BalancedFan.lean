module

public import DelaunayDirect.Basic
public import DelaunayDirect.StripConstruction.FanAngle
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction

open Real

def ray (D θ : ℝ) : Pt := !₂[D * cos θ, D * sin θ]

theorem dist_of_ray {A B : Pt} {D θ : ℝ} (h : A - B = ray D θ) (hD : 0 < D) :
    dist A B = D := by
  rw [dist_eq_norm, h, ← dist_zero_right]
  apply (sq_eq_sq₀ dist_nonneg hD.le).mp
  rw [dist_sq_coordinates]
  simp [ray, x, y]
  linear_combination D ^ 2 * sin_sq_add_cos_sq θ

def det (a b : Pt) : ℝ := x a * y b - y a * x b

def PositiveFace (A B C : Pt) : Prop := 0 < det (C - B) (A - B)

theorem positive_at_first (A B C : Pt) :
    PositiveFace A B C ↔ 0 < det (A - B) (A - C) := by
  unfold PositiveFace det x y
  simp only [PiLp.sub_apply]
  ring_nf

theorem det_ray_pos {D E α β : ℝ} (hD : 0 < D) (hE : 0 < E)
    (h : 0 < β - α ∧ β - α < π) : 0 < det (ray D α) (ray E β) := by
  have he : det (ray D α) (ray E β) = D * E * sin (β - α) := by
    simp [ray, det, x, y, sin_sub]
    ring
  rw [he]
  exact mul_pos (mul_pos hD hE) (sin_pos_of_pos_of_lt_pi h.1 h.2)

structure ActiveEdge where
  A : Pt
  B : Pt
  D : ℝ
  r : ℝ
  L : ℝ
  pos : 0 < D
  cross : A - B = ray D r

def ActiveEdge.low (e : ActiveEdge) : ℝ := e.L - e.D

theorem ActiveEdge.length (e : ActiveEdge) : dist e.A e.B = e.D := dist_of_ray e.cross e.pos

theorem ActiveEdge.tight (e : ActiveEdge) : e.L - e.low = dist e.A e.B := by
  rw [e.length, ActiveEdge.low, sub_sub_cancel]

namespace Fan

def base : Pt := !₂[0, -1]

variable {n : ℕ} (F : Fan n)

def P (j : ℕ) : Pt := !₂[sin (2 * (j * F.u)), cos (2 * (j * F.u))]
def label (j : ℕ) : ℝ := 2 * j * sin F.u

theorem seam : F.P 0 = !₂[0, 1] ∧ F.label 0 = 0 := by simp [P, label]

theorem angle_le {j : ℕ} (hj : j ≤ n) : j * F.u ≤ F.b :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) F.u_pos.le).trans_eq F.n_mul_u

theorem u_lt_pi : F.u < π := by
  have h := F.angle_le (show 1 ≤ n from le_trans (by decide) F.hn)
  simp only [Nat.cast_one, one_mul] at h
  linarith [F.hb.2, pi_gt_three]

theorem sin_pos : 0 < sin F.u := sin_pos_of_pos_of_lt_pi F.u_pos F.u_lt_pi

theorem spoke_pos {j : ℕ} (hj : j ≤ n) : 0 < 2 * cos (j * F.u) := by
  have h : 0 ≤ j * F.u := mul_nonneg (Nat.cast_nonneg _) F.u_pos.le
  exact mul_pos (by norm_num) (cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos], by linarith [F.angle_le hj, F.hb.2, pi_gt_three]⟩)

theorem spoke (j : ℕ) :
    F.P j - base = ray (2 * cos (j * F.u)) (π / 2 - j * F.u) := by
  ext i
  fin_cases i <;> simp [P, base, ray, cos_pi_div_two_sub, sin_pi_div_two_sub,
    sin_two_mul, cos_two_mul] <;> ring

theorem step (j : ℕ) :
    F.P (j + 1) - F.P j = ray (2 * sin F.u) (-((2 * j + 1) * F.u)) := by
  have hd : (2 * (((j : ℝ) + 1) * F.u) - 2 * (j * F.u)) / 2 = F.u := by ring
  have hs : (2 * (((j : ℝ) + 1) * F.u) + 2 * (j * F.u)) / 2 = (2 * j + 1) * F.u := by ring
  ext i
  fin_cases i <;> simp [P, ray, sin_sub_sin, cos_sub_cos, hd, hs]
  ring

theorem face_pos {j : ℕ} (hj : j + 1 ≤ n) : PositiveFace (F.P j) base (F.P (j + 1)) := by
  rw [PositiveFace, F.spoke, F.spoke]
  apply det_ray_pos (F.spoke_pos hj) (F.spoke_pos (by omega))
  push_cast
  constructor <;> linarith [F.u_pos, F.u_lt_pi]

theorem spoke_length {j : ℕ} (hj : j ≤ n) : dist (F.P j) base = 2 * cos (j * F.u) :=
  dist_of_ray (F.spoke j) (F.spoke_pos hj)

theorem step_length (j : ℕ) : dist (F.P (j + 1)) (F.P j) = 2 * sin F.u :=
  dist_of_ray (F.step j) (mul_pos (by norm_num) F.sin_pos)

theorem step_tight (j : ℕ) : F.label (j + 1) - F.label j = dist (F.P (j + 1)) (F.P j) := by
  rw [F.step_length]
  simp only [label, Nat.cast_add, Nat.cast_one]
  ring

theorem last_label : F.label n = 2 * cos F.b := by
  rw [label, mul_assoc, show (n : ℝ) * sin F.u = cos F.b from F.balance]

theorem spoke_feasible {j : ℕ} (hj : j ≤ n) : |F.label j - 0| ≤ dist (F.P j) base := by
  have hs := F.sin_pos
  rw [sub_zero, abs_of_nonneg (by unfold label; positivity), F.spoke_length hj]
  calc
    F.label j ≤ F.label n := by unfold label; gcongr
    _ = 2 * cos F.b := F.last_label
    _ ≤ _ := mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg (Nat.cast_nonneg _) F.u_pos.le) (by linarith [F.hb.2, pi_gt_three])
      (F.angle_le hj)) (by norm_num)

def initial : ActiveEdge where
  A := F.P n
  B := base
  D := 2 * cos F.b
  r := π / 2 - F.b
  L := 2 * cos F.b
  pos := by simpa only [F.n_mul_u] using F.spoke_pos (le_refl n)
  cross := by simpa only [F.n_mul_u] using F.spoke n

theorem initial_data : F.initial.L = F.label n ∧ F.initial.low = 0 ∧
    x F.initial.A = sin (2 * F.b) ∧ 82 / 100 < F.initial.r ∧ F.initial.r < 135 / 100 := by
  simp only [initial, ActiveEdge.low, sub_self, F.last_label, x, P, F.n_mul_u]
  simp
  constructor <;> linarith [F.hb.1, F.hb.2, pi_gt_d2, pi_lt_d2]

theorem initial_x : x F.initial.A = F.initial.D * sin F.b := by
  rw [F.initial_data.2.2.1, sin_two_mul]
  change _ = 2 * cos F.b * sin F.b
  ring

end Fan
end DelaunayDirect.StripConstruction
