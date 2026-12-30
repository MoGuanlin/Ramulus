module

public import DelaunayDirect.DelaunayCompletion.CapParameters
public import DelaunayDirect.DelaunayCompletion.PlanarDirections
import Mathlib.Tactic.Module

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Real InnerProductGeometry
open scoped EuclideanGeometry

structure StraightCap where
  X : Pt
  Y : Pt
  L : ℝ
  α : ℝ
  ω : ℝ
  h : ℝ
  m : ℕ
  φ : ℝ
  base : Y - X = L • unitDir α
  length_pos : 0 < L
  omega_pos : 0 < ω
  step_pos : 0 < h
  side : CapSide L ω h m φ

def CapBoundary.Admissible.straightCap {b : ℕ} {D : CapBoundary b} {h : ℝ}
    {m : ℤ → ℕ} {φ : ℤ → ℝ} (ha : D.Admissible h m φ) (i : ℤ) (X Y : Pt)
    (base : Y - X = D.L i • unitDir (D.α i)) : StraightCap :=
  ⟨X, Y, D.L i, D.α i, D.ω i, h, m i, φ i, base, D.length_pos i,
    (D.acute i).1, ha.step_pos, ha.side i⟩

namespace StraightCap

variable (C : StraightCap)

def Z : Pt := (1 / 2 : ℝ) • (C.X + C.Y) - (tan C.φ / 2) • J (C.Y - C.X)

def A (k : ℕ) : Pt := C.Z + ((k : ℝ) / C.m) • (C.X - C.Z)

def B (k : ℕ) : Pt := C.Z + ((k : ℝ) / C.m) • (C.Y - C.Z)

theorem m_pos : 0 < (C.m : ℝ) := Nat.cast_pos.mpr C.side.count_pos

theorem leg_pos : 0 < C.m * C.h := mul_pos C.m_pos C.step_pos

theorem phi_pos : 0 < C.φ := (C.side.acute C.omega_pos).1

theorem phi_lt_pi : C.φ < π := C.side.angle_lt.trans (half_lt_self pi_pos)

theorem sin_pos : 0 < sin C.φ := sin_pos_of_pos_of_lt_pi C.phi_pos C.phi_lt_pi

@[simp] theorem A_zero : C.A 0 = C.Z := by simp [A]

@[simp] theorem B_zero : C.B 0 = C.Z := by simp [B]

@[simp] theorem A_m : C.A C.m = C.X := by simp [A, div_self C.m_pos.ne']

@[simp] theorem B_m : C.B C.m = C.Y := by simp [B, div_self C.m_pos.ne']

theorem length_eq : C.L = 2 * C.m * C.h * cos C.φ := by
  have hd : 0 < 2 * C.m * C.h := mul_pos (mul_pos two_pos C.m_pos) C.step_pos
  rw [mul_comm _ (cos C.φ), (eq_div_iff hd.ne').mp C.side.cos_eq]

theorem Z_sub_X : C.Z - C.X = (C.m * C.h) • unitDir (C.α - C.φ) := by
  have hc : 0 < cos C.φ :=
    cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans C.phi_pos, C.side.angle_lt⟩
  calc
    C.Z - C.X = (1 / 2 : ℝ) • (C.Y - C.X) - (tan C.φ / 2) • J (C.Y - C.X) := by
      unfold Z
      module
    _ = _ := by
      rw [C.base, J_smul, C.length_eq, unitDir_sub, ← tan_mul_cos hc.ne']
      module

theorem Y_sub_Z : C.Y - C.Z = (C.m * C.h) • unitDir (C.α + C.φ) := by
  rw [← sub_sub_sub_cancel_right C.Y C.Z C.X, C.base, C.Z_sub_X, C.length_eq,
    unitDir_sub, unitDir_add]
  module

theorem leg_lengths : dist C.X C.Z = C.m * C.h ∧ dist C.Z C.Y = C.m * C.h :=
  ⟨dist_of_sub_eq_unitDir C.leg_pos.le C.Z_sub_X,
    dist_of_sub_eq_unitDir C.leg_pos.le C.Y_sub_Z⟩

theorem angle_X : ∠ C.Y C.X C.Z = C.φ := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, C.base, C.Z_sub_X,
    angle_smul_left_of_pos _ _ C.length_pos, angle_smul_right_of_pos _ _ C.leg_pos,
    angle_unitDir, sub_sub_cancel, arccos_cos C.phi_pos.le C.phi_lt_pi.le]

theorem angle_Y : ∠ C.Z C.Y C.X = C.φ := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← neg_sub C.Y C.Z,
    ← neg_sub C.Y C.X, angle_neg_neg, C.Y_sub_Z, C.base,
    angle_smul_left_of_pos _ _ C.leg_pos, angle_smul_right_of_pos _ _ C.length_pos,
    angle_unitDir, add_sub_cancel_left, arccos_cos C.phi_pos.le C.phi_lt_pi.le]

private theorem row_scale (k : ℕ) : (k : ℝ) / C.m * (C.m * C.h) = k * C.h := by
  rw [← mul_assoc, div_mul_cancel₀ _ C.m_pos.ne']

theorem Z_sub_A (k : ℕ) : C.Z - C.A k = (k * C.h) • unitDir (C.α - C.φ) := by
  rw [A, sub_add_eq_sub_sub, sub_self, zero_sub, ← smul_neg, neg_sub, C.Z_sub_X,
    smul_smul, C.row_scale]

theorem B_sub_Z (k : ℕ) : C.B k - C.Z = (k * C.h) • unitDir (C.α + C.φ) := by
  rw [B, add_sub_cancel_left, C.Y_sub_Z, smul_smul, C.row_scale]

theorem A_step (k : ℕ) : C.A k - C.A (k + 1) = C.h • unitDir (C.α - C.φ) := by
  rw [← sub_sub_sub_cancel_left (C.A (k + 1)) (C.A k) C.Z, C.Z_sub_A, C.Z_sub_A,
    Nat.cast_add, Nat.cast_one]
  module

theorem B_step (k : ℕ) : C.B (k + 1) - C.B k = C.h • unitDir (C.α + C.φ) := by
  rw [← sub_sub_sub_cancel_right (C.B (k + 1)) (C.B k) C.Z, C.B_sub_Z, C.B_sub_Z,
    Nat.cast_add, Nat.cast_one]
  module

def path (s : ℕ) : Pt := if s ≤ C.m then C.A (C.m - s) else C.B (s - C.m)

theorem path_first {s : ℕ} (hs : s ≤ C.m) : C.path s = C.A (C.m - s) := ite_eq_left hs

theorem path_second {s : ℕ} (hs : C.m ≤ s) : C.path s = C.B (s - C.m) := by
  rcases hs.eq_or_lt with rfl | h
  · simp [path]
  · exact ite_eq_right h.not_ge

theorem path_endpoints : C.path 0 = C.X ∧ C.path C.m = C.Z ∧ C.path (2 * C.m) = C.Y := by
  rw [C.path_first (Nat.zero_le _), C.path_first le_rfl, C.path_second (by omega : C.m ≤ 2 * C.m),
    show 2 * C.m - C.m = C.m by omega]
  simp

def arg (s : ℕ) : ℝ := if s < C.m then C.α - C.φ else C.α + C.φ

theorem path_step (i : Fin (2 * C.m)) :
    C.path (i.val + 1) - C.path i = C.h • unitDir (C.arg i) ∧
    dist (C.path i) (C.path (i.val + 1)) = C.h := by
  obtain ⟨s, _⟩ := i
  suffices hv : C.path (s + 1) - C.path s = C.h • unitDir (C.arg s) from
    ⟨hv, dist_of_sub_eq_unitDir C.step_pos.le hv⟩
  by_cases h : s < C.m
  · rw [arg, ite_eq_left h]
    rw [C.path_first h, C.path_first h.le, show C.m - s = C.m - (s + 1) + 1 by omega]
    exact C.A_step _
  · rw [arg, ite_eq_right h]
    have hm : C.m ≤ s := le_of_not_gt h
    rw [C.path_second (by omega : C.m ≤ s + 1), C.path_second hm,
      show s + 1 - C.m = s - C.m + 1 by omega]
    exact C.B_step _

def width (k : ℕ) : ℝ := (k : ℝ) / C.m * C.L

def height (P : Pt) : ℝ := det₂ (unitDir C.α) (P - C.Z)

theorem row_vector (k : ℕ) : C.B k - C.A k = C.width k • unitDir C.α := by
  rw [width, mul_smul, ← C.base]
  unfold A B
  module

theorem width_pos {k : ℕ} (hk : 0 < k) : 0 < C.width k :=
  mul_pos (div_pos (Nat.cast_pos.mpr hk) C.m_pos) C.length_pos

theorem row_length (k : ℕ) : dist (C.A k) (C.B k) = C.width k :=
  dist_of_sub_eq_unitDir
    (mul_nonneg (div_nonneg (Nat.cast_nonneg k) C.m_pos.le) C.length_pos.le) (C.row_vector k)

@[simp] theorem height_Z : C.height C.Z = 0 := by simp [height, det₂, x, y]

theorem height_A (k : ℕ) : C.height (C.A k) = k * C.h * sin C.φ := by
  rw [height, ← neg_sub C.Z (C.A k), C.Z_sub_A, ← neg_smul, det₂_unitDir_smul,
    show C.α - C.φ - C.α = -C.φ by ring, sin_neg, neg_mul_neg]

theorem height_B (k : ℕ) : C.height (C.B k) = k * C.h * sin C.φ := by
  rw [height, C.B_sub_Z, det₂_unitDir_smul, add_sub_cancel_left]

theorem height_step (k : ℕ) :
    C.height (C.A (k + 1)) - C.height (C.A k) = C.h * sin C.φ := by
  rw [C.height_A, C.height_A, Nat.cast_add, Nat.cast_one]
  ring

theorem height_strictMono : StrictMono (fun k => C.height (C.A k)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  apply sub_pos.mp
  rw [C.height_step]
  exact mul_pos C.step_pos C.sin_pos

theorem orient_row (k : ℕ) (P : Pt) :
    orient (C.A k) (C.B k) P = C.width k * (C.height P - C.height (C.A k)) := by
  rw [orient_eq_det₂, C.row_vector, det₂_smul_left, height, height, ← det₂_sub_right,
    sub_sub_sub_cancel_right]

theorem orient_neg : orient C.X C.Y C.Z < 0 := by
  have he := C.orient_row C.m C.Z
  rw [C.height_A, C.A_m, C.B_m, C.height_Z, zero_sub, mul_neg] at he
  rw [he]
  exact neg_lt_zero.mpr (mul_pos (C.width_pos C.side.count_pos) (mul_pos C.leg_pos C.sin_pos))

theorem orient_lower (k : ℕ) :
    orient (C.A k) (C.B k) (C.A (k + 1)) = C.width k * (C.h * sin C.φ) := by
  rw [C.orient_row, C.height_step]

theorem orient_upper (k : ℕ) :
    orient (C.A (k + 1)) (C.B k) (C.B (k + 1)) = C.width (k + 1) * (C.h * sin C.φ) := by
  rw [orient_swap, C.orient_row, C.height_B, ← C.height_A k,
    ← neg_sub (C.height (C.A (k + 1))) (C.height (C.A k)), C.height_step, mul_neg, neg_neg]

theorem upper_pos (k : ℕ) : 0 < orient (C.A (k + 1)) (C.B k) (C.B (k + 1)) := by
  rw [C.orient_upper]
  exact mul_pos (C.width_pos (Nat.succ_pos k)) (mul_pos C.step_pos C.sin_pos)

theorem apex_pos : 0 < orient C.Z (C.B 1) (C.A 1) := by
  have hp := C.upper_pos 0
  rw [C.B_zero, orient_cyclic] at hp
  exact hp

theorem trapezoid_pos {k : ℕ} (hk : k ∈ Set.Ico 1 C.m) :
    0 < orient (C.A k) (C.B k) (C.A (k + 1)) ∧
    0 < orient (C.A (k + 1)) (C.B k) (C.B (k + 1)) := by
  rw [C.orient_lower]
  exact ⟨mul_pos (C.width_pos hk.1) (mul_pos C.step_pos C.sin_pos), C.upper_pos k⟩

theorem base_face :
    0 < orient C.X (C.B (C.m - 1)) C.Y ∧ ∠ (C.B (C.m - 1)) C.Y C.X = C.φ := by
  have hm : C.m - 1 + 1 = C.m := Nat.sub_add_cancel C.side.count_pos
  have hp := C.upper_pos (C.m - 1)
  rw [hm, C.A_m, C.B_m] at hp
  refine ⟨hp, ?_⟩
  have hv := C.B_step (C.m - 1)
  rw [hm, C.B_m] at hv
  rw [← C.angle_Y]
  apply EuclideanGeometry.angle_smul_left_of_pos _ (one_div_pos.mpr C.m_pos)
  rw [vsub_eq_sub, vsub_eq_sub, ← neg_sub C.Y C.Z, ← neg_sub C.Y (C.B (C.m - 1)),
    C.Y_sub_Z, hv, smul_neg, smul_smul, ← mul_assoc, div_mul_cancel₀ _ C.m_pos.ne', one_mul]

theorem single_face (hm : C.m = 1) :
    C.A 1 = C.X ∧ C.B 1 = C.Y ∧ 0 < orient C.Z C.Y C.X ∧ Set.Ico 1 C.m = ∅ := by
  have ha := hm ▸ C.A_m
  have hb := hm ▸ C.B_m
  exact ⟨ha, hb, by simpa only [ha, hb] using C.apex_pos, by simp [hm]⟩

end StraightCap
end DelaunayDirect.DelaunayCompletion
