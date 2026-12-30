module

public import DelaunayDirect.LowerGP.ClosingAngle
import Mathlib.Algebra.Order.Group.MinMax

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology EuclideanGeometry

namespace ClosingFan

def d (h L : ℝ) : ℝ := turn h L (angle h L)

def length (h L : ℝ) (i : ℕ) : ℝ := fanLength L (angle h L) (d h L) i

variable {h L : ℝ} {i : ℕ}
local notation "J" => count h L
local notation "b" => angle h L
local notation "j" => (J - 1 : ℕ)

namespace Valid

variable (V : Valid h L)
include V

theorem step : Step h L b := by
  have ha := angle_acute (mem_Icc_of_Ioo V.angle_spec.1)
  exact ⟨V.mesh.1, V.mesh.2, ha.1, ha.2.le⟩

theorem count_pos : 0 < J := two_pos.trans_le V.two_le_count

theorem d_eq : d h L = b / J := by
  have hb := mem_Icc_of_Ioo V.angle_spec.1
  have hj : (0 : ℝ) < J := Nat.cast_pos.mpr V.count_pos
  have he := V.angle_spec.2
  rw [lhs, rhs, div_eq_div_iff (denominator_pos V.two_le_count hb).ne'
    (mul_pos hj V.mesh.1).ne', mul_left_comm (sin b), mul_left_comm L] at he
  rw [d, turn, mul_comm h, mul_left_cancel₀ hj.ne' he, mul_div_cancel_left₀ _ V.step.length_pos.ne']
  have hd := subangle_mem V.two_le_count hb
  exact arcsin_sin ((neg_nonpos.mpr pi_div_two_pos.le).trans hd.1.le)
    (hd.2.le.trans V.step.a_le)

theorem d_mem : d h L ∈ Ioo 0 (π / 2) := ⟨V.step.turn_pos, V.step.turn_lt_pi_div_two⟩

theorem count_mul_d : J * d h L = b := by
  rw [V.d_eq, mul_div_cancel₀ _ (Nat.cast_pos.mpr V.count_pos).ne']

theorem angle_lt_iff : i * d h L < b ↔ i < J := by
  calc
    _ ↔ i * d h L < J * d h L := by rw [V.count_mul_d]
    _ ↔ _ := by rw [mul_lt_mul_iff_left₀ V.d_mem.1, Nat.cast_lt]

theorem angle_lt (hi : i < J) : i * d h L < b := V.angle_lt_iff.mpr hi

theorem step_iff (hi : i < J) :
    Step h (length h L i) (b - i * d h L) ↔ i + 1 < J :=
  ⟨fun S => V.angle_lt_iff.mp ((V.step.lt_fanLength_iff (V.angle_lt hi)).mp S.h_lt),
    fun hn => V.step.fanStep (V.angle_lt hn)⟩

theorem last_lt : j < J := Nat.sub_lt V.count_pos Nat.one_pos

theorem last_param : fanParam b (d h L) j = d h L := by
  rw [← sub_eq_zero, ← fanParam_succ, Nat.sub_add_cancel V.count_pos, fanParam,
    V.count_mul_d, sub_self]

theorem last_length : length h L j = h := by
  apply V.step.fanLength_eq_h
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel V.count_pos]
  exact V.count_mul_d

theorem length_le_count_mul_mesh : L ≤ J * h := by
  have hl : L - j * h ≤ length h L j := V.step.sub_le_fanLength (V.angle_lt V.last_lt)
  rwa [V.last_length, sub_le_iff_le_add', ← add_one_mul, ← Nat.cast_succ,
    Nat.succ_eq_add_one, Nat.sub_add_cancel V.count_pos] at hl

end Valid

structure Path (h L : ℝ) where
  P₀ : Ends Point
  H₀ : Ends ℝ
  θ₀ : ℝ
  valid : Valid h L
  active₀ : P₀.Active L θ₀ 1
  gap₀ : H₀.A - H₀.B ∈ Icc 0 L

namespace Path

variable (W : Path h L)

def points : ℕ → Ends Point := W.P₀.fan .B h L b W.θ₀ 1

@[simp] theorem points_zero : W.points 0 = W.P₀ := rfl

@[simp] theorem fixed_A (i : ℕ) : (W.points i).A = W.P₀.A :=
  W.P₀.fixed_fan .B h L b W.θ₀ 1 i

theorem points_succ (i : ℕ) :
    W.points (i + 1) = (W.points i).step .B h (length h L i) (b - i * d h L)
      (W.θ₀ + i * d h L) 1 := by
  rw [points, Ends.fan_succ, Side.sign, one_mul]
  rfl

theorem active (hi : i < J) :
    (W.points i).Active (length h L i) (W.θ₀ + i * d h L) 1 := by
  have ha := W.active₀.fan W.valid.step .B (W.valid.angle_lt hi)
  rw [Side.sign, one_mul] at ha
  exact ha

theorem dist_eq (hi : i < J) : dist W.P₀.A (W.points i).B = length h L i := by
  rw [← W.fixed_A i]
  exact (W.active hi).dist_eq

theorem last_dist : dist W.P₀.A (W.points j).B = h :=
  (W.dist_eq W.valid.last_lt).trans W.valid.last_length

theorem last_angle :
    ∠ W.P₀.A (W.points (j - 1)).B (W.points j).B = d h L := by
  have he : (W.points j).oppositeAngle (W.points (j - 1)).B = fanParam b (d h L) j :=
    W.active₀.fan_last_angle W.valid.step .B (W.valid.angle_lt W.valid.last_lt)
      (Nat.sub_pos_of_lt W.valid.two_le_count)
  rwa [Ends.oppositeAngle, W.fixed_A, W.valid.last_param] at he

def label (i : ℕ) : ℝ := min W.H₀.A (W.H₀.B + i * h)

@[simp] theorem label_zero : W.label 0 = W.H₀.B := by
  simp [label, min_eq_right (sub_nonneg.mp W.gap₀.1)]

@[simp] theorem label_count : W.label J = W.H₀.A :=
  min_eq_left (sub_le_iff_le_add'.mp (W.gap₀.2.trans W.valid.length_le_count_mul_mesh))

theorem label_inc (i : ℕ) : W.label (i + 1) - W.label i ∈ Icc 0 h := by
  simp only [label, Nat.cast_succ, add_mul, one_mul, ← add_assoc, mem_Icc,
    sub_nonneg, sub_le_iff_le_add']
  refine ⟨min_le_min le_rfl (le_add_of_nonneg_right W.valid.mesh.1.le), ?_⟩
  rw [← min_add_add_right]
  exact min_le_min (le_add_of_nonneg_right W.valid.mesh.1.le) le_rfl

theorem label_diff (i : ℕ) :
    W.H₀.A - W.label i = max 0 (W.H₀.A - W.H₀.B - i * h) := by
  rw [label, ← max_sub_sub_left, sub_self, sub_add_eq_sub_sub]

theorem label_bounds (hi : i < J) : W.H₀.A - W.label i ∈ Icc 0 (length h L i) := by
  have ha := W.valid.angle_lt hi
  rw [W.label_diff]
  refine ⟨le_max_left .., ?_⟩
  calc
    _ ≤ max 0 (L - i * h) := max_le_max le_rfl (sub_le_sub W.gap₀.2 le_rfl)
    _ ≤ _ := max_le (W.valid.step.fanLength_pos ha).le (W.valid.step.sub_le_fanLength ha)

theorem active_label_le (hi : i < J) :
    |W.H₀.A - W.label i| ≤ dist W.P₀.A (W.points i).B := by
  rw [W.dist_eq hi, abs_of_nonneg (W.label_bounds hi).1]
  exact (W.label_bounds hi).2

def vertex (i : ℕ) : Point := if i < J then (W.points i).B else W.P₀.A

def apex (i : ℕ) : Point := if i + 1 < J then W.P₀.A else (W.points (i - 1)).B

theorem vertex_eq (hi : i < J) : W.vertex i = (W.points i).B := ite_eq_left hi

@[simp] theorem vertex_count : W.vertex J = W.P₀.A := ite_eq_right (lt_irrefl _)

theorem boundary (hi : i < J) :
    dist (W.vertex (i + 1)) (W.vertex i) = h ∧
      ∠ (W.vertex i) (W.apex i) (W.vertex (i + 1)) = d h L := by
  rw [W.vertex_eq hi, apex]
  rcases Nat.lt_or_eq_of_le (show i + 1 ≤ J from hi) with hn | hn
  · rw [ite_eq_left hn, W.vertex_eq hn]
    have ha := W.valid.angle_lt hn
    exact ⟨W.P₀.fan_boundary_dist .B W.valid.step W.θ₀ 1 ha,
      W.active₀.fan_angle_fixed W.valid.step .B ha⟩
  · have he : i = j := (Nat.succ_sub_one i).symm.trans (congrArg (· - 1) hn)
    rw [hn, ite_eq_right (lt_irrefl J), W.vertex_count, he, angle_comm]
    exact ⟨W.last_dist, W.last_angle⟩

end Path

end ClosingFan

namespace FixedBlocks

open ClosingFan

variable {R : ODERootData} {h : ℝ} {K : ℕ} (F : FixedBlocks R h K)
local notation "L" => dist F.last.path.P₀.A F.last.path.P₀.B

def closingPath (he : Even K) (V : ClosingFan.Valid h L) : ClosingFan.Path h L where
  P₀ := F.last.path.P₀
  H₀ := F.last.path.H₀
  θ₀ := F.last.path.θ₀
  valid := V
  active₀ := F.active_of_even he
  gap₀ := ⟨F.label_bounds.1.le, F.label_bounds.2⟩

end FixedBlocks

end DelaunayDirect.LowerGP
