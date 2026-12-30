module

public import DelaunayDirect.StripConstruction.BalancedFan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction

open Real

structure PairControl where
  t : ℝ
  v : ℝ
  ht : 0 < t
  htv : t < v
  hv : v < π / 2

namespace PairControl

variable (q : PairControl)

def d_p : ℝ := (sin q.v - sin q.t) / (sin q.v + sin q.t)
def l : ℝ := sin q.t * (cos q.t / cos q.v - 1) / (sin q.v + sin q.t)
def m : ℝ := q.l + 1 - q.d_p
def j : ℝ := arctan (sin q.t / cos q.v)

theorem sin_pos : 0 < sin q.t :=
  sin_pos_of_pos_of_lt_pi q.ht (by linarith [q.htv, q.hv, pi_pos])

theorem sin_lt : sin q.t < sin q.v :=
  sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [q.ht, pi_pos]) q.hv.le q.htv

theorem cos_pos : 0 < cos q.v :=
  cos_pos_of_mem_Ioo ⟨by linarith [q.ht, q.htv, pi_pos], q.hv⟩

theorem cos_lt : cos q.v < cos q.t :=
  cos_lt_cos_of_nonneg_of_le_pi_div_two q.ht.le q.hv.le q.htv

theorem denom_pos : 0 < sin q.v + sin q.t := add_pos (q.sin_pos.trans q.sin_lt) q.sin_pos

theorem d_mem : 0 < q.d_p ∧ q.d_p < 1 :=
  ⟨div_pos (sub_pos.mpr q.sin_lt) q.denom_pos,
    (div_lt_one q.denom_pos).mpr (by linarith [q.sin_pos])⟩

theorem l_pos : 0 < q.l :=
  div_pos (mul_pos q.sin_pos (sub_pos.mpr ((one_lt_div q.cos_pos).mpr q.cos_lt))) q.denom_pos

theorem m_pos : 0 < q.m := by unfold m; linarith [q.l_pos, q.d_mem.2]

theorem j_mem : q.t < q.j ∧ q.j < q.v := by
  have ht := arctan_tan (by linarith [q.ht, pi_pos] : -(π / 2) < q.t) (q.htv.trans q.hv)
  have hv := arctan_tan (by linarith [q.ht, q.htv, pi_pos] : -(π / 2) < q.v) q.hv
  rw [tan_eq_sin_div_cos] at ht hv
  exact ⟨ht.symm.trans_lt (arctan_strictMono (div_lt_div_of_pos_left q.sin_pos q.cos_pos q.cos_lt)),
    (arctan_strictMono (div_lt_div_of_pos_right q.sin_lt q.cos_pos)).trans_eq hv⟩

theorem balance :
    (q.l + q.m) * cos q.v = (1 - q.d_p) * cos q.t ∧
    (q.m - q.l) * sin q.v = (1 + q.d_p) * sin q.t := by
  have hc := q.cos_pos
  have hs := q.denom_pos
  unfold m l d_p
  constructor <;> field_simp <;> ring

theorem sin_j : sin q.j = sin q.t / cos q.v * cos q.j := by
  apply (div_eq_iff (show 0 < cos q.j from cos_arctan_pos _).ne').mp
  rw [← tan_eq_sin_div_cos, j, tan_arctan]

theorem sine_ratios :
    q.l = sin (q.j - q.t) / sin (q.v + q.j) ∧
    q.m = sin (q.j + q.t) / sin (q.v + q.j) ∧
    q.d_p = sin (q.v - q.j) / sin (q.v + q.j) := by
  have hc := q.cos_pos
  have hs := q.denom_pos
  have hj : 0 < cos q.j := cos_arctan_pos _
  have hd : sin (q.v + q.j) = (sin q.v + sin q.t) * cos q.j := by
    rw [sin_add, q.sin_j]
    field_simp
  rw [hd, sin_sub, sin_add, sin_sub, q.sin_j]
  unfold m l d_p
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  ring

def diagonal : ℝ := sin (q.v - q.t) / (sin q.v + sin q.t) / cos q.j

theorem diagonal_pos : 0 < q.diagonal :=
  div_pos (div_pos (sin_pos_of_pos_of_lt_pi (sub_pos.mpr q.htv)
    (by linarith [q.hv, q.ht, pi_pos])) q.denom_pos) (cos_arctan_pos _)

theorem diagonal_components :
    cos q.t - q.m * cos q.v = q.diagonal * cos q.j ∧
    q.m * sin q.v - sin q.t = q.diagonal * sin q.j := by
  have hc := q.cos_pos
  have hs := q.denom_pos
  have hj : 0 < cos q.j := cos_arctan_pos _
  unfold diagonal
  rw [q.sin_j, sin_sub]
  unfold m l d_p
  constructor <;> field_simp <;> ring

theorem cross_vector (D μ : ℝ) :
    ray D (μ - q.t) - ray (D * q.m) (μ - q.v) - ray (D * q.l) (μ + q.v) =
      ray (D * q.d_p) (μ + q.t) := by
  obtain ⟨hx, hy⟩ := q.balance
  ext i
  fin_cases i <;> simp [ray, cos_sub, sin_sub, cos_add, sin_add]
  · linear_combination -D * cos μ * hx - D * sin μ * hy
  · linear_combination -D * sin μ * hx + D * cos μ * hy

theorem diagonal_vector (D μ : ℝ) :
    ray D (μ - q.t) - ray (D * q.m) (μ - q.v) = ray (D * q.diagonal) (μ + q.j) := by
  obtain ⟨hx, hy⟩ := q.diagonal_components
  ext i
  fin_cases i <;> simp [ray, cos_sub, sin_sub, cos_add, sin_add]
  · linear_combination D * cos μ * hx - D * sin μ * hy
  · linear_combination D * sin μ * hx + D * cos μ * hy

end PairControl

namespace ActiveEdge

variable (e : ActiveEdge) (q : PairControl)

def pair : ActiveEdge where
  A := e.A - ray (e.D * q.l) (e.r + q.t + q.v)
  B := e.B + ray (e.D * q.m) (e.r + q.t - q.v)
  D := e.D * q.d_p
  r := e.r + 2 * q.t
  L := e.L + e.D * q.l
  pos := mul_pos e.pos q.d_mem.1
  cross := by
    rw [sub_right_comm, sub_add_eq_sub_sub, e.cross]
    simpa only [add_sub_cancel_right, show e.r + q.t + q.t = e.r + 2 * q.t by ring]
      using q.cross_vector e.D (e.r + q.t)

theorem pair_A : e.A - (e.pair q).A = ray (e.D * q.l) (e.r + q.t + q.v) :=
  sub_sub_cancel _ _

theorem pair_B : (e.pair q).B - e.B = ray (e.D * q.m) (e.r + q.t - q.v) :=
  add_sub_cancel_left _ _

theorem pair_diagonal :
    e.A - (e.pair q).B = ray (e.D * q.diagonal) (e.r + q.t + q.j) := by
  change e.A - (e.B + _) = _
  rw [sub_add_eq_sub_sub, e.cross]
  simpa only [add_sub_cancel_right] using q.diagonal_vector e.D (e.r + q.t)

theorem pair_pos :
    PositiveFace e.A e.B (e.pair q).B ∧ PositiveFace e.A (e.pair q).B (e.pair q).A := by
  constructor
  · rw [PositiveFace, e.pair_B, e.cross]
    apply det_ray_pos (mul_pos e.pos q.m_pos) e.pos
    constructor <;> linarith [q.ht, q.htv, q.hv, pi_pos]
  · rw [positive_at_first, e.pair_diagonal, e.pair_A]
    apply det_ray_pos (mul_pos e.pos q.diagonal_pos) (mul_pos e.pos q.l_pos)
    constructor <;> linarith [q.ht, q.j_mem.1, q.j_mem.2, q.hv, pi_pos]

theorem pair_low : (e.pair q).low = e.low + e.D * q.m := by
  simp only [low, pair, PairControl.m]
  ring

theorem pair_lengths :
    dist e.A (e.pair q).A = e.D * q.l ∧ dist (e.pair q).B e.B = e.D * q.m ∧
    dist e.A (e.pair q).B = e.D * q.diagonal :=
  ⟨dist_of_ray (e.pair_A q) (mul_pos e.pos q.l_pos),
   dist_of_ray (e.pair_B q) (mul_pos e.pos q.m_pos),
   dist_of_ray (e.pair_diagonal q) (mul_pos e.pos q.diagonal_pos)⟩

theorem pair_tight :
    (e.pair q).L - e.L = dist e.A (e.pair q).A ∧
    (e.pair q).low - e.low = dist (e.pair q).B e.B := by
  rw [(e.pair_lengths q).1, (e.pair_lengths q).2.1, e.pair_low]
  exact ⟨add_sub_cancel_left _ _, add_sub_cancel_left _ _⟩

theorem diagonal_feasible : |e.L - (e.pair q).low| ≤ dist e.A (e.pair q).B := by
  have h := abs_dist_sub_le e.A (e.pair q).B e.B
  rw [← e.tight, ← (e.pair_tight q).2, sub_sub_sub_cancel_right] at h
  exact h

theorem pair_x : x (e.pair q).A = x e.A - e.D * q.l * cos (e.r + q.t + q.v) := by
  simp [x, pair, ray]

end ActiveEdge
end DelaunayDirect.StripConstruction
