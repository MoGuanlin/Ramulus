module

public import DelaunayStretch.NumericInterface.RailQuery
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Calibration

structure FrozenMesh (R : ODERootData) (n : ℕ) where
  a : ℝ
  b : ℝ
  u : ℝ
  left : -R.D ≤ a
  right : b ≤ R.p
  ordered : a < b
  input : u ∈ Ioc (0 : ℝ) 1
  output : R.cycleWidth n ≤ railWidth R.sigma a u b

namespace FrozenMesh

variable {R : ODERootData} {n i j : ℕ} {θ : ℝ} (M : FrozenMesh R n)

theorem domain : Icc M.a M.b ⊆ Icc (-R.D) R.p := Icc_subset_Icc M.left M.right

theorem start_mem : M.a ∈ Icc (-R.D) R.p := M.domain (left_mem_Icc.mpr M.ordered.le)

theorem span_lt_one : M.b - M.a < 1 := by
  linarith only [M.left, M.right, R.phase_order.2.2, R.D_mem.2]

def count : ℕ := ⌈(M.b - M.a) / freezeDelta n (R.cycleWidth n)⌉₊

theorem count_pos : 0 < M.count :=
  Nat.ceil_pos.mpr (div_pos (sub_pos.mpr M.ordered) (freezeDelta_pos n (R.cycleWidth_pos n)))

def node (i : ℕ) : ℝ := M.a + i * ((M.b - M.a) / M.count)

@[simp] theorem node_zero : M.node 0 = M.a := by simp [node]

@[simp] theorem node_count : M.node M.count = M.b := by
  rw [node, mul_div_cancel₀ _ (Nat.cast_pos.mpr M.count_pos).ne', add_sub_cancel]

theorem node_strictMono : StrictMono M.node := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij)
    (div_pos (sub_pos.mpr M.ordered) (Nat.cast_pos.mpr M.count_pos))) _

theorem node_mem (hi : i ≤ M.count) : M.node i ∈ Icc M.a M.b :=
  ⟨M.node_zero.symm.trans_le (M.node_strictMono.monotone (Nat.zero_le i)),
    (M.node_strictMono.monotone hi).trans_eq M.node_count⟩

theorem cell_subset (hi : i < M.count) :
    Icc (M.node i) (M.node (i + 1)) ⊆ Icc M.a M.b :=
  Icc_subset_Icc (M.node_mem hi.le).1 (M.node_mem hi).2

theorem step_eq (i : ℕ) : M.node (i + 1) - M.node i = (M.b - M.a) / M.count := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

theorem step_le (i : ℕ) : M.node (i + 1) - M.node i ≤ freezeDelta n (R.cycleWidth n) := by
  rw [M.step_eq, div_le_iff₀ (Nat.cast_pos.mpr M.count_pos), mul_comm]
  exact (div_le_iff₀ (freezeDelta_pos n (R.cycleWidth_pos n))).mp (Nat.le_ceil _)

theorem sum_steps :
    (∑ i ∈ Finset.range M.count, (M.node (i + 1) - M.node i)) = M.b - M.a := by
  rw [Finset.sum_range_sub, M.node_count, M.node_zero]

def width : ℝ → ℝ := railWidth R.sigma M.a M.u
def refRadius : ℝ → ℝ := railRadius R.sigma M.a M.u

theorem width_mem (hθ : θ ∈ Icc M.a M.b) : M.width θ ∈ Icc (R.cycleWidth n) 1 := by
  have h := (strictAntiOn_railWidth R.ode M.start_mem M.input.1).antitoneOn
  exact ⟨M.output.trans (h (M.domain hθ) (M.domain (right_mem_Icc.mpr M.ordered.le)) hθ.2),
    (h M.start_mem (M.domain hθ) hθ.1).trans
      ((railWidth_start _ _ _).trans_le M.input.2)⟩

def radius (i : ℕ) : ℝ :=
  (M.width (M.node i) - M.width (M.node (i + 1))) / (M.node (i + 1) - M.node i)

def interpolant (i : ℕ) (θ : ℝ) : ℝ :=
  M.width (M.node i) - M.radius i * (θ - M.node i)

@[simp] theorem interpolant_left (i : ℕ) : M.interpolant i (M.node i) = M.width (M.node i) := by
  simp [interpolant]

@[simp] theorem interpolant_right (i : ℕ) :
    M.interpolant i (M.node (i + 1)) = M.width (M.node (i + 1)) := by
  rw [interpolant, radius, div_mul_cancel₀ _
    (sub_pos.mpr (M.node_strictMono (Nat.lt_succ_self i))).ne', sub_sub_cancel]

variable (C : LowerNumericCertificate R)
include C

theorem radius_between (hi : i < M.count) :
    M.radius i ∈ Ioo (M.refRadius (M.node (i + 1))) (M.refRadius (M.node i)) :=
  C.frozen_radius_between M.start_mem M.input.1 (M.domain (M.node_mem hi.le))
    (M.domain (M.node_mem hi)) (M.node_strictMono (Nat.lt_succ_self i))

theorem radius_bounds (hi : i < M.count) :
    M.radius i ∈ Ioo (M.refRadius M.b) (M.refRadius M.a) := by
  have h := (C.strictAntiOn_railRadius M.start_mem M.input.1).antitoneOn
  obtain ⟨hl, hu⟩ := M.radius_between C hi
  exact ⟨(h (M.domain (M.node_mem hi)) (M.domain (right_mem_Icc.mpr M.ordered.le))
    (M.node_mem hi).2).trans_lt hl, hu.trans_le
      (h M.start_mem (M.domain (M.node_mem hi.le)) (M.node_mem hi.le).1)⟩

theorem radius_lt (hij : i < j) (hj : j < M.count) : M.radius j < M.radius i := by
  have h := (C.strictAntiOn_railRadius M.start_mem M.input.1).antitoneOn
    (M.domain (M.node_mem ((Nat.succ_le_of_lt hij).trans hj.le))) (M.domain (M.node_mem hj.le))
    (M.node_strictMono.monotone (show i + 1 ≤ j from hij))
  exact (M.radius_between C hj).2.trans (h.trans_lt (M.radius_between C (hij.trans hj)).1)

theorem final_width_lt_radius (hi : i < M.count) : R.cycleWidth n < M.radius i :=
  (M.width_mem (M.node_mem hi)).1.trans_lt
    ((railWidth_lt_radius R.ode M.a M.input.1 (M.domain (M.node_mem hi))).trans
      (M.radius_between C hi).1)

theorem radius_pos (hi : i < M.count) : 0 < M.radius i :=
  (R.cycleWidth_pos n).trans (M.final_width_lt_radius C hi)

theorem interpolant_ge (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    R.cycleWidth n ≤ M.interpolant i θ := by
  apply (M.width_mem (M.node_mem hi)).1.trans
  rw [← M.interpolant_right i]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hθ.2 _) (M.radius_pos C hi).le) _

theorem refRadius_variation {x y : ℝ} (hx : x ∈ Icc M.a M.b) (hy : y ∈ Icc M.a M.b) :
    |M.refRadius y - M.refRadius x| ≤ 12 * |y - x| := by
  let v (t : ℝ) := -M.width t * (1 + G R.U_star t (R.sigma t)) / R.sigma t ^ 2
  have hd (t : ℝ) (ht : t ∈ Icc M.a M.b) :
      HasDerivWithinAt M.refRadius (v t) (Icc M.a M.b) t :=
    (hasDerivWithinAt_railRadius R.ode M.start_mem M.u (M.domain ht)).mono M.domain
  have hb (t : ℝ) (ht : t ∈ Icc M.a M.b) : ‖v t‖ ≤ 12 := by
    have hz := (C.query_control_mem (M.domain ht)).1
    obtain ⟨hl, hu⟩ := C.rail_G_check t (M.domain ht)
    have hg : 0 ≤ 1 + G R.U_star t (R.sigma t) := by linarith only [hl]
    have hw := M.width_mem ht
    have hp : 0 < R.sigma t ^ 2 := pow_pos (R.ode t (M.domain ht)).1.1 _
    dsimp only [v]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_of_pos ((R.cycleWidth_pos n).trans_le hw.1), abs_of_nonneg hg, abs_of_pos hp,
      div_le_iff₀ hp]
    exact (mul_le_of_le_one_left hg hw.2).trans (by nlinarith only [hz, hu])
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hx hy

theorem radius_error (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    |M.radius i - M.refRadius θ| ≤ 12 * freezeDelta n (R.cycleWidth n) := by
  have ha := M.node_mem hi.le
  have hb := M.node_mem hi
  have ht := M.domain (M.cell_subset hi hθ)
  have h := (C.strictAntiOn_railRadius M.start_mem M.input.1).antitoneOn
  have hm : M.refRadius θ ∈ Icc (M.refRadius (M.node (i + 1))) (M.refRadius (M.node i)) :=
    ⟨h ht (M.domain hb) hθ.2, h (M.domain ha) ht hθ.1⟩
  have he := Real.dist_le_of_mem_Icc (Ioo_subset_Icc_self (M.radius_between C hi)) hm
  rw [Real.dist_eq] at he
  have hv := M.refRadius_variation C ha hb
  rw [abs_of_nonneg (sub_nonneg.mpr (hθ.1.trans hθ.2)), abs_sub_comm] at hv
  exact he.trans ((le_abs_self _).trans (hv.trans (mul_le_mul_of_nonneg_left
    (M.step_le i) (by norm_num))))

omit C in
theorem hasDerivAt_interpolant (i : ℕ) (θ : ℝ) :
    HasDerivAt (M.interpolant i) (-M.radius i) θ := by
  exact ((((hasDerivAt_id' θ).sub_const (M.node i)).const_mul (M.radius i)).const_sub
    (M.width (M.node i))).congr_deriv (by rw [mul_one])

theorem width_error (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    |M.interpolant i θ - M.width θ| ≤ 12 * freezeDelta n (R.cycleWidth n) ^ 2 := by
  let I := Icc (M.node i) (M.node (i + 1))
  have hs : I ⊆ Icc (-R.D) R.p := (M.cell_subset hi).trans M.domain
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (fun x => M.interpolant i x - M.width x)
      (M.refRadius t - M.radius i) I t := by
    have hw := (hasDerivWithinAt_railWidth R.ode M.start_mem M.u (hs ht)).mono hs
    exact ((M.hasDerivAt_interpolant i t).hasDerivWithinAt.fun_sub hw).congr_deriv
      (by rw [neg_div, neg_sub_neg]; rfl)
  have hb (t : ℝ) (ht : t ∈ I) : ‖M.refRadius t - M.radius i‖ ≤
      12 * freezeDelta n (R.cycleWidth n) := by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact M.radius_error C hi ht
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr (hθ.1.trans hθ.2)) hθ
  rw [M.interpolant_left, sub_self, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hθ.1)] at he
  rw [sq, ← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left
    ((sub_le_sub_right hθ.2 _).trans (M.step_le i))
    (mul_nonneg (by norm_num) (freezeDelta_pos n (R.cycleWidth_pos n)).le))

def control (i : ℕ) (θ : ℝ) : ℝ := M.interpolant i θ / M.radius i

theorem control_mem (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    M.control i θ ∈ Ioo (0 : ℝ) 0.9 :=
  (C.frozen_rail_control (M.domain (M.cell_subset hi hθ)) M.input.1
    (Ioo_subset_Ioc_self (R.cycleWidth_mem n)) (M.final_width_lt_radius C hi).le
    ((R.cycleWidth_pos n).trans_le (M.interpolant_ge C hi hθ))
    (M.width_error C hi hθ) (M.radius_error C hi hθ)).1

theorem interpolant_lt_radius (hi : i < M.count)
    (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) : M.interpolant i θ < M.radius i :=
  (div_lt_one (M.radius_pos C hi)).mp ((M.control_mem C hi hθ).2.trans (by norm_num))

theorem angle_error (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    |arcsin (M.control i θ) - arcsin (R.sigma θ)| < 0.001 :=
  C.frozen_angle_error (M.domain (M.cell_subset hi hθ)) M.input.1
    (Ioo_subset_Ioc_self (R.cycleWidth_mem n)) (M.final_width_lt_radius C hi).le
    ((R.cycleWidth_pos n).trans_le (M.interpolant_ge C hi hθ))
    (M.width_error C hi hθ) (M.radius_error C hi hθ)

theorem angles (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    railShortAngle θ (M.control i θ) ∈ Ioo (0.27 : ℝ) 0.34 ∧
      railLongAngle θ (M.control i θ) ∈ Ioo (0.87 : ℝ) 1.82 :=
  C.initial_angles (M.domain (M.cell_subset hi hθ)) (M.angle_error C hi hθ).le

end FrozenMesh
end DelaunayStretch.LowerBound
