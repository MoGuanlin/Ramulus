module

public import DelaunayDirect.Basic
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.Parameters
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Real Set

structure FanCap (b : ℕ) where
  L : ℝ
  hb : 32 ≤ b
  hL : L ∈ Icc (R b) (R b ^ 5)

namespace FanCap

variable {b : ℕ} (F : FanCap b) {i : ℕ}

def J : ℕ := ⌈256 * F.L / s b⌉₊

theorem L_pos : 0 < F.L := (R_pos b).trans_le F.hL.1

theorem J_mul_s : 256 * F.L ≤ F.J * s b :=
  (div_le_iff₀ (s_pos b)).mp (Nat.le_ceil _)

theorem J_lower : 256 * F.L ≤ F.J :=
  F.J_mul_s.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (s_le_one b))

theorem two_le_J : 2 ≤ F.J := by
  have h : (2 : ℝ) ≤ F.J := by linarith only [F.J_lower, F.hL.1, large_R F.hb]
  exact_mod_cast h

theorem J_pos : 0 < (F.J : ℝ) := by linarith only [F.J_lower, F.L_pos]

private theorem div_J_lt {x : ℝ} (hx : x ≤ π) : x / F.J < 1 / R b := by
  rw [div_lt_div_iff₀ F.J_pos (R_pos b)]
  linarith only [mul_lt_mul_of_pos_right (hx.trans_lt pi_lt_four) (R_pos b),
    F.hL.1, F.J_lower, R_pos b]

private theorem div_J_mem {x : ℝ} (hx : x ∈ Icc (π - s b / 16) π) :
    x / F.J ∈ Ioo 0 (π / 2) := by
  refine ⟨div_pos (by linarith only [hx.1, s_le_one b, pi_gt_three]) F.J_pos,
    (F.div_J_lt hx.2).trans ?_⟩
  exact (div_le_div_of_nonneg_right one_le_two (R_pos b).le).trans_lt
    ((two_div_R_lt F.hb).trans (by linarith only [s_le_one b, pi_gt_three]))

private theorem left_bound :
    F.L < sin (π - s b / 16) / sin ((π - s b / 16) / F.J) := by
  have ha : π - s b / 16 < π := sub_lt_self _ (by have := s_pos b; positivity)
  have hx := F.div_J_mem (left_mem_Icc.mpr ha.le)
  have hs := sin_pos_of_pos_of_lt_pi hx.1 (by linarith only [hx.2, pi_pos])
  rw [lt_div_iff₀ hs, sin_pi_sub]
  calc
    _ ≤ F.L * ((π - s b / 16) / F.J) := mul_le_mul_of_nonneg_left (sin_le hx.1.le) F.L_pos.le
    _ < s b / 32 := by
      rw [← mul_div_assoc, div_lt_iff₀ F.J_pos]
      linarith only [mul_lt_mul_of_pos_left (ha.trans pi_lt_four) F.L_pos, F.J_mul_s, F.L_pos]
    _ ≤ 2 / π * (s b / 16) := by
      have h : 1 / 2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
      linarith only [mul_le_mul_of_nonneg_right h (s_pos b).le]
    _ ≤ _ := mul_le_sin (by linarith only [s_pos b]) (by linarith only [s_le_one b, pi_gt_three])

theorem existsUnique_beta :
    ∃! x : ℝ, x ∈ Ioo (π - s b / 16) π ∧ sin x / sin (x / F.J) = F.L := by
  let a := π - s b / 16
  let f (x : ℝ) := sin x / sin (x / F.J)
  have ha : π / 2 < a := by unfold a; linarith only [s_le_one b, pi_gt_three]
  have hab : a ≤ π := sub_le_self _ (by linarith only [s_pos b])
  have hs (x : ℝ) (hx : x ∈ Icc a π) : 0 < sin (x / F.J) :=
    sin_pos_of_pos_of_lt_pi (F.div_J_mem hx).1
      ((F.div_J_mem hx).2.trans (by linarith only [pi_pos]))
  have hc : ContinuousOn f (Icc a π) :=
    continuous_sin.continuousOn.div (by fun_prop) fun x hx => (hs x hx).ne'
  have hm : StrictAntiOn f (Icc a π) := by
    intro x hx y hy hxy
    apply div_lt_div₀ _ _ (sin_nonneg_of_nonneg_of_le_pi
      (by linarith only [ha, hx.1, pi_pos]) hx.2) (hs x hx)
    · rw [← sin_pi_sub y, ← sin_pi_sub x]
      apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith only [hy.2, hx.1, ha, hxy, pi_pos]
    · exact sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [(F.div_J_mem hx).1, pi_pos]) (F.div_J_mem hy).2.le
        (div_le_div_of_nonneg_right hxy.le F.J_pos.le)
  have hL : F.L ∈ Ioo (f π) (f a) := ⟨by simpa [f] using F.L_pos, F.left_bound⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' hab hc hL
  exact ⟨x, ⟨hx, he⟩, fun y hy =>
    hm.injOn (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hx) (hy.2.trans he.symm)⟩

def β : ℝ := F.existsUnique_beta.exists.choose

def d₀ : ℝ := F.β / F.J

theorem β_mem : F.β ∈ Ioo (π - s b / 16) π := F.existsUnique_beta.exists.choose_spec.1

theorem ratio : sin F.β / sin F.d₀ = F.L := F.existsUnique_beta.exists.choose_spec.2

theorem d₀_mem : F.d₀ ∈ Ioo 0 (π / 2) := F.div_J_mem (Ioo_subset_Icc_self F.β_mem)

theorem d₀_lt : F.d₀ < 1 / R b := F.div_J_lt F.β_mem.2.le

theorem sin_d₀_pos : 0 < sin F.d₀ :=
  sin_pos_of_pos_of_lt_pi F.d₀_mem.1 (by linarith only [F.d₀_mem.2, pi_pos])

theorem sin_d₀_lt : sin F.d₀ < 1 / R b := (sin_le F.d₀_mem.1.le).trans_lt F.d₀_lt

def θ (i : ℕ) : ℝ := i * F.d₀

def spoke (i : ℕ) : ℝ := sin (F.θ i) / sin F.d₀

@[simp] theorem θ_one : F.θ 1 = F.d₀ := by simp [θ]

theorem θ_succ (i : ℕ) : F.θ (i + 1) = F.θ i + F.d₀ := by simp [θ, add_mul]

@[simp] theorem θ_J : F.θ F.J = F.β := by
  rw [θ, d₀, mul_div_cancel₀ _ F.J_pos.ne']

@[simp] theorem spoke_one : F.spoke 1 = 1 := by rw [spoke, θ_one, div_self F.sin_d₀_pos.ne']

@[simp] theorem spoke_J : F.spoke F.J = F.L := by rw [spoke, θ_J, ratio]

theorem θ_mono : Monotone F.θ :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) F.d₀_mem.1.le

theorem one_le_spoke (hi : 1 ≤ i) (hj : i ≤ F.J) : 1 ≤ F.spoke i := by
  rw [spoke, one_le_div F.sin_d₀_pos]
  have hlo := F.θ_one.symm.trans_le (F.θ_mono hi)
  have hhi := (F.θ_mono hj).trans_eq F.θ_J
  rcases le_total (F.θ i) (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [F.d₀_mem.1, pi_pos]) h hlo
  have hL : 1 ≤ F.L := by linarith only [F.hL.1, large_R F.hb]
  refine ((one_le_div F.sin_d₀_pos).mp (F.ratio.symm ▸ hL)).trans ?_
  rw [← sin_pi_sub F.β, ← sin_pi_sub (F.θ i)]
  apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith only [F.β_mem.2, pi_pos, hhi, h]

open InnerProductGeometry
open scoped EuclideanGeometry

def ray (x : ℝ) : Point := !₂[cos x, sin x]

theorem norm_ray (x : ℝ) : ‖ray x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [ray, cos_sq_add_sin_sq]

theorem angle_ray {x y a : ℝ} (ha : a ∈ Icc 0 π) (he : y - x = a) :
    angle (ray x) (ray y) = a := by
  subst a
  rw [angle, norm_ray, norm_ray, one_mul, div_one, PiLp.inner_apply, Fin.sum_univ_two]
  simpa [ray, cos_sub, mul_comm] using arccos_cos ha.1 ha.2

private theorem radial_sub (x y : ℝ) :
    sin y • ray y - sin x • ray x = sin (y - x) • ray (y + x) := by
  have hc := sin_sub_sin (2 * y) (2 * x)
  have hs := cos_sub_cos (2 * y) (2 * x)
  rw [sin_two_mul, sin_two_mul] at hc
  rw [cos_two_mul_eq_one_sub, cos_two_mul_eq_one_sub] at hs
  rw [show (2 * y - 2 * x) / 2 = y - x by ring, show (2 * y + 2 * x) / 2 = y + x by ring]
    at hc hs
  ext k
  fin_cases k <;> simp [ray] <;> linarith only [hc, hs]

def point (i : ℕ) : Point := F.spoke i • ray (F.θ i)

theorem dist_spoke (hi : 1 ≤ i) (hj : i ≤ F.J) : dist (F.point i) 0 = F.spoke i := by
  rw [dist_zero_right, point, norm_smul, norm_ray, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans (F.one_le_spoke hi hj))]

theorem point_ne_zero (hi : 1 ≤ i) (hj : i ≤ F.J) : F.point i ≠ 0 :=
  dist_pos.mp ((zero_lt_one.trans_le (F.one_le_spoke hi hj)).trans_eq (F.dist_spoke hi hj).symm)

@[simp] theorem dist_base : dist (F.point F.J) 0 = F.L := by
  rw [F.dist_spoke (le_trans (by decide : 1 ≤ 2) F.two_le_J) le_rfl, spoke_J]

theorem displacement (i : ℕ) :
    F.point (i + 1) - F.point i = ray (F.θ (i + 1) + F.θ i) := by
  unfold point spoke
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_sub, radial_sub,
    show F.θ (i + 1) - F.θ i = F.d₀ by rw [θ_succ, add_sub_cancel_left],
    inv_smul_smul₀ F.sin_d₀_pos.ne']

theorem dist_step (i : ℕ) : dist (F.point i) (F.point (i + 1)) = 1 := by
  rw [dist_comm, dist_eq_norm, displacement, norm_ray]

private theorem θ_mem (hj : i ≤ F.J) : F.θ i ∈ Icc 0 π :=
  ⟨mul_nonneg (Nat.cast_nonneg _) F.d₀_mem.1.le,
    ((F.θ_mono hj).trans_eq F.θ_J).trans F.β_mem.2.le⟩

theorem triangle_angles (hi : 2 ≤ i) (hj : i ≤ F.J) :
    ∠ (F.point (i - 1)) (0 : Point) (F.point i) = F.d₀ ∧
    ∠ (0 : Point) (F.point (i - 1)) (F.point i) = π - F.θ i ∧
    ∠ (0 : Point) (F.point i) (F.point (i - 1)) = F.θ (i - 1) := by
  have hprev := (Nat.sub_le i 1).trans hj
  have hp := zero_lt_one.trans_le (F.one_le_spoke (by omega) hprev)
  have hq := zero_lt_one.trans_le (F.one_le_spoke (by omega) hj)
  have hd := F.displacement (i - 1)
  have ha := F.θ_succ (i - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hd ha
  simp only [EuclideanGeometry.angle, vsub_eq_sub, sub_zero, zero_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [point, point, angle_smul_left_of_pos _ _ hp, angle_smul_right_of_pos _ _ hq]
    exact angle_ray ⟨F.d₀_mem.1.le, by linarith only [F.d₀_mem.2, pi_pos]⟩
      (by rw [ha, add_sub_cancel_left])
  · rw [hd, angle_neg_left, point, angle_smul_left_of_pos _ _ hp,
      angle_ray (F.θ_mem hj) (add_sub_cancel_right _ _)]
  · rw [← neg_sub (F.point i) (F.point (i - 1)), hd, angle_neg_neg, point,
      angle_smul_left_of_pos _ _ hq]
    exact angle_ray (F.θ_mem hprev) (add_sub_cancel_left _ _)

theorem face_noncollinear (hi : 2 ≤ i) (hj : i ≤ F.J) :
    ¬ Collinear ℝ ({F.point (i - 1), 0, F.point i} : Set Point) := by
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi,
    (F.triangle_angles hi hj).1]
  simp [F.point_ne_zero (by omega) ((Nat.sub_le i 1).trans hj), F.point_ne_zero (by omega) hj,
    F.d₀_mem.1.ne', show F.d₀ ≠ π by linarith only [F.d₀_mem.2, pi_pos]]

theorem base_opposite :
    ∠ (0 : Point) (F.point (F.J - 1)) (F.point F.J) = π - F.β := by
  rw [(F.triangle_angles F.two_le_J le_rfl).2.1, θ_J]

theorem base_margin : π - F.β ∈ Ioo 0 (s b / 16) :=
  ⟨sub_pos.mpr F.β_mem.2, by linarith only [F.β_mem.1]⟩

theorem core_hinges {L t : ℝ} (hL : R b ≤ L) (ht : t ∈ Icc (s b / 8) (1 - s b / 8)) :
    (π - F.β) + φ t < π ∧ (π - F.β) + (π - φ t - d L⁻¹ t) < π := by
  obtain ⟨h₁, h₂, hd, _⟩ := core_angle_bounds F.hb hL ht
  constructor <;> linarith only [F.base_margin.2, h₁, h₂, hd, s_pos b]

theorem J_upper : (F.J : ℝ) < 256 * R b ^ 5 / s b + 1 := by
  have hx : 0 ≤ 256 * F.L / s b := by have := F.L_pos; have := s_pos b; positivity
  exact (Nat.ceil_lt_add_one hx).trans_le (add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left F.hL.2 (by norm_num)) (s_pos b).le) _)

theorem capped_vertex_count_lt (G : FanCap b) {n : ℕ} (hn : n ≤ stepLimit b) :
    2 + n + (F.J - 1) + (G.J - 1) < vertexLimit b := by
  refine lt_of_le_of_lt (b := 2 + stepLimit b + F.J + G.J) (by omega) ?_
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  rw [cast_stepLimit, cast_vertexLimit, H₀]
  linarith only [F.J_upper, G.J_upper, capped_count_lt F.hb]

end FanCap

end DelaunayDirect.WeakPrice.UnitPolygon
