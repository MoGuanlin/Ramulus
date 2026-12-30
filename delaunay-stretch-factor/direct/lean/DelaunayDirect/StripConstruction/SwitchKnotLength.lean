module

public import DelaunayDirect.StripConstruction.SwitchConvex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction.SwitchRun

open Real

def knotSlope (b ρ u : ℝ) : ℝ := (cos u - ρ * cos (b - u)) / sin u

theorem knotProfile_cos_sub {u v : ℝ} (h : v ≤ u) (hs : 0 < sin u) (b ρ : ℝ) :
    knotProfile b ρ u v = cos v - knotSlope b ρ u * sin v := by
  rw [knotProfile_before h, knotSlope, cos_sub, sin_sub, cos_sub]
  field_simp
  ring

theorem ray_double_angle (a c v : ℝ) :
    ray (a * cos v + c * sin v) v = !₂[a / 2, c / 2] +
      !₂[(a * cos (2 * v) + c * sin (2 * v)) / 2,
         (a * sin (2 * v) - c * cos (2 * v)) / 2] := by
  ext i
  fin_cases i
  · simp [ray, cos_two_mul, sin_two_mul]
    ring
  · simp [ray, cos_two_mul_eq_one_sub, sin_two_mul]
    ring

theorem norm_sinusoid_step (a c v : ℝ) {δ : ℝ} (hδ : 0 ≤ sin δ) :
    ‖ray (a * cos v + c * sin v) v -
      ray (a * cos (v + δ) + c * sin (v + δ)) (v + δ)‖ =
      √(a ^ 2 + c ^ 2) * sin δ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) hδ)).mp
  rw [← dist_eq_norm, ray_double_angle, ray_double_angle, dist_add_left,
    dist_sq_coordinates, mul_pow, sq_sqrt (by positivity)]
  calc
    _ = (a ^ 2 + c ^ 2) / 4 * ((cos (2 * v) - cos (2 * (v + δ))) ^ 2 +
        (sin (2 * v) - sin (2 * (v + δ))) ^ 2) := by
      simp [x, y]
      ring
    _ = _ := by
      rw [cos_sub_cos, sin_sub_sin, show (2 * v - 2 * (v + δ)) / 2 = -δ by ring,
        show (2 * v + 2 * (v + δ)) / 2 = 2 * v + δ by ring, sin_neg]
      linear_combination (a ^ 2 + c ^ 2) * sin δ ^ 2 * sin_sq_add_cos_sq (2 * v + δ)

variable {m : ℕ} (w : SwitchRun m) (e : ActiveEdge)

theorem norm_stepMap_knot_before {i j : Fin m} (h : i ≤ j) :
    ‖w.stepMap e i (w.knotRadius e j)‖ =
      √(1 + knotSlope w.b (w.ratio e) (w.state e j.succ).u ^ 2) * sin (w.q i).δ := by
  have hi := (w.u_strictMono e).monotone (Fin.castSucc_lt_succ_iff.mpr h).le
  have hj := (w.u_strictMono e).monotone (Fin.succ_le_succ_iff.mpr h)
  have hs := w.sin_knot_pos e j
  have hδ := sin_pos_of_pos_of_lt_pi (w.q i).hδ ((w.q i).hδθ.trans (w.q i).θ_lt_pi)
  rw [w.stepMap_apply, knotRadius, knotRadius, knotProfile_cos_sub hi hs,
    knotProfile_cos_sub hj hs, w.state_succ e i]
  simpa only [SwitchState.step, one_mul, one_pow, neg_sq, neg_mul, ← sub_eq_add_neg] using
    norm_sinusoid_step 1 (-knotSlope w.b (w.ratio e) (w.state e j.succ).u)
      (w.state e i.castSucc).u hδ.le

theorem norm_stepMap_knot_after {i j : Fin m} (h : j < i) :
    ‖w.stepMap e i (w.knotRadius e j)‖ = w.ratio e * sin (w.q i).δ := by
  have hi := (w.u_strictMono e).monotone (Fin.succ_le_castSucc_iff.mpr h)
  have hj := (w.u_strictMono e).monotone (Fin.succ_le_succ_iff.mpr h.le)
  have hρ : 0 < w.ratio e := w.radius_pos e (Fin.last m)
  have hδ := sin_pos_of_pos_of_lt_pi (w.q i).hδ ((w.q i).hδθ.trans (w.q i).θ_lt_pi)
  have hn := norm_sinusoid_step (w.ratio e * cos w.b) (w.ratio e * sin w.b)
    (w.state e i.castSucc).u hδ.le
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hρ.le] at hn
  rw [w.stepMap_apply, knotRadius, knotRadius, knotProfile_after hi,
    knotProfile_after hj, w.state_succ e i]
  simpa only [SwitchState.step, cos_sub, mul_add, mul_assoc] using hn

theorem pathLength_knot_eq (j : Fin m) :
    w.pathLength e (w.knotRadius e j) =
      √(1 + knotSlope w.b (w.ratio e) (w.state e j.succ).u ^ 2) *
        (∑ i : Fin m with i ≤ j, sin (w.q i).δ) +
      w.ratio e * (∑ i : Fin m with j < i, sin (w.q i).δ) := by
  rw [pathLength, ← Finset.sum_filter_add_sum_filter_not _ (fun i => i ≤ j)]
  simp only [not_le, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => w.norm_stepMap_knot_before e (Finset.mem_filter.mp hi).2
  · exact Finset.sum_congr rfl fun i hi => w.norm_stepMap_knot_after e (Finset.mem_filter.mp hi).2

theorem knotSlope_sq {u : ℝ} (hs : 0 < sin u) (b ρ : ℝ) :
    (1 + knotSlope b ρ u ^ 2) * sin u ^ 2 =
      1 - 2 * ρ * cos u * cos (b - u) + ρ ^ 2 * cos (b - u) ^ 2 := by
  rw [add_mul, one_mul, ← mul_pow, knotSlope, div_mul_cancel₀ _ hs.ne']
  linear_combination sin_sq_add_cos_sq u

theorem knotSlope_sq_le {b ρ u : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < sin u)
    (ht : 0 ≤ sin (b - u)) :
    (1 + knotSlope b ρ u ^ 2) * sin u ^ 2 ≤ 1 - 2 * ρ * cos b + ρ ^ 2 := by
  have hc : cos b ≤ cos u * cos (b - u) := by
    have he := cos_add u (b - u)
    rw [add_sub_cancel] at he
    exact he.trans_le (sub_le_self _ (mul_nonneg hs.le ht))
  rw [knotSlope_sq hs, mul_assoc (2 * ρ)]
  exact add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left hc (by positivity)) _)
    (mul_le_of_le_one_right (sq_nonneg _) (cos_sq_le_one _))

def Q₀ (u : ℝ) : ℝ := (sinc u)⁻¹

@[simp] theorem Q₀_zero : Q₀ 0 = 1 := by simp [Q₀]

theorem Q₀_of_ne_zero {u : ℝ} (hu : u ≠ 0) : Q₀ u = u / sin u := by
  rw [Q₀, sinc_of_ne_zero hu, inv_div]

theorem knotSlope_mul_le {b ρ u : ℝ} (hρ : 0 ≤ ρ) (hu : 0 < u) (hub : u ≤ b) (hb : b < π) :
    √(1 + knotSlope b ρ u ^ 2) * u ≤ Q₀ u * √(1 - 2 * ρ * cos b + ρ ^ 2) := by
  have hs := sin_pos_of_pos_of_lt_pi hu (hub.trans_lt hb)
  have ht := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hub) ((sub_lt_self _ hu).trans hb).le
  have h := sqrt_le_sqrt (knotSlope_sq_le hρ hs ht)
  rw [sqrt_mul (by positivity), sqrt_sq hs.le] at h
  rw [Q₀_of_ne_zero hu.ne']
  calc
    _ = u / sin u * (√(1 + knotSlope b ρ u ^ 2) * sin u) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (div_nonneg hu.le hs.le)

theorem turn_after_knot (j : Fin m) :
    (∑ i : Fin m with j < i, (w.q i).δ) = w.b - (w.state e j.succ).u := by
  have hs := sum_tail_sub j.succ fun i => -(w.state e i).u
  simp only [Fin.succ_lt_succ_iff, neg_sub_neg] at hs
  rw [← w.finish_u e, finish, ← hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w.state_succ]
  exact (add_sub_cancel_left _ _).symm

theorem turn_to_knot (j : Fin m) :
    (∑ i : Fin m with i ≤ j, (w.q i).δ) = (w.state e j.succ).u := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ≤ j)
    (fun i => (w.q i).δ)
  simp only [not_le, w.turn_after_knot e j, b] at h
  linarith only [h]

theorem pathLength_knot_lt (j : Fin m) :
    w.pathLength e (w.knotRadius e j) <
      Q₀ (w.state e j.succ).u * √(1 - 2 * w.ratio e * cos w.b + w.ratio e ^ 2) +
        (w.b - (w.state e j.succ).u) * w.ratio e := by
  obtain ⟨hu, hub⟩ := w.knot_mem e j
  have hρ : 0 < w.ratio e := w.radius_pos e (Fin.last m)
  have hb : w.b < π := by linarith [w.b_mem.2, pi_gt_three]
  rw [w.pathLength_knot_eq, mul_comm (w.b - _)]
  refine add_lt_add_of_lt_of_le (lt_of_lt_of_le ?_ (knotSlope_mul_le hρ.le hu hub hb))
    (mul_le_mul_of_nonneg_left ?_ hρ.le)
  · refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [← w.turn_to_knot e j]
    exact Finset.sum_lt_sum_of_nonempty ⟨j, by simp⟩ fun i _ => sin_lt (w.q i).hδ
  · rw [← w.turn_after_knot e j]
    exact Finset.sum_le_sum fun i _ => sin_le (w.q i).hδ.le

end DelaunayDirect.StripConstruction.SwitchRun
