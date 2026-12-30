module

public import DelaunayStretch.UpperBound.Projections
public import DelaunayStretch.UpperBound.SignedCircleCosts.Integration
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration

theorem visitDist_nonneg (w u v : ℝ) : 0 ≤ visitDist w u v := sqrt_nonneg _

theorem visitDist_scale {r : ℝ} (hr : 0 ≤ r) (w u v : ℝ) :
    visitDist w (r * u) (r * v) = r * visitDist w u v := by
  apply (sq_eq_sq₀ (visitDist_nonneg _ _ _) (mul_nonneg hr (visitDist_nonneg _ _ _))).mp
  rw [visitDist_sq, mul_pow, visitDist_sq]
  ring

namespace SignedCircleCosts
open Side

variable {O : Disk} {a φ b ψ e f : ℝ}

structure Wedge (a φ b ψ e f : ℝ) : Prop where
  start_pos : 0 < a
  lt : a < b
  end_lt : b < π
  sign_in : |e| = 1
  sign_out : |f| = 1
  turn : ψ - φ = e * sin a - f * sin b
  tied : |ψ - φ| = b - a

namespace Wedge

theorem of_switch (ha : 0 < a) (hab : a < b) (hb : b < π) (he : |e| = 1)
    (hw : b - a = sin a + sin b) (ht : ψ - φ = e * (b - a)) :
    Wedge a φ b ψ e (-e) := by
  refine ⟨ha, hab, hb, he, by rwa [abs_neg], ?_, ?_⟩
  · rw [ht, hw, mul_add, neg_mul, sub_neg_eq_add]
  · rw [ht, abs_mul, he, one_mul, abs_of_pos (sub_pos.mpr hab)]

variable (h : Wedge a φ b ψ e f)
include h

theorem reflect : Wedge a (-φ) b (-ψ) (-e) (-f) := by
  refine ⟨h.start_pos, h.lt, h.end_lt, by rw [abs_neg, h.sign_in],
    by rw [abs_neg, h.sign_out], ?_, ?_⟩
  · linarith only [h.turn]
  · rw [neg_sub_neg, abs_sub_comm, h.tied]

theorem sin_in_pos : 0 < sin a := sin_pos_of_pos_of_lt_pi h.start_pos (h.lt.trans h.end_lt)

theorem sin_out_pos : 0 < sin b := sin_pos_of_pos_of_lt_pi (h.start_pos.trans h.lt) h.end_lt

theorem ratio_pos : 0 < sin b / sin a := div_pos h.sin_out_pos h.sin_in_pos

theorem width_pos (O : Disk) : 0 < halfWidth O a := mul_pos O.radius_pos h.sin_in_pos

theorem sign_change : f = -e := by
  rcases abs_eq_abs.mp (h.sign_out.trans h.sign_in.symm) with he | he
  · have ht := h.tied
    rw [h.turn, he, ← mul_sub, abs_mul, h.sign_in, one_mul, abs_sub_comm] at ht
    exact ((abs_sin_sub_sin_lt h.lt).ne ht).elim
  · exact he

theorem angle_eq : b - a = sin a + sin b := by
  rw [← h.tied, h.turn, h.sign_change, neg_mul, sub_neg_eq_add, ← mul_add,
    abs_mul, h.sign_in, one_mul, abs_of_pos (add_pos h.sin_in_pos h.sin_out_pos)]

theorem turn_eq : ψ - φ = e * (b - a) := by
  rw [h.turn, h.sign_change, h.angle_eq, mul_add, neg_mul, sub_neg_eq_add]

theorem angle_mem : b - a ∈ Ioo 0 (π / 2) := by
  have hw := sub_pos.mpr h.lt
  have hπ : b - a < π := by linarith only [h.start_pos, h.end_lt]
  have hc : 0 ≤ cos ((b - a) / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hle : b - a ≤ 2 * cos ((b - a) / 2) := by
    calc
      b - a = 2 * sin ((b + a) / 2) * cos ((b - a) / 2) := by
        rw [← sin_add_sin, add_comm, h.angle_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [sin_le_one ((b + a) / 2)]) hc
  refine ⟨hw, lt_of_not_ge fun hn => ?_⟩
  have hcos := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / 4 by positivity)
    (show (b - a) / 2 ≤ π by linarith) (by linarith)
  rw [cos_pi_div_four] at hcos
  have hs : √(2 : ℝ) < 3 / 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith only [hle, hn, hcos, hs, pi_gt_three]

theorem opening_eq (hy : sin b / sin a ≤ 1) : opening (sin b / sin a) = b - a := by
  have hw := Ioo_subset_Icc_self h.angle_mem
  have hp := mul_pos (add_pos zero_lt_one h.ratio_pos) (sinc_pos_on_opening hw)
  have he : (1 + sin b / sin a) * sinc (b - a) = sin (b - a) / sin a := by
    rw [show 1 + sin b / sin a = (b - a) / sin a by
      rw [h.angle_eq, add_div, div_self h.sin_in_pos.ne'], sinc_of_ne_zero h.angle_mem.1.ne']
    field_simp [h.angle_mem.1.ne', h.sin_in_pos.ne']
  rw [opening_eq_iff ⟨h.ratio_pos.le, hy⟩ hw, eq_comm, sqrt_eq_iff_mul_self_eq_of_pos hp,
    he, ← sq, div_pow, Calibration.sin_sq_sub]
  field_simp [h.sin_in_pos.ne']
  ring

theorem width_eq (O : Disk) : halfWidth O b = halfWidth O a * (sin b / sin a) := by
  rw [halfWidth, halfWidth, mul_assoc, mul_div_cancel₀ _ h.sin_in_pos.ne']

theorem mean_eq (O : Disk) : O.radius * (b - a) = halfWidth O a * (1 + sin b / sin a) := by
  rw [mul_add, mul_one, ← h.width_eq, h.angle_eq, mul_add]
  rfl

end Wedge

private theorem normal_dist_sq (s t φ ψ : ℝ) :
    (s * sin φ - t * sin ψ) ^ 2 + (t * cos ψ - s * cos φ) ^ 2 =
      (s - t) ^ 2 + 2 * s * t * (1 - cos (ψ - φ)) := by
  rw [cos_sub]
  linear_combination s ^ 2 * sin_sq_add_cos_sq φ + t ^ 2 * sin_sq_add_cos_sq ψ

namespace Wedge

section Upper
variable (h : Wedge a φ b ψ 1 f)
include h

theorem upper_tip (O : Disk) : tip O a φ upper = tip O b ψ upper := by
  rw [tip_eq_arcPoint, tip_eq_arcPoint]
  apply congrArg (O.arcPoint upper)
  simp only [tipAngle]
  linarith only [h.turn_eq]

theorem chord_dist (O : Disk) (u v : ℝ) :
    dist (chordPoint O a φ u) (chordPoint O b ψ v) =
      visitDist (b - a) (halfWidth O a * (1 - u)) (halfWidth O b * (1 - v)) := by
  have hx : x (chordPoint O a φ u) - x (chordPoint O b ψ v) =
      halfWidth O a * (1 - u) * sin φ - halfWidth O b * (1 - v) * sin ψ := by
    have ht := congrArg x (h.upper_tip O)
    simp only [tip, x_chordPoint] at ht ⊢
    linarith only [ht]
  have hy : y (chordPoint O a φ u) - y (chordPoint O b ψ v) =
      halfWidth O b * (1 - v) * cos ψ - halfWidth O a * (1 - u) * cos φ := by
    have ht := congrArg y (h.upper_tip O)
    simp only [tip, y_chordPoint] at ht ⊢
    linarith only [ht]
  apply (sq_eq_sq₀ dist_nonneg (visitDist_nonneg _ _ _)).mp
  rw [dist_sq_coordinates, hx, hy, normal_dist_sq, h.turn_eq, one_mul, visitDist_sq]

private theorem progress_upper (ha : Gate O a φ) (hb : Gate O b ψ) :
    x (visit O b ψ) - x (visit O a φ) =
      halfWidth O a * visitDist (b - a) (1 - visitParam O a φ)
        (sin b / sin a * (1 - visitParam O b ψ)) := by
  rw [← dist_visit_eq ha hb h.tied.le, visit, visit, h.chord_dist, h.width_eq,
    mul_assoc (halfWidth O a) (sin b / sin a), visitDist_scale (h.width_pos O).le]

end Upper

theorem progress (h : Wedge a φ b ψ e f) (ha : Gate O a φ) (hb : Gate O b ψ) :
    x (visit O b ψ) - x (visit O a φ) =
      halfWidth O a * visitDist (b - a) (1 - e * visitParam O a φ)
        (sin b / sin a * (1 + f * visitParam O b ψ)) := by
  rcases eq_or_eq_neg_of_abs_eq h.sign_in with rfl | rfl
  · rw [h.sign_change, one_mul, neg_one_mul, ← sub_eq_add_neg]
    exact h.progress_upper ha hb
  · have hr := h.reflect
    rw [neg_neg] at hr
    have hp := hr.progress_upper ha.reflect hb.reflect
    rw [x_visit_reflected, x_visit_reflected, visitParam_reflected, visitParam_reflected] at hp
    rw [h.sign_change, neg_neg, neg_one_mul, one_mul, ← sub_neg_eq_add]
    exact hp

variable (h : Wedge a φ b ψ e f) (R : ODERootData) (ha : Gate O a φ) (hb : Gate O b ψ)
include h ha hb

theorem outward_gap (hy : sin b / sin a ≤ 1) :
    circleExcess R O a φ b ψ - (gatePrice R O a φ e - gatePrice R O b ψ f) =
      halfWidth O a * (1 - R.g (e * visitParam O a φ) +
        sin b / sin a * (1 + R.g (f * visitParam O b ψ)) -
        R.U_star * visitDist (opening (sin b / sin a)) (1 - e * visitParam O a φ)
          (sin b / sin a * (1 + f * visitParam O b ψ))) := by
  rw [circleExcess, h.mean_eq, h.progress ha hb, gatePrice, gatePrice, h.width_eq, h.opening_eq hy]
  ring

theorem central_gap (hy : sin b / sin a ≤ 1) :
    circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ f =
      halfWidth O a * (1 + R.g (-e * visitParam O a φ) +
        sin b / sin a * (1 + R.g (f * visitParam O b ψ)) -
        R.U_star * visitDist (opening (sin b / sin a)) (1 + -e * visitParam O a φ)
          (sin b / sin a * (1 + f * visitParam O b ψ))) := by
  rw [circleExcess, h.mean_eq, h.progress ha hb, gatePrice, gatePrice, h.width_eq, h.opening_eq hy,
    neg_mul, ← sub_eq_add_neg]
  ring

end Wedge

theorem Gate.signed_param_mem (ha : Gate O a φ) (he : |e| = 1) :
    e * visitParam O a φ ∈ Icc (-1 : ℝ) 1 := by
  apply abs_le.mp
  rw [abs_mul, he, one_mul]
  exact (abs_lt.mpr ha.param_mem).le

variable {R : ODERootData} (C : UpperNumericCertificate R)
  (h : Wedge a φ b ψ e f) (ha : Gate O a φ) (hb : Gate O b ψ)
include C h ha hb

theorem wedge_outward_cost (hy : sin b / sin a ≤ 2 / 3) :
    circleExcess R O a φ b ψ ≤ gatePrice R O a φ e - gatePrice R O b ψ f := by
  rw [← sub_nonpos, h.outward_gap R ha hb (hy.trans (by norm_num))]
  exact mul_nonpos_of_nonneg_of_nonpos (h.width_pos O).le (sub_nonpos.mpr
    (C.projection_outward (ha.signed_param_mem h.sign_in) (hb.signed_param_mem h.sign_out)
      ⟨h.ratio_pos.le, hy⟩))

theorem wedge_central_cost (hy : sin b / sin a ∈ Icc (2 / 3 : ℝ) 1) :
    circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ f ≤ 0 := by
  rw [h.central_gap R ha hb hy.2]
  exact mul_nonpos_of_nonneg_of_nonpos (h.width_pos O).le (sub_nonpos.mpr
    (C.projection_central (ha.signed_param_mem ((abs_neg e).trans h.sign_in))
      (hb.signed_param_mem h.sign_out) hy))

theorem wedge_central_cost_eq_iff (hy : sin b / sin a ∈ Icc (2 / 3 : ℝ) 1) :
    circleExcess R O a φ b ψ + gatePrice R O a φ (-e) + gatePrice R O b ψ f = 0 ↔
      -e * visitParam O a φ = R.centralVisit ∧ f * visitParam O b ψ = R.centralVisit ∧
        sin b / sin a = 1 := by
  rw [h.central_gap R ha hb hy.2, mul_eq_zero, or_iff_right (h.width_pos O).ne', sub_eq_zero]
  exact C.projection_central_eq_iff (ha.signed_param_mem ((abs_neg e).trans h.sign_in))
    (hb.signed_param_mem h.sign_out) hy

end SignedCircleCosts
end DelaunayStretch
