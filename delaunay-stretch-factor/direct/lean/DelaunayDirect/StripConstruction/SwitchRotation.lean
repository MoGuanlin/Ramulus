module

public import DelaunayDirect.StripConstruction.SwitchRun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction

open Real

theorem sin_mul_tan_half {t : ℝ} (ht : 0 < t) (hπ : t < π) :
    sin t * tan (t / 2) = 1 - cos t := by
  have hc : 0 < cos (t / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs := sin_two_mul (t / 2)
  have hd := cos_two_mul' (t / 2)
  rw [two_mul, add_halves] at hs hd
  rw [hs, hd, tan_eq_sin_div_cos]
  field_simp
  linarith [sin_sq_add_cos_sq (t / 2)]

namespace SwitchControl

variable (q : SwitchControl)

theorem tan_half_le_one : tan (q.θ / 2) ≤ 1 := by
  rw [← tan_pi_div_four]
  exact strictMonoOn_tan.monotoneOn
    ⟨by linarith [q.hδ, q.hδθ, pi_pos], by linarith [q.θ_lt_pi]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith [q.hθ])

theorem excess_eq : q.s + q.d - 1 = tan (q.θ / 2) * sin q.δ + cos q.δ - 1 := by
  rw [sub_left_inj, s, d, ← add_div, div_eq_iff q.sin_pos.ne', sin_sub]
  linear_combination -sin q.δ * sin_mul_tan_half (q.hδ.trans q.hδθ) q.θ_lt_pi

theorem excess_le : tan (q.θ / 2) * sin q.δ + cos q.δ - 1 ≤ q.δ := by
  have hs := sin_pos_of_pos_of_lt_pi q.hδ (q.hδθ.trans q.θ_lt_pi)
  have ht := (mul_le_of_le_one_left hs.le q.tan_half_le_one).trans (sin_le q.hδ.le)
  linarith [cos_le_one q.δ]

end SwitchControl

namespace SwitchRun

variable {m : ℕ} (w : SwitchRun m) (e : ActiveEdge)

def radius (i : Fin (m + 1)) : ℝ := (w.state e i).D / e.D

def ratio : ℝ := (w.finish e).D / e.D

theorem radius_zero : w.radius e 0 = 1 := div_self e.pos.ne'

theorem radius_last : w.radius e (Fin.last m) = w.ratio e := rfl

theorem radius_succ (i : Fin m) :
    w.radius e i.succ = w.radius e i.castSucc * (w.q i).d := by
  rw [radius, w.state_succ]
  exact mul_div_right_comm _ _ _

theorem radius_pos (i : Fin (m + 1)) : 0 < w.radius e i :=
  div_pos (w.state e i).pos e.pos

theorem radius_le_one (i : Fin (m + 1)) : w.radius e i ≤ 1 :=
  (div_le_one e.pos).mpr ((w.D_strictAnti e).antitone (Fin.zero_le i))

theorem length_normalized :
    w.length e / e.D = ∑ i : Fin m, w.radius e i.castSucc * (w.q i).s := by
  rw [length, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => mul_div_right_comm _ _ _

theorem length_telescope :
    w.length e / e.D + w.ratio e - 1 =
      ∑ i : Fin m, w.radius e i.castSucc *
        (tan ((w.q i).θ / 2) * sin (w.q i).δ + cos (w.q i).δ - 1) := by
  have hs := sum_step_sub (w.radius e)
  rw [w.radius_last, w.radius_zero] at hs
  rw [add_sub_assoc, ← hs, w.length_normalized, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w.radius_succ, ← SwitchControl.excess_eq]
  ring

theorem length_turn_bound : w.length e / e.D + w.ratio e - 1 ≤ w.b := by
  rw [w.length_telescope, b]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (w.q i).excess_le (w.radius_pos e i.castSucc).le).trans
    (mul_le_of_le_one_left (w.q i).hδ.le (w.radius_le_one e i.castSucc))

theorem half_lt_cos_b : 1 / 2 < cos w.b := by
  have h : 1 / 2 < cos (1 : ℝ) := by
    linarith [one_sub_sq_div_two_lt_cos (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact h.trans_le (cos_le_cos_of_nonneg_of_le_pi w.b_mem.1.le
    (by linarith [pi_gt_three]) w.b_mem.2)

theorem ratio_bounds (h : e.D + (w.finish e).D ≤ w.length e) :
    0 < w.ratio e ∧ w.ratio e ≤ w.b / 2 ∧ w.b / 2 ≤ 1 / 2 ∧ 1 / 2 < cos w.b := by
  have hs := div_le_div_of_nonneg_right h e.pos.le
  rw [add_div, div_self e.pos.ne', ← ratio] at hs
  refine ⟨w.radius_pos e (Fin.last m), ?_, by linarith [w.b_mem.2], w.half_lt_cos_b⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact le_trans (by linarith : 2 * w.ratio e ≤ w.length e / e.D + w.ratio e - 1)
    (w.length_turn_bound e)

def Zplus : Fin (m + 1) → ℝ :=
  Fin.lastCases 0 (fun i => w.radius e i.castSucc * cot (w.q i).θ)

def Zminus (i : Fin m) : ℝ :=
  w.radius e i.succ * cot ((w.q i).θ - (w.q i).δ)

def jump (i : Fin m) : ℝ := w.Zminus e i - w.Zplus e i.succ

theorem Zplus_last : w.Zplus e (Fin.last m) = 0 := Fin.lastCases_last

theorem Zplus_castSucc (i : Fin m) :
    w.Zplus e i.castSucc = w.radius e i.castSucc * cot (w.q i).θ :=
  Fin.lastCases_castSucc i

theorem jump_last_pos (i : Fin m) (hi : i.succ = Fin.last m) : 0 < w.jump e i := by
  have hc : 0 < cos ((w.q i).θ - (w.q i).δ) := cos_pos_of_mem_Ioo
    ⟨by linarith [(w.q i).hδθ, pi_pos], by linarith [(w.q i).hθ, (w.q i).hδ]⟩
  rw [jump, hi, w.Zplus_last, sub_zero, Zminus, cot_eq_cos_div_sin]
  exact mul_pos (w.radius_pos e _) (div_pos hc (w.q i).sin_out_pos)

theorem jump_nonneg (i : Fin m) : 0 ≤ w.jump e i := by
  by_cases hi : i.succ = Fin.last m
  · exact (w.jump_last_pos e i hi).le
  obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hi
  rw [jump, Zminus, ← hj, w.Zplus_castSucc, sub_nonneg]
  apply mul_le_mul_of_nonneg_left _ (w.radius_pos e _).le
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin,
    div_le_div_iff₀ (w.q j).sin_pos (w.q i).sin_out_pos,
    ← sub_nonneg, mul_comm (cos ((w.q i).θ - (w.q i).δ)), ← sin_sub]
  exact sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (w.fold i j hj.symm))
    (by linarith [(w.q j).θ_lt_pi, (w.q i).hδθ])

theorem rotation (i : Fin m) :
    w.radius e i.succ =
      w.radius e i.castSucc * cos (w.q i).δ - w.Zplus e i.castSucc * sin (w.q i).δ ∧
    w.Zminus e i =
      w.radius e i.castSucc * sin (w.q i).δ + w.Zplus e i.castSucc * cos (w.q i).δ := by
  have hs := (w.q i).sin_pos
  have ho := (w.q i).sin_out_pos
  rw [Zminus, w.radius_succ, w.Zplus_castSucc, SwitchControl.d,
    cot_eq_cos_div_sin, cot_eq_cos_div_sin]
  constructor <;> field_simp
  · rw [sin_sub]
  · rw [cos_sub]
    ring

end SwitchRun
end DelaunayDirect.StripConstruction
