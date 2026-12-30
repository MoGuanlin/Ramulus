module

public import DelaunayDirect.StripConstruction.BalancedFan
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction

open Real

structure SwitchControl where
  δ : ℝ
  θ : ℝ
  hδ : 0 < δ
  hδθ : δ < θ
  hθ : θ ≤ π / 2

namespace SwitchControl

variable (q : SwitchControl)

def d : ℝ := sin (q.θ - q.δ) / sin q.θ
def s : ℝ := sin q.δ / sin q.θ

theorem θ_lt_pi : q.θ < π := by linarith [q.hθ, pi_pos]

theorem sin_pos : 0 < sin q.θ :=
  sin_pos_of_pos_of_lt_pi (q.hδ.trans q.hδθ) q.θ_lt_pi

theorem sin_out_pos : 0 < sin (q.θ - q.δ) :=
  sin_pos_of_pos_of_lt_pi (sub_pos.mpr q.hδθ) ((sub_lt_self _ q.hδ).trans q.θ_lt_pi)

theorem d_mem : 0 < q.d ∧ q.d < 1 :=
  ⟨div_pos q.sin_out_pos q.sin_pos, (div_lt_one q.sin_pos).mpr
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [q.hδθ, pi_pos]) q.hθ (sub_lt_self _ q.hδ))⟩

theorem s_pos : 0 < q.s :=
  div_pos (sin_pos_of_pos_of_lt_pi q.hδ (q.hδθ.trans q.θ_lt_pi)) q.sin_pos

theorem triangle : 1 < q.d + q.s := by
  have hc : cos q.δ < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (q.hδθ.trans q.θ_lt_pi).le q.hδ
  have hs := sin_pos_of_pos_of_lt_pi q.hδ (q.hδθ.trans q.θ_lt_pi)
  rw [d, s, ← add_div, one_lt_div q.sin_pos]
  calc
    sin q.θ = sin (q.θ - q.δ) * cos q.δ + cos (q.θ - q.δ) * sin q.δ := by
      rw [← sin_add, sub_add_cancel]
    _ < _ := add_lt_add_of_lt_of_le (mul_lt_of_lt_one_right q.sin_out_pos hc)
      (mul_le_of_le_one_left hs.le (cos_le_one _))

theorem moving_vector (D α : ℝ) :
    ray D (α - q.δ) - ray (D * q.d) α = ray (D * q.s) (α - q.θ) := by
  have hs := q.sin_pos
  ext i
  fin_cases i <;> simp [ray, d, s, sin_sub, cos_sub] <;> field_simp <;> ring

end SwitchControl

structure SwitchState (e : ActiveEdge) where
  D : ℝ
  u : ℝ
  S : ℝ
  f : ℝ
  pos : 0 < D
  feasible : |f - e.L| ≤ D

namespace SwitchState

def start (e : ActiveEdge) : SwitchState e where
  D := e.D
  u := 0
  S := 0
  f := e.low
  pos := e.pos
  feasible := by simp [ActiveEdge.low, abs_of_pos e.pos]

variable {e : ActiveEdge} (z : SwitchState e) (q : SwitchControl)

def B : Pt := e.A - ray z.D (e.r + z.u)

theorem start_B (e : ActiveEdge) : (start e).B = e.B := by
  simp [B, start, ← e.cross]

theorem radius : e.A - z.B = ray z.D (e.r + z.u) := sub_sub_cancel _ _

theorem radius_length : dist e.A z.B = z.D := dist_of_ray z.radius z.pos

theorem side_pos : 0 < z.D * q.s := mul_pos z.pos q.s_pos

theorem clip_bounds :
    e.L - z.D * q.d < z.f + z.D * q.s ∧ z.f - z.D * q.s < e.L + z.D * q.d := by
  have h := mul_lt_mul_of_pos_left q.triangle z.pos
  obtain ⟨hl, hu⟩ := abs_le.mp z.feasible
  constructor <;> linarith

def step : SwitchState e where
  D := z.D * q.d
  u := z.u + q.δ
  S := z.S + z.D * q.s
  f := min (z.f + z.D * q.s) (e.L + z.D * q.d)
  pos := mul_pos z.pos q.d_mem.1
  feasible := by
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
    refine ⟨le_min ?_ ?_, ?_⟩
    · linarith [(z.clip_bounds q).1]
    · linarith [mul_pos z.pos q.d_mem.1]
    · rw [add_comm (z.D * q.d)]
      exact min_le_right _ _

theorem radius_lt : (z.step q).D < z.D := mul_lt_of_lt_one_right z.pos q.d_mem.2

theorem moving : (z.step q).B - z.B = ray (z.D * q.s) (e.r + (z.step q).u - q.θ) := by
  rw [← sub_sub_sub_cancel_left _ _ e.A, z.radius, (z.step q).radius]
  simpa only [step, ← add_assoc, add_sub_cancel_right] using
    q.moving_vector z.D (e.r + (z.u + q.δ))

theorem moving_length : dist (z.step q).B z.B = z.D * q.s :=
  dist_of_ray (z.moving q) (z.side_pos q)

theorem face_pos : PositiveFace e.A z.B (z.step q).B := by
  rw [positive_at_first, z.radius, (z.step q).radius]
  apply det_ray_pos z.pos (z.step q).pos
  simpa only [step, ← add_assoc, add_sub_cancel_left] using And.intro q.hδ (q.hδθ.trans q.θ_lt_pi)

theorem edge_bounds :
    |(z.step q).f - e.L| ≤ dist e.A (z.step q).B ∧
    |(z.step q).f - z.f| ≤ dist (z.step q).B z.B := by
  rw [(z.step q).radius_length, z.moving_length]
  refine ⟨(z.step q).feasible, ?_⟩
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  change _ ≤ min (z.f + z.D * q.s) (e.L + z.D * q.d) ∧ _ ≤ _
  refine ⟨le_min ?_ ?_, ?_⟩
  · linarith [z.side_pos q]
  · linarith [(z.clip_bounds q).2]
  · rw [add_comm (z.D * q.s)]
    exact min_le_left _ _

theorem tight_predecessor :
    (z.step q).f = z.f + dist (z.step q).B z.B ∨
    (z.step q).f = e.L + dist e.A (z.step q).B := by
  rw [z.moving_length, (z.step q).radius_length]
  exact min_choice _ _

theorem saturated_step (h : z.f = e.L + z.D) : (z.step q).f = e.L + (z.step q).D := by
  change min (z.f + z.D * q.s) (e.L + (z.step q).D) = _
  exact min_eq_right (by linarith [z.radius_lt q, z.side_pos q])

theorem before_saturation (h : (z.step q).f ≠ e.L + (z.step q).D) :
    (z.step q).f = z.f + z.D * q.s := by
  have ht := z.tight_predecessor q
  rw [z.moving_length, (z.step q).radius_length] at ht
  exact ht.resolve_right h

theorem step_clip {a : ℝ} (h : z.f = min a (e.L + z.D)) :
    (z.step q).f = min (a + z.D * q.s) (e.L + (z.step q).D) := by
  have hc : e.L + (z.step q).D ≤ e.L + z.D + z.D * q.s := by
    linarith [z.radius_lt q, z.side_pos q]
  change min (z.f + z.D * q.s) (e.L + (z.step q).D) = _
  rw [h, ← min_add_add_right, min_assoc, min_eq_right hc]

end SwitchState
end DelaunayDirect.StripConstruction
