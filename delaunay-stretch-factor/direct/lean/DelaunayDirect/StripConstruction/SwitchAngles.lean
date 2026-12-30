module

public import DelaunayDirect.StripConstruction.SwitchStep
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction

open Real
open scoped EuclideanGeometry RealInnerProductSpace

theorem norm_ray {D : ℝ} (hD : 0 < D) (α : ℝ) : ‖ray D α‖ = D := by
  simpa using dist_of_ray (sub_zero (ray D α)) hD

theorem angle_ray {D E α β : ℝ} (hD : 0 < D) (hE : 0 < E)
    (h : 0 ≤ β - α ∧ β - α ≤ π) :
    InnerProductGeometry.angle (ray D α) (ray E β) = β - α := by
  have hi : ⟪ray D α, ray E β⟫ = cos (β - α) * (D * E) := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, ray, cos_sub]
    ring
  rw [InnerProductGeometry.angle, hi, norm_ray hD, norm_ray hE,
    mul_div_cancel_right₀ _ (mul_pos hD hE).ne', arccos_cos h.1 h.2]

namespace SwitchState

variable {e : ActiveEdge} (z : SwitchState e) (q : SwitchControl)

theorem pivot_angle : ∠ z.B e.A (z.step q).B = q.δ := by
  change InnerProductGeometry.angle (z.B - e.A) ((z.step q).B - e.A) = _
  rw [← neg_sub e.A, ← neg_sub e.A (z.step q).B, InnerProductGeometry.angle_neg_neg,
    z.radius, (z.step q).radius, angle_ray z.pos (z.step q).pos]
  · simp only [step, ← add_assoc, add_sub_cancel_left]
  · simpa only [step, ← add_assoc, add_sub_cancel_left] using
      And.intro q.hδ.le (q.hδθ.trans q.θ_lt_pi).le

theorem outgoing_angle : ∠ (z.step q).B z.B e.A = q.θ - q.δ := by
  change InnerProductGeometry.angle ((z.step q).B - z.B) (e.A - z.B) = _
  rw [z.moving, z.radius, angle_ray (z.side_pos q) z.pos]
  · change e.r + z.u - (e.r + (z.u + q.δ) - q.θ) = _
    ring
  · simp only [step]
    constructor <;> linarith [q.hδθ, q.hδ, q.θ_lt_pi]

theorem incoming_angle : ∠ z.B (z.step q).B e.A = π - q.θ := by
  change InnerProductGeometry.angle (z.B - (z.step q).B) (e.A - (z.step q).B) = _
  rw [← neg_sub (z.step q).B z.B, InnerProductGeometry.angle_neg_left, z.moving,
    (z.step q).radius, angle_ray (z.side_pos q) (z.step q).pos, sub_sub_cancel]
  rw [sub_sub_cancel]
  exact ⟨(q.hδ.trans q.hδθ).le, q.θ_lt_pi.le⟩

theorem fold_iff (p : SwitchControl) :
    ∠ (z.step q).B z.B e.A + ∠ (z.step q).B ((z.step q).step p).B e.A ≤ π ↔
      q.θ - q.δ ≤ p.θ := by
  rw [z.outgoing_angle, (z.step q).incoming_angle]
  constructor <;> intro h <;> linarith

end SwitchState
end DelaunayDirect.StripConstruction
