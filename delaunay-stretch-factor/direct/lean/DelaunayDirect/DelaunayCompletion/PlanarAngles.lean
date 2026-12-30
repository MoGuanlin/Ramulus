module

public import DelaunayDirect.DelaunayCompletion.PlanarDirections
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Real
open scoped InnerProductSpace EuclideanGeometry

theorem inner_coordinates (P Q : Pt) :
    ⟪P, Q⟫_ℝ = x P * x Q + y P * y Q := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, x, y, mul_comm]

theorem sin_angle_mul_norms (P Q : Pt) :
    sin (InnerProductGeometry.angle P Q) * (‖P‖ * ‖Q‖) = |det₂ P Q| := by
  have h : ⟪P, P⟫_ℝ * ⟪Q, Q⟫_ℝ - ⟪P, Q⟫_ℝ * ⟪P, Q⟫_ℝ = det₂ P Q ^ 2 := by
    simp only [inner_coordinates, det₂]
    ring
  rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm, h, sqrt_sq_eq_abs]

variable {A B C : Pt}

theorem oppositeAngle_mem_Ioo (h : orient A B C ≠ 0) :
    ∠ A C B ∈ Set.Ioo 0 π := by
  have hn : ¬Collinear ℝ ({A, C, B} : Set Pt) := by
    intro hc
    apply h
    rw [orient_swap, orient_eq_zero_of_collinear hc, neg_zero]
  exact ⟨EuclideanGeometry.angle_pos_of_not_collinear hn,
    EuclideanGeometry.angle_lt_pi_of_not_collinear hn⟩

theorem cot_oppositeAngle (h : orient A B C ≠ 0) :
    cot (∠ A C B) = ⟪A - C, B - C⟫_ℝ / |orient A B C| := by
  have hs := (sin_pos_of_mem_Ioo (oppositeAngle_mem_Ioo h)).ne'
  apply (eq_div_iff (abs_ne_zero.mpr h)).mpr
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hs ⊢
  rw [orient_cyclic A B C, orient_cyclic B C A, orient_eq_det₂, ← sin_angle_mul_norms,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, cot_eq_cos_div_sin,
    ← mul_assoc, div_mul_cancel₀ _ hs]

variable {θ ψ : ℝ}

theorem cot_add_cot_eq_sin_add (hθ : θ ∈ Set.Ioo 0 π) (hψ : ψ ∈ Set.Ioo 0 π) :
    cot θ + cot ψ = sin (θ + ψ) / (sin θ * sin ψ) := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin,
    div_add_div _ _ (sin_pos_of_mem_Ioo hθ).ne' (sin_pos_of_mem_Ioo hψ).ne',
    sin_add, add_comm (cos θ * sin ψ)]

theorem sin_add_sign (hθ : θ ∈ Set.Ioo 0 π) (hψ : ψ ∈ Set.Ioo 0 π) :
    (0 ≤ sin (θ + ψ) ↔ θ + ψ ≤ π) ∧ (sin (θ + ψ) = 0 ↔ θ + ψ = π) := by
  rcases lt_trichotomy (θ + ψ) π with h | h | h
  · have hs := sin_pos_of_pos_of_lt_pi (add_pos hθ.1 hψ.1) h
    exact ⟨iff_of_true hs.le h.le, iff_of_false hs.ne' h.ne⟩
  · simp [h]
  · have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
      (sub_lt_iff_lt_add.mpr (add_lt_add hθ.2 hψ.2))
    rw [sin_sub_pi, neg_pos] at hs
    exact ⟨iff_of_false hs.not_ge h.not_ge, iff_of_false hs.ne h.ne'⟩

end DelaunayDirect.DelaunayCompletion
