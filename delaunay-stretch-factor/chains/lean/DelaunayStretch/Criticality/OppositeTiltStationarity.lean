module

public import DelaunayStretch.Criticality.OppositeTiltDirections
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Real Set

namespace Wedge

theorem directions_of_slope_balance {a b φ τ₁ τ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) (h₁ : τ₁ ∈ Ioo (-(π / 2)) (π / 2))
    (h₂ : τ₂ ∈ Ioo (-(π / 2)) (π / 2))
    (he : (a + b) * tan φ = a * tan τ₁ + b * tan τ₂) :
    (τ₁ < φ ∧ φ < τ₂) ∨ (τ₂ < φ ∧ φ < τ₁) ∨ (τ₁ = φ ∧ τ₂ = φ) := by
  rw [add_mul] at he
  rcases lt_trichotomy τ₁ φ with hl | heq | hr
  · have ht := mul_lt_mul_of_pos_left (strictMonoOn_tan h₁ hφ hl) ha
    have hu : b * tan φ < b * tan τ₂ := by linarith only [he, ht]
    rw [mul_lt_mul_iff_right₀ hb, strictMonoOn_tan.lt_iff_lt hφ h₂] at hu
    exact Or.inl ⟨hl, hu⟩
  · rw [heq, add_right_inj, mul_right_inj' hb.ne'] at he
    exact Or.inr (Or.inr ⟨heq, injOn_tan h₂ hφ he.symm⟩)
  · have ht := mul_lt_mul_of_pos_left (strictMonoOn_tan hφ h₁ hr) ha
    have hu : b * tan τ₂ < b * tan φ := by linarith only [he, ht]
    rw [mul_lt_mul_iff_right₀ hb, strictMonoOn_tan.lt_iff_lt h₂ hφ] at hu
    exact Or.inr (Or.inl ⟨hu, hr⟩)

theorem strictMonoOn_inv_cos :
    StrictMonoOn (fun t : ℝ => (cos t)⁻¹) (Ico 0 (π / 2)) := by
  have hc {t : ℝ} (ht : t ∈ Ico 0 (π / 2)) : 0 < cos t :=
    cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le ht.1, ht.2⟩
  intro s hs t ht hst
  exact (inv_lt_inv₀ (hc hs) (hc ht)).mpr
    (cos_lt_cos_of_nonneg_of_le_pi_div_two hs.1 ht.2.le hst)

theorem inv_cos_tiltLambda : (cos tiltLambda)⁻¹ = 159 / 100 := by
  rw [cos_tiltLambda, inv_div]

theorem tiltLambda_lt_of_lt_sec {t : ℝ} (ht : t ∈ Ico 0 (π / 2))
    (h : 159 / 100 < (cos t)⁻¹) : tiltLambda < t := by
  have hl : tiltLambda ∈ Ico 0 (π / 2) :=
    ⟨(lt_trans (by positivity) tiltLambda_mem.1).le, tiltLambda_mem.2⟩
  exact (strictMonoOn_inv_cos.lt_iff_lt hl ht).mp (inv_cos_tiltLambda.trans_lt h)

end Wedge

namespace DiskChain

variable {n : ℕ} {C : DiskChain n} {j : Fin n}

theorem IsWedge.oppositePartials_y_eq (hw : C.IsWedge j.castSucc) :
    y (C.oppositePartials j) = x (C.oppositePartials j) * tan (C.oppositeTau j) := by
  have hx : 0 < x (C.oppositePartials j) := hw.E_pos
  rw [C.tan_oppositeTau, mul_comm, div_mul_cancel₀ _ hx.ne']
end DiskChain
end DelaunayStretch
