module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace DelaunayDirect.WordTransfer.Cap

open Real Set

abbrev Args := ℝ × ℝ × ℝ × ℝ

structure TrialParams (φ z a : ℝ) : Prop where
  angle : φ ∈ Ioo (-(π / 2)) (π / 2)
  label : |z| ≤ 1
  height : |a| < cos φ

def argument (φ a θ : ℝ) : ℝ := sin φ * cos θ + a * sin θ

def curve (φ z a θ : ℝ) : Args :=
  (arcsin (argument φ a θ), φ, θ, φ + z * sin θ)

theorem continuous_curve (φ z a : ℝ) : Continuous (curve φ z a) := by
  unfold curve argument
  fun_prop

namespace TrialParams

variable {φ z a θ : ℝ} (p : TrialParams φ z a) (ht : θ ∈ Ioo 0 π)

include p ht

theorem sine_bounds : sin (φ - θ) < argument φ a θ ∧ argument φ a θ < sin (φ + θ) := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  obtain ⟨hl, hu⟩ := abs_lt.mp p.height
  rw [sin_sub, sin_add, argument]
  exact ⟨by linarith only [mul_lt_mul_of_pos_right hl hs],
    add_lt_add_right (mul_lt_mul_of_pos_right hu hs) _⟩

theorem argument_mem : argument φ a θ ∈ Ioo (-1) 1 :=
  ⟨(neg_one_le_sin _).trans_lt (p.sine_bounds ht).1,
    (p.sine_bounds ht).2.trans_le (sin_le_one _)⟩

theorem cos_gamma_pos : 0 < cos (arcsin (argument φ a θ)) :=
  cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arcsin.mpr (p.argument_mem ht).1,
    arcsin_lt_pi_div_two.mpr (p.argument_mem ht).2⟩

theorem angle_bounds :
    |arcsin (argument φ a θ) - φ| < θ ∧ θ < π - |arcsin (argument φ a θ) + φ| := by
  let y := argument φ a θ
  have lower (x : ℝ) (hx : x < π / 2) (hs : sin x < y) : x < arcsin y := by
    rcases lt_or_ge x (-(π / 2)) with h | h
    · exact h.trans_le (neg_pi_div_two_le_arcsin _)
    · exact (lt_arcsin_iff_sin_lt' ⟨h, hx⟩).mpr hs
  have upper (x : ℝ) (hx : -(π / 2) < x) (hs : y < sin x) : arcsin y < x := by
    rcases le_or_gt x (π / 2) with h | h
    · exact (arcsin_lt_iff_lt_sin' ⟨hx, h⟩).mpr hs
    · exact (arcsin_le_pi_div_two _).trans_lt h
  obtain ⟨hl, hu⟩ := p.sine_bounds ht
  obtain ⟨hp, hp'⟩ : -(π / 2) < φ ∧ φ < π / 2 := p.angle
  obtain ⟨ht, ht'⟩ := ht
  have h₁ := lower (φ - θ) (by linarith) hl
  have h₂ := lower (-(φ - θ) - π) (by linarith) (by rw [sin_sub_pi, sin_neg, neg_neg]; exact hl)
  have h₃ := upper (φ + θ) (by linarith) hu
  have h₄ := upper (π - (φ + θ)) (by linarith) (by rw [sin_pi_sub]; exact hu)
  rw [lt_sub_comm (a := θ), abs_lt, abs_lt]
  constructor <;> constructor <;> linarith only [h₁, h₂, h₃, h₄]

theorem curve_deriv :
    ∃ g k : ℝ, HasDerivAt (curve φ z a) (g, 0, 1, k) θ ∧
      sin θ * g = (sin (arcsin (argument φ a θ)) * cos θ - sin φ) /
        cos (arcsin (argument φ a θ)) ∧
      sin θ * k = (φ + z * sin θ - φ) * cos θ := by
  have hA : HasDerivAt (argument φ a) (sin φ * -sin θ + a * cos θ) θ :=
    ((hasDerivAt_cos θ).const_mul (sin φ)).fun_add ((hasDerivAt_sin θ).const_mul a)
  obtain ⟨hl, hu⟩ := p.argument_mem ht
  have hγ := (hasDerivAt_arcsin hl.ne' hu.ne).comp θ hA
  rw [← cos_arcsin] at hγ
  have hψ := ((hasDerivAt_sin θ).const_mul z).const_add φ
  refine ⟨_, _, hγ.prodMk ((hasDerivAt_const θ φ).prodMk ((hasDerivAt_id' θ).prodMk hψ)),
    ?_, ?_⟩
  · rw [sin_arcsin hl.le hu.le]
    field_simp [(p.cos_gamma_pos ht).ne']
    unfold argument
    linear_combination -sin φ * sin_sq_add_cos_sq θ
  · ring

end TrialParams

end DelaunayDirect.WordTransfer.Cap
