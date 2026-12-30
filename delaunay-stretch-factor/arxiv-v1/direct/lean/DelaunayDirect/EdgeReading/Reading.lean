module

public import DelaunayDirect.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.EdgeReading

open Real Set

abbrev Profile := ℝ → ℝ → ℝ → ℝ

structure IsReading (f : Profile) : Prop where
  left : ∀ ⦃θ k⦄, θ ∈ Ioo 0 π → |k| ≤ 1 → f θ k 0 = 0
  reverse : ∀ ⦃θ k z⦄, θ ∈ Ioo 0 π → |k| ≤ 1 → z ∈ Icc 0 1 →
    f θ k z = k + f θ (-k) (1 - z)
  mono : ∀ ⦃k z⦄, |k| ≤ 1 → z ∈ Icc 0 1 → MonotoneOn (fun θ => f θ k z) (Ioo 0 π)

def value (f : Profile) (l r hA hB θ : ℝ) : ℝ :=
  hA + l * f θ ((hB - hA) / l) (r / l)

def onSide (f : Profile) (A B X : Point) (hA hB θ : ℝ) : ℝ :=
  value f (dist A B) (dist A X) hA hB θ

variable {f : Profile} {l r hA hB θ k : ℝ} {A B X : Point}

theorem value_affine (f : Profile) (l r hA hB θ c : ℝ) {s : ℝ} (hs : 0 < s) :
    value f (s * l) (s * r) (c + s * hA) (c + s * hB) θ =
      c + s * value f l r hA hB θ := by
  unfold value
  rw [add_sub_add_left_eq_sub, ← mul_sub, mul_div_mul_left _ _ hs.ne',
    mul_div_mul_left _ _ hs.ne']
  ring

theorem slope_bound (hl : 0 < l) (hh : |hA - hB| ≤ l) : |(hB - hA) / l| ≤ 1 := by
  rwa [abs_div, abs_of_pos hl, div_le_one hl, abs_sub_comm]

theorem fraction_mem (hab : A ≠ B) (hx : Wbtw ℝ A X B) :
    dist A X / dist A B ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg dist_nonneg dist_nonneg, (div_le_one (dist_pos.mpr hab)).mpr ?_⟩
  exact (le_add_of_nonneg_right dist_nonneg).trans_eq (dist_add_dist_eq_iff.mpr hx)

namespace IsReading

theorem right (hf : IsReading f) (hθ : θ ∈ Ioo 0 π) (hk : |k| ≤ 1) : f θ k 1 = k := by
  rw [hf.reverse hθ hk (right_mem_Icc.mpr zero_le_one), sub_self,
    hf.left hθ (by rwa [abs_neg]), add_zero]

theorem onSide_left (hf : IsReading f) (hab : A ≠ B) (hh : |hA - hB| ≤ dist A B)
    (hθ : θ ∈ Ioo 0 π) : onSide f A B A hA hB θ = hA := by
  rw [onSide, value, dist_self, zero_div, hf.left hθ (slope_bound (dist_pos.mpr hab) hh)]
  simp

theorem onSide_right (hf : IsReading f) (hab : A ≠ B) (hh : |hA - hB| ≤ dist A B)
    (hθ : θ ∈ Ioo 0 π) : onSide f A B B hA hB θ = hB := by
  have hl := dist_pos.mpr hab
  rw [onSide, value, div_self hl.ne', hf.right hθ (slope_bound hl hh),
    mul_div_cancel₀ _ hl.ne', add_sub_cancel]

theorem onSide_swap (hf : IsReading f) (hab : A ≠ B) (hh : |hA - hB| ≤ dist A B)
    (hx : Wbtw ℝ A X B) (hθ : θ ∈ Ioo 0 π) :
    onSide f A B X hA hB θ = onSide f B A X hB hA θ := by
  have hl := dist_pos.mpr hab
  have hz : 1 - dist A X / dist A B = dist B X / dist A B := by
    rw [dist_comm B X, ← sub_eq_of_eq_add' (dist_add_dist_eq_iff.mpr hx).symm, sub_div,
      div_self hl.ne']
  unfold onSide value
  rw [dist_comm B A, hf.reverse hθ (slope_bound hl hh) (fraction_mem hab hx),
    hz, ← neg_div, neg_sub, mul_add, mul_div_cancel₀ _ hl.ne']
  ring

theorem onSide_mono (hf : IsReading f) (hab : A ≠ B) (hh : |hA - hB| ≤ dist A B)
    (hx : Wbtw ℝ A X B) : MonotoneOn (onSide f A B X hA hB) (Ioo 0 π) := by
  intro α hα β hβ h
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (hf.mono (slope_bound (dist_pos.mpr hab) hh) (fraction_mem hab hx) hα hβ h) dist_nonneg) _

end IsReading

end DelaunayDirect.EdgeReading
