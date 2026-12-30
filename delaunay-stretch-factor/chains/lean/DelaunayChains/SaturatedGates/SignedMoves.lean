import DelaunayChains.SaturatedGates.SignedStates

noncomputable section
namespace DelaunayChains.SaturatedGates.SignedState
open Interfaces ODEModel Real

def δ (s : SignedState) (r : ℝ) : ℝ := 2 * r * (s.ψ - s.φ)

theorem δ_eq (s : SignedState) (r : ℝ) :
    s.δ r = (if s.σ then 1 else -1) * (2 * (r * sin s.θ)) := by
  unfold δ φ
  ring

def W (s : SignedState) (H : Potential) (U γ r o c : ℝ) : ℝ :=
  r * (L_pi2 - s.θ - H s.σ γ s.ψ s.θ) + U * (c - o)

def excess (U α β c c' : ℝ) : ℝ := (α + β) / 2 - U * (c' - c)

variable {s t : SignedState} {γ r U α β : ℝ}

theorem W_affine (H : Potential) (U o c a b : ℝ) :
    s.W H U γ (a * r) (a * o + b) (a * c + b) = a * s.W H U γ r o c := by
  unfold W
  ring

theorem H_of_W (H : Potential) (U o c : ℝ) (hr : 0 < r) :
    H s.σ γ s.ψ s.θ = L_pi2 - s.θ - (s.W H U γ r o c - U * (c - o)) / r := by
  rw [W, add_sub_cancel_right, mul_div_cancel_left₀ _ hr.ne', sub_sub_cancel]

private theorem scaled_eq_zero (hr : 0 < r) (x : ℝ) : 2 * r * x = 0 ↔ x = 0 :=
  mul_eq_zero.trans (or_iff_right (mul_pos two_pos hr).ne')

private theorem scaled_nonpos (hr : 0 < r) (x : ℝ) : r * x ≤ 0 ↔ x ≤ 0 := by
  simpa only [mul_zero] using (mul_le_mul_iff_of_pos_left (b := x) (c := 0) hr)

theorem update_iff (hr : 0 < r)
    (hα : α = r * (t.qPlus γ - s.qPlus γ)) (hβ : β = r * (t.qMinus γ - s.qMinus γ)) :
    s.δ r + (α - β) = t.δ r ↔ s.ψ = t.ψ := by
  have he : s.δ r + (α - β) - t.δ r = 2 * r * (s.ψ - t.ψ) := by
    rw [hα, hβ]
    unfold δ qPlus qMinus
    ring
  rw [← sub_eq_zero, he, scaled_eq_zero hr, sub_eq_zero]

theorem move_mean (hα : α = r * (t.qPlus γ - s.qPlus γ))
    (hβ : β = r * (t.qMinus γ - s.qMinus γ)) : (α + β) / 2 = r * (t.θ - s.θ) := by
  rw [hα, hβ]
  unfold qPlus qMinus
  ring

theorem move_eq (H : Potential) (U o c c' : ℝ)
    (hα : α = r * (t.qPlus γ - s.qPlus γ)) (hβ : β = r * (t.qMinus γ - s.qMinus γ)) :
    excess U α β c c' + t.W H U γ r o c' - s.W H U γ r o c =
      r * (H s.σ γ s.ψ s.θ - H t.σ γ t.ψ t.θ) := by
  rw [excess, move_mean hα hβ, W, W]
  ring

theorem move_iff (H : Potential) (U o c c' : ℝ) (hr : 0 < r)
    (hα : α = r * (t.qPlus γ - s.qPlus γ)) (hβ : β = r * (t.qMinus γ - s.qMinus γ)) :
    excess U α β c c' + t.W H U γ r o c' ≤ s.W H U γ r o c ↔
    H s.σ γ s.ψ s.θ ≤ H t.σ γ t.ψ t.θ := by
  rw [← sub_nonpos, move_eq H U o c c' hα hβ, scaled_nonpos hr, sub_nonpos]

theorem move_le (K : SignedPotentialCriterion U) (o c c' : ℝ)
    (hr : 0 < r) (hs : s.Valid γ) (ht : t.Valid γ) (ho : s.Ordered t)
    (hα : α = r * (t.qPlus γ - s.qPlus γ)) (hβ : β = r * (t.qMinus γ - s.qMinus γ))
    (hd : s.δ r + (α - β) = t.δ r) :
    excess U α β c c' + t.W K.H U γ r o c' ≤ s.W K.H U γ r o c := by
  rw [move_iff K.H U o c c' hr hα hβ]
  exact (ordered_tests_iff K.H).mp ⟨K.one_sign, K.change_sign⟩ hs ht ho
    ((update_iff hr hα hβ).mp hd)

theorem initial_update_iff (hr : 0 < r) (hα : α = r * s.qPlus γ) (hβ : β = r * s.qMinus γ) :
    α - β = s.δ r ↔ s.ψ = γ := by
  have he : α - β - s.δ r = 2 * r * (γ - s.ψ) := by
    rw [hα, hβ]
    unfold δ qPlus qMinus
    ring
  rw [← sub_eq_zero, he, scaled_eq_zero hr, sub_eq_zero, eq_comm]

theorem final_update_iff (hr : 0 < r) (hα : α = r * (π + 2 * γ - s.qPlus γ))
    (hβ : β = r * (π - 2 * γ - s.qMinus γ)) :
    s.δ r + (α - β) = 0 ↔ s.ψ = -γ := by
  have he : s.δ r + (α - β) = 2 * r * (s.ψ - -γ) := by
    rw [hα, hβ]
    unfold δ qPlus qMinus
    ring
  rw [he, scaled_eq_zero hr, sub_eq_zero]

theorem initial_eq (H : Potential) (U o c : ℝ)
    (hα : α = r * s.qPlus γ) (hβ : β = r * s.qMinus γ) :
    excess U α β (o - r * cos γ) c + s.W H U γ r o c =
      r * (L_pi2 - U * cos γ - H s.σ γ s.ψ s.θ) := by
  rw [hα, hβ]
  unfold excess W qPlus qMinus
  ring

theorem final_eq (H : Potential) (U o c : ℝ)
    (hα : α = r * (π + 2 * γ - s.qPlus γ)) (hβ : β = r * (π - 2 * γ - s.qMinus γ)) :
    excess U α β c (o + r * cos γ) - s.W H U γ r o c =
      r * (L_pi2 - U * cos γ + H s.σ γ s.ψ s.θ) := by
  rw [hα, hβ]
  unfold excess W qPlus qMinus L_pi2
  ring

theorem initial_iff (H : Potential) (U o c : ℝ) (hr : 0 < r)
    (hα : α = r * s.qPlus γ) (hβ : β = r * s.qMinus γ) :
    excess U α β (o - r * cos γ) c + s.W H U γ r o c ≤ 0 ↔
    L_pi2 - U * cos γ ≤ H s.σ γ s.ψ s.θ := by
  rw [initial_eq H U o c hα hβ, scaled_nonpos hr, sub_nonpos]

theorem final_iff (H : Potential) (U o c : ℝ) (hr : 0 < r)
    (hα : α = r * (π + 2 * γ - s.qPlus γ)) (hβ : β = r * (π - 2 * γ - s.qMinus γ)) :
    excess U α β c (o + r * cos γ) ≤ s.W H U γ r o c ↔
    H s.σ γ s.ψ s.θ ≤ U * cos γ - L_pi2 := by
  rw [← sub_nonpos, final_eq H U o c hα hβ, scaled_nonpos hr]
  constructor <;> intro h <;> linarith

theorem initial_le (K : SignedPotentialCriterion U) (o c : ℝ) (hr : 0 < r) (hs : s.Valid γ)
    (hα : α = r * s.qPlus γ) (hβ : β = r * s.qMinus γ) (hd : α - β = s.δ r) :
    excess U α β (o - r * cos γ) c + s.W K.H U γ r o c ≤ 0 := by
  have he := (initial_update_iff hr hα hβ).mp hd
  rw [Valid, he] at hs
  rw [initial_iff K.H U o c hr hα hβ, he]
  exact K.ends_in s.σ γ s.θ hs

theorem final_le (K : SignedPotentialCriterion U) (o c : ℝ) (hr : 0 < r) (hs : s.Valid γ)
    (hα : α = r * (π + 2 * γ - s.qPlus γ)) (hβ : β = r * (π - 2 * γ - s.qMinus γ))
    (hd : s.δ r + (α - β) = 0) :
    excess U α β c (o + r * cos γ) ≤ s.W K.H U γ r o c := by
  have he := (final_update_iff hr hα hβ).mp hd
  rw [Valid, he] at hs
  rw [final_iff K.H U o c hr hα hβ, he]
  exact K.ends_out s.σ γ s.θ hs

end DelaunayChains.SaturatedGates.SignedState
