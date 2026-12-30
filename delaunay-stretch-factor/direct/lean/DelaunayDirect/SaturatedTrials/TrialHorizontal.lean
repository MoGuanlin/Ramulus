import DelaunayDirect.SaturatedTrials.TrialVector

namespace DelaunayDirect.SaturatedTrials.Pattern.FreeTrial

open Real

noncomputable section

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial)

def decreaseHat (ξ : ℝ) (f : Fin (m + 1)) :=
  (t.curve ξ).weight (P 0).w f / t.leftWeight * ((t.curve ξ).A f - (t.curve ξ).B f)

theorem curve_D_left (hp : P.Strict) (ξ : ℝ) :
    (∑ f with f ≤ t.left, t.decreaseHat ξ f) = t.DL - t.Δi ξ := by
  calc
    _ = ∑ f with f ≤ t.left, (t.weight f * (P.A f - P.B f) -
          if f = t.left then t.Δi ξ else 0) := by
      refine Finset.sum_congr rfl fun f hf => ?_
      have hl := (Finset.mem_filter.mp hf).2
      rw [decreaseHat, t.weight_before hp ξ hl,
        t.curve_A_other hp.toFeasible ξ (hl.trans_lt Fin.castSucc_lt_succ).ne, ← weight]
      by_cases he : f = t.left
      · subst f
        rw [t.curve_B_left, iHat, i, t.weight_left hp, ite_eq_left rfl, one_mul, one_mul,
          sub_add_eq_sub_sub]
      · rw [t.curve_B_other hp.toFeasible ξ he, ite_eq_right he, sub_zero]
    _ = _ := by simp [Finset.sum_sub_distrib, DL]

theorem curve_D_right (hp : P.Strict) (ξ : ℝ) :
    (∑ f with t.right ≤ f, t.decreaseHat ξ f) =
      t.rHat ξ / t.r * t.DR + t.rHat ξ * t.Δj ξ := by
  calc
    _ = ∑ f with t.right ≤ f, (t.rHat ξ / t.r * (t.weight f * (P.A f - P.B f)) +
          if f = t.right then t.rHat ξ * t.Δj ξ else 0) := by
      refine Finset.sum_congr rfl fun f hf => ?_
      have hr := (Finset.mem_filter.mp hf).2
      rw [decreaseHat, t.weight_after hp ξ hr, mul_div_assoc, ← weight,
        t.curve_B_other hp.toFeasible ξ (Fin.castSucc_lt_succ.trans_le hr).ne', ← mul_assoc]
      by_cases he : f = t.right
      · subst f
        rw [t.curve_A_right, jHat, j, ite_eq_left rfl, ← r,
          div_mul_cancel₀ _ (t.r_pos hp).ne']
        ring
      · rw [t.curve_A_other hp.toFeasible ξ he, ite_eq_right he, add_zero]
    _ = _ := by simp [Finset.sum_add_distrib, DR, Finset.mul_sum]

theorem curve_D (hp : P.Strict) (ξ : ℝ) :
    (t.curve ξ).D (P 0).w / t.leftWeight =
      t.DL - t.Δi ξ + t.rHat ξ / t.r * t.DR + t.rHat ξ * t.Δj ξ := by
  calc
    _ = ∑ f, t.decreaseHat ξ f := by
      simp only [Variables.D, Finset.sum_div, decreaseHat, div_mul_eq_mul_div]
    _ = _ := by rw [t.split_faces, t.curve_D_left hp, t.curve_D_right hp, add_assoc]

def cosineTerms (v ξ : ℝ) :=
  t.𝒜 v * (1 - cos (t.Δi ξ)) + t.rHat ξ / t.r * t.ℬ v * (1 - cos (t.Δq ξ))

def sineRemainder (v ξ : ℝ) :=
  t.H v t.i * (sin (t.Δi ξ) - t.Δi ξ) -
    t.rHat ξ * t.H v t.j * (sin (t.Δq ξ) - t.Δq ξ)

theorem horizontal_split (hp : P.Strict) (v ξ : ℝ) :
    (t.curve ξ).D (P 0).w / t.leftWeight - t.Ustar v ξ =
      (t.DL - t.𝒜 v) +
      (-t.Δi ξ + t.rHat ξ * t.Δj ξ + t.H v t.i * t.Δi ξ -
        t.rHat ξ * t.H v t.j * t.Δq ξ) -
      t.Q v * cos (t.iHat ξ) +
      t.rHat ξ * ((t.DR - t.ℬ v) / t.r + t.Q v * cos (t.jHat ξ)) +
      t.cosineTerms v ξ + t.sineRemainder v ξ := by
  rw [t.curve_D hp, t.Ustar_eq hp, cosineTerms, sineRemainder]
  linear_combination -t.H v t.j * sin (t.Δq ξ) *
    div_mul_cancel₀ (t.rHat ξ) (t.r_pos hp).ne'

variable {v Y ρL ρR ξ : ℝ}

theorem right_linear (hξ : t.VariationAt ξ) (hr : Y = t.H v t.j + t.τ * ρR)
    (hs : ¬P.Tight t.right → ρR = 0) :
    -(t.rHat ξ * t.H v t.j * t.Δq ξ) =
      -(t.rHat ξ * Y * t.Δq ξ) + t.rHat ξ * ρR * t.Δj ξ := by
  have he : t.τ * ρR * t.Δq ξ = ρR * t.Δj ξ := by
    by_cases ht : P.Tight t.right
    · rw [hξ.tight ht, mul_mul_mul_comm, t.τ_mul_τ, one_mul]
    · simp [hs ht]
  rw [hr]
  linear_combination t.rHat ξ * he

theorem linear_terms (hp : P.Strict) (hξ : t.VariationAt ξ)
    (hl : Y = t.H v t.i + ρL) (hr : Y = t.H v t.j + t.τ * ρR)
    (hs : ¬P.Tight t.right → ρR = 0) :
    -t.Δi ξ + t.rHat ξ * t.Δj ξ + t.H v t.i * t.Δi ξ - t.rHat ξ * t.H v t.j * t.Δq ξ =
      -(1 + ρL) * t.Δi ξ + t.rHat ξ * (1 + ρR) * t.Δj ξ +
        t.rHat ξ * (Y * t.z * sin t.j) - Y * t.z * sin t.i := by
  rw [sub_eq_add_neg, t.right_linear hξ hr hs]
  linear_combination -t.Δi ξ * hl - Y * hξ.turn - Y * t.z * t.r_mul_sin hp

def T (v Y Nj y : ℝ) :=
  ((t.DR - t.ℬ v) / t.r + Y * t.z * sin t.j + Nj * y + t.Q v * cos (t.j + y)) /
    sin (t.j + y)

theorem sin_mul_T (v Y Nj y : ℝ) (hy : sin (t.j + y) ≠ 0) :
    sin (t.j + y) * t.T v Y Nj y =
      (t.DR - t.ℬ v) / t.r + Y * t.z * sin t.j + Nj * y + t.Q v * cos (t.j + y) :=
  mul_div_cancel₀ _ hy

theorem sin_iHat_mul_T (v Y Nj ξ : ℝ) :
    sin (t.iHat ξ) * t.T v Y Nj (t.Δj ξ) =
      t.rHat ξ * ((t.DR - t.ℬ v) / t.r + Y * t.z * sin t.j +
        Nj * t.Δj ξ + t.Q v * cos (t.jHat ξ)) := by
  rw [T, rHat, jHat, div_mul_eq_mul_div, mul_div_assoc]

def horizontalMain (v Y Ni Nj ξ : ℝ) :=
  -Ni * t.Δi ξ - t.Q v * cos (t.iHat ξ) + sin (t.iHat ξ) * t.T v Y Nj (t.Δj ξ)

theorem horizontal_eq (hp : P.Strict) (hξ : t.VariationAt ξ)
    (hl : Y = t.H v t.i + ρL) (hr : Y = t.H v t.j + t.τ * ρR)
    (hs : ¬P.Tight t.right → ρR = 0) :
    (t.curve ξ).D (P 0).w / t.leftWeight - t.Ustar v ξ =
      (t.DL - t.𝒜 v - Y * t.z * sin t.i) +
      t.horizontalMain v Y (1 + ρL) (1 + ρR) ξ +
      t.cosineTerms v ξ + t.sineRemainder v ξ := by
  rw [t.horizontal_split hp, t.linear_terms hp hξ hl hr hs, horizontalMain, t.sin_iHat_mul_T]
  ring

end

end DelaunayDirect.SaturatedTrials.Pattern.FreeTrial
