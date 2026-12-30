import DelaunayChains.ODEModel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace DelaunayChains.SignedPotential

open ODEModel Set

noncomputable section

def F (c g y : ℝ) : ℝ := (1 - A_coef c g * y) / ell y + B_coef c g * ell y
def Fy (c g y : ℝ) : ℝ := (y - A_coef c g) / ell y ^ 3 - B_coef c g * y / ell y
def Fg (c g y : ℝ) : ℝ := B_coef c g * y / ell y + A_coef c g * ell y
def Fgy (c g y : ℝ) : ℝ := B_coef c g / ell y ^ 3 - A_coef c g * y / ell y

theorem hasDerivAt_A (c g : ℝ) : HasDerivAt (A_coef c) (-B_coef c g) g :=
  ((Real.hasDerivAt_cos g).const_mul c).congr_deriv (mul_neg _ _)

theorem hasDerivAt_B (c g : ℝ) : HasDerivAt (B_coef c) (A_coef c g) g :=
  (Real.hasDerivAt_sin g).const_mul c

variable {c g y x : ℝ} {s : Set ℝ}

private theorem radicand_pos (hy : y ∈ Ico (0 : ℝ) 1) : 0 < 1 - y ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one y).mpr ((abs_of_nonneg hy.1).trans_lt hy.2))

theorem ell_pos (hy : y ∈ Ico (0 : ℝ) 1) : 0 < ell y :=
  Real.sqrt_pos.mpr (radicand_pos hy)

theorem ell_sq (hy : y ∈ Ico (0 : ℝ) 1) : ell y ^ 2 = 1 - y ^ 2 :=
  Real.sq_sqrt (radicand_pos hy).le

section Curve

variable {a t : ℝ → ℝ} {da dt : ℝ}

theorem hasDerivWithinAt_ell (ht : HasDerivWithinAt t dt s x) (hy : t x ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun z => ell (t z)) (-(t x) * dt / ell (t x)) s x := by
  apply (((ht.fun_pow 2).const_sub 1).sqrt (radicand_pos hy).ne').congr_deriv
  unfold ell
  norm_num
  ring

theorem hasDerivWithinAt_F (c : ℝ) (ha : HasDerivWithinAt a da s x)
    (ht : HasDerivWithinAt t dt s x) (hy : t x ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun z => F c (a z) (t z))
      (Fg c (a x) (t x) * da + Fy c (a x) (t x) * dt) s x := by
  have hA := (hasDerivAt_A c (a x)).comp_hasDerivWithinAt x ha
  have hB := (hasDerivAt_B c (a x)).comp_hasDerivWithinAt x ha
  have hl := hasDerivWithinAt_ell ht hy
  have hn := (ell_pos hy).ne'
  apply ((((hA.fun_mul ht).const_sub 1).fun_div hl hn).fun_add (hB.fun_mul hl)).congr_deriv
  simp only [Function.comp_apply, Fg, Fy]
  field_simp
  rw [ell_sq hy]
  ring

theorem hasDerivWithinAt_Fy (c : ℝ) (ha : HasDerivWithinAt a da s x)
    (ht : HasDerivWithinAt t dt s x) (hy : t x ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun z => Fy c (a z) (t z))
      (Fgy c (a x) (t x) * da + Q_poly c (a x) (t x) / ell (t x) ^ 5 * dt) s x := by
  have hA := (hasDerivAt_A c (a x)).comp_hasDerivWithinAt x ha
  have hB := (hasDerivAt_B c (a x)).comp_hasDerivWithinAt x ha
  have hl := hasDerivWithinAt_ell ht hy
  have hn := (ell_pos hy).ne'
  apply (((ht.fun_sub hA).fun_div (hl.fun_pow 3) (pow_ne_zero 3 hn)).fun_sub
    ((hB.fun_mul ht).fun_div hl hn)).congr_deriv
  simp only [Function.comp_apply, Fgy, Q_poly]
  field_simp
  rw [show ell (t x) ^ 4 = (ell (t x) ^ 2) ^ 2 by ring, ell_sq hy]
  ring

end Curve

theorem hasDerivAt_F_y (c g : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (F c g) (Fy c g y) y := by
  rw [← hasDerivWithinAt_univ]
  simpa using hasDerivWithinAt_F c (hasDerivWithinAt_const y univ g)
    (hasDerivWithinAt_id y univ) hy

theorem hasDerivAt_Fy_y (c g : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (Fy c g) (Q_poly c g y / ell y ^ 5) y := by
  rw [← hasDerivWithinAt_univ]
  simpa using hasDerivWithinAt_Fy c (hasDerivWithinAt_const y univ g)
    (hasDerivWithinAt_id y univ) hy

theorem V0_eq_F_sub (c g : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
    V0_fun c g y = F c g y - y * Fy c g y := by
  have hn := (ell_pos hy).ne'
  unfold V0_fun F Fy
  field_simp
  rw [ell_sq hy]
  ring

theorem P0_eq_neg_Fy (c g y : ℝ) : P0_fun c g y = -Fy c g y := by
  unfold P0_fun Fy
  ring

theorem Fg_sub_mul_Fgy (c g : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
    Fg c g y - y * Fgy c g y = A_coef c g / ell y - B_coef c g * y ^ 3 / ell y ^ 3 := by
  have hn := (ell_pos hy).ne'
  unfold Fg Fgy
  field_simp
  rw [ell_sq hy]
  ring

theorem Fyy_mul_odeRHS (hy : y ∈ Ico (0 : ℝ) 1) (hQ : Q_poly c g y < 0) :
    Q_poly c g y / ell y ^ 5 * odeRHS c g y =
      (1 - B_coef c g - A_coef c g * y) / ell y ^ 3 := by
  have hn := (ell_pos hy).ne'
  unfold odeRHS
  rw [← ell_sq hy]
  field_simp [hQ.ne]

variable {T : ℝ → ℝ}

theorem hasDerivWithinAt_V0 (h : IsRegularProfile c s T) (hx : x ∈ s) :
    HasDerivWithinAt (fun z => V0_fun c z (T z)) (P0_fun c x (T x)) s x := by
  obtain ⟨h₀, h₁, hQ, ht⟩ := h x hx
  have hy : T x ∈ Ico (0 : ℝ) 1 := ⟨h₀.le, h₁⟩
  have hd := (hasDerivWithinAt_F c (hasDerivWithinAt_id x s) ht hy).fun_sub
    (ht.fun_mul (hasDerivWithinAt_Fy c (hasDerivWithinAt_id x s) ht hy))
  simp only [id_eq, mul_one, Fyy_mul_odeRHS hy hQ] at hd
  refine (hd.congr_deriv ?_).congr_of_mem ?_ hx
  · calc
      _ = (Fg c x (T x) - T x * Fgy c x (T x)) -
          T x * ((1 - B_coef c x - A_coef c x * T x) / ell (T x) ^ 3) := by ring
      _ = P0_fun c x (T x) := by
        rw [Fg_sub_mul_Fgy c x hy]
        have hn := (ell_pos hy).ne'
        unfold P0_fun
        field_simp
        rw [ell_sq hy]
        ring
  · intro z hz
    exact V0_eq_F_sub c z ⟨(h z hz).1.le, (h z hz).2.1⟩

theorem hasDerivWithinAt_P0 (h : IsRegularProfile c s T) (hx : x ∈ s) :
    HasDerivWithinAt (fun z => P0_fun c z (T z)) (V0pp_fun c x (T x)) s x := by
  obtain ⟨h₀, h₁, hQ, ht⟩ := h x hx
  have hy : T x ∈ Ico (0 : ℝ) 1 := ⟨h₀.le, h₁⟩
  have hd := hasDerivWithinAt_Fy c (hasDerivWithinAt_id x s) ht hy
  simp only [id_eq, mul_one, Fyy_mul_odeRHS hy hQ] at hd
  simp_rw [P0_eq_neg_Fy]
  apply hd.neg.congr_deriv
  have hn := (ell_pos hy).ne'
  unfold Fgy V0pp_fun
  field_simp
  rw [ell_sq hy]
  ring

theorem hasDerivWithinAt_derivWithin_V0 (h : IsRegularProfile c s T)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    HasDerivWithinAt (derivWithin (fun z => V0_fun c z (T z)) s) (V0pp_fun c x (T x)) s x :=
  (hasDerivWithinAt_P0 h hx).congr_of_mem
    (fun _ hz => (hasDerivWithinAt_V0 h hz).derivWithin (hs _ hz)) hx

end

end DelaunayChains.SignedPotential
