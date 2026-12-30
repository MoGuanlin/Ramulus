import DelaunayChains.Switches.SwitchProfile

namespace DelaunayChains.Switches

open ODEModel Real Set

noncomputable section

variable (S : ShootingBounds) {g : ℝ}

theorem P0_deriv (hg : g ∈ J_shoot) :
    HasDerivWithinAt (fun x => P0_fun S.C x (S.T x))
      (V0pp_fun S.C g (S.T g)) J_shoot g := by
  obtain ⟨ht, ht1, hQ, hp⟩ := S.hroot.2.1 g hg
  have hsq : 0 < 1 - S.T g ^ 2 := by nlinarith
  have hl : 0 < ell (S.T g) := Real.sqrt_pos.2 hsq
  have he : ell (S.T g) ^ 2 = 1 - S.T g ^ 2 := Real.sq_sqrt hsq.le
  have hell : HasDerivWithinAt (fun x => ell (S.T x))
      (-(S.T g) * odeRHS S.C g (S.T g) / ell (S.T g)) J_shoot g := by
    refine (((hp.fun_pow 2).const_sub 1).sqrt hsq.ne').congr_deriv ?_
    simp only [ell, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hA : HasDerivWithinAt (A_coef S.C) (-B_coef S.C g) J_shoot g :=
    ((hasDerivAt_cos g).const_mul S.C).hasDerivWithinAt.congr_deriv (mul_neg _ _)
  have hB : HasDerivWithinAt (B_coef S.C) (A_coef S.C g) J_shoot g :=
    ((hasDerivAt_sin g).const_mul S.C).hasDerivWithinAt
  refine (((hA.fun_sub hp).fun_div (hell.fun_pow 3) (pow_ne_zero 3 hl.ne')).fun_add
    ((hB.fun_mul hp).fun_div hell hl.ne')).congr_deriv ?_
  have hode : (1 - S.T g ^ 2) * (1 - B_coef S.C g - A_coef S.C g * S.T g) =
      odeRHS S.C g (S.T g) * Q_poly S.C g (S.T g) := (div_eq_iff hQ.ne).mp rfl
  unfold V0pp_fun
  unfold Q_poly at hode
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  rw [he]
  linear_combination hode

def profileSlope (r g : ℝ) : ℝ := (P0_fun S.C g (S.T g) - r) / A_coef S.C g

theorem A_pos (hg : g ∈ J_shoot) : 0 < A_coef S.C g :=
  zero_lt_one.trans (S.hshape_A_gt_one g hg)

theorem profileSlope_deriv (r : ℝ) (hg : g ∈ J_shoot) :
    HasDerivWithinAt (profileSlope S r)
      ((V0pp_fun S.C g (S.T g) + B_coef S.C g * (P0_fun S.C g (S.T g) - r) /
        A_coef S.C g) / A_coef S.C g) J_shoot g := by
  have hA : HasDerivWithinAt (A_coef S.C) (-B_coef S.C g) J_shoot g :=
    ((hasDerivAt_cos g).const_mul S.C).hasDerivWithinAt.congr_deriv (mul_neg _ _)
  have ha := A_pos S hg
  refine (((P0_deriv S hg).sub_const r).fun_div hA ha.ne').congr_deriv ?_
  field_simp
  ring

theorem profileSlope_strictMono {r : ℝ} (hr : r = 0 ∨ r = 1 / 50) :
    StrictMonoOn (profileSlope S r) J_shoot := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hx => (profileSlope_deriv S r hx).continuousWithinAt) ?_
  intro x hx
  have hx' := interior_subset hx
  rw [((profileSlope_deriv S r hx').hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
  refine div_pos ?_ (A_pos S hx')
  rcases hr with rfl | rfl
  · simpa only [sub_zero] using S.hshape_slope_mono_0 x hx'
  · exact S.hshape_slope_mono_corr x hx'

def hinge : ℝ := -82 / 100

theorem b_lt_hinge {S : ShootingBounds} (B : BoxBounds S) : B.b_zero < hinge := by
  unfold hinge
  linarith [B.hb_mem.2]

theorem hinge_lt_right : hinge < 31 / 100 := by norm_num [hinge]

theorem profileSlope_gap (hg : g ∈ J_shoot) :
    profileSlope S (1 / 50) g < profileSlope S 0 g :=
  div_lt_div_of_pos_right (by linarith) (A_pos S hg)

def leftSlope (g : ℝ) : ℝ :=
  if g ≤ hinge then profileSlope S (1 / 50) g else profileSlope S 0 g

def rightSlope (g : ℝ) : ℝ :=
  if g < hinge then profileSlope S (1 / 50) g else profileSlope S 0 g

theorem hinge_jump : leftSlope S hinge < rightSlope S hinge := by
  simp only [leftSlope, rightSlope, le_refl, ite_true, lt_irrefl, ite_false]
  exact profileSlope_gap S (by norm_num [hinge, J_shoot])

theorem leftSlope_le_rightSlope (g : ℝ) : leftSlope S g ≤ rightSlope S g := by
  rcases lt_trichotomy g hinge with h | rfl | h
  · simp [leftSlope, rightSlope, h, h.le]
  · exact (hinge_jump S).le
  · simp [leftSlope, rightSlope, h.not_ge, h.not_gt]

theorem slope_separation {x y : ℝ} (hx : x ∈ J_shoot) (hy : y ∈ J_shoot) (h : x < y) :
    rightSlope S x < leftSlope S y := by
  unfold rightSlope leftSlope
  by_cases h₁ : y ≤ hinge
  · rw [ite_eq_left (h.trans_le h₁), ite_eq_left h₁]
    exact profileSlope_strictMono S (.inr rfl) hx hy h
  rw [ite_eq_right h₁]
  have h₂ := profileSlope_strictMono S (.inl rfl) hx hy h
  split
  · exact (profileSlope_gap S hx).trans h₂
  · exact h₂

def dualObjective (u g : ℝ) : ℝ := V_of S.C S.T k_corr g - S.C * u * sin g

variable {S : ShootingBounds} (B : BoxBounds S) (u : ℝ)

private theorem objective_deriv {I : Set ℝ} {r : ℝ} (hg : g ∈ I) (hI : I ⊆ J_shoot)
    (hk : HasDerivWithinAt k_corr (-r) I g) :
    HasDerivWithinAt (dualObjective S u)
      (A_coef S.C g * (profileSlope S r g - u)) I g := by
  have hV := ((profile_deriv S (hI hg)).mono hI).fun_add hk
  refine (hV.fun_sub ((hasDerivAt_sin g).const_mul (S.C * u)).hasDerivWithinAt).congr_deriv ?_
  have ha := A_pos S (hI hg)
  rw [profileSlope, mul_sub, mul_div_cancel₀ _ ha.ne']
  unfold A_coef
  ring

theorem objective_deriv_left (hg : g ∈ Icc B.b_zero hinge) :
    HasDerivWithinAt (dualObjective S u) (A_coef S.C g * (profileSlope S (1 / 50) g - u))
      (Icc B.b_zero hinge) g := by
  refine objective_deriv u hg (Icc_subset_Icc (b_mem B).1 hinge_lt_right.le) ?_
  have h : HasDerivWithinAt (fun x => (hinge - x) / 50) (-1 / 50) (Icc B.b_zero hinge) g :=
    ((hasDerivWithinAt_id g _).const_sub hinge).div_const 50
  rw [← neg_div]
  refine h.congr_of_mem (fun x hx => ?_) hg
  have hx' : x ≤ -82 / 100 := hx.2
  rw [k_corr, max_eq_right (by linarith), hinge]
  ring

theorem objective_deriv_right (hg : g ∈ Icc hinge (31 / 100)) :
    HasDerivWithinAt (dualObjective S u) (A_coef S.C g * (profileSlope S 0 g - u))
      (Icc hinge (31 / 100)) g := by
  refine objective_deriv u hg (Icc_subset_Icc_left (by norm_num [hinge])) ?_
  rw [neg_zero]
  exact (hasDerivWithinAt_const g _ 0).congr_of_mem (fun _ hx => k_corr_eq_zero hx.1) hg

end

end DelaunayChains.Switches
