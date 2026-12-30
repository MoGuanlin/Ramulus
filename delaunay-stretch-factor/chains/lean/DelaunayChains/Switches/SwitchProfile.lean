import DelaunayChains.NumericInterface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace DelaunayChains.Switches

open ODEModel Real Set

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S)

theorem level_pos (S : ShootingBounds) : 0 < S.C :=
  lt_trans (by norm_num [C_lo18]) S.hC_lo

theorem b_mem : B.b_zero ∈ J_shoot := by
  constructor <;> linarith [B.hb_mem.1, B.hb_mem.2]

theorem profile_deriv (S : ShootingBounds) {g : ℝ} (hg : g ∈ J_shoot) :
    HasDerivWithinAt (fun x => V0_fun S.C x (S.T x)) (P0_fun S.C g (S.T g)) J_shoot g := by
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
  have hn := (((hp.fun_pow 2).const_mul 2).const_sub 1).fun_add (hA.fun_mul (hp.fun_pow 3))
  refine ((hn.fun_div (hell.fun_pow 3) (pow_ne_zero 3 hl.ne')).fun_add
    (hB.fun_div hell hl.ne')).congr_deriv ?_
  have hode : (1 - S.T g ^ 2) * (1 - B_coef S.C g - A_coef S.C g * S.T g) =
      odeRHS S.C g (S.T g) * Q_poly S.C g (S.T g) := (div_eq_iff hQ.ne).mp rfl
  unfold P0_fun
  unfold Q_poly at hode
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  rw [he]
  linear_combination S.T g * hode

theorem profile_strictMono (S : ShootingBounds) :
    StrictMonoOn (V_of S.C S.T k_corr) J_shoot := by
  have hd (x) (hx : x ∈ J_shoot) := (profile_deriv S hx).fun_sub
    ((hasDerivWithinAt_id x J_shoot).div_const 50)
  have hm := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (show ContinuousOn (fun x => V0_fun S.C x (S.T x) - x / 50) J_shoot from
      fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => by
      have hx' := interior_subset hx
      exact (sub_pos.mpr (S.hshape_P0_pos x hx')).trans_eq
        ((hd x hx').hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv.symm)
  intro x hx y hy hxy
  have h := hm hx hy hxy
  unfold V_of k_corr
  rcases le_total 0 (-x - 82 / 100) with hle | hle
  · rw [max_eq_right hle]
    linarith [le_max_right (0 : ℝ) (-y - 82 / 100)]
  · rw [max_eq_left hle]
    linarith [le_max_left (0 : ℝ) (-y - 82 / 100)]

theorem W_strictMono (S : ShootingBounds) :
    StrictMonoOn (W_of S.C S.T k_corr) J_shoot := by
  intro x hx y hy hxy
  have hsin := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, two_le_pi])
    (by linarith [hy.2, two_le_pi]) hxy.le
  exact add_lt_add_of_lt_of_le (add_lt_add_left (profile_strictMono S hx hy hxy) _)
    (mul_le_mul_of_nonneg_left hsin (level_pos S).le)

theorem dual_domain : Icc B.b_zero (31 / 100) ⊆ J_shoot :=
  Icc_subset_Icc (b_mem B).1 le_rfl

theorem dual_min (u : ℝ) :
    ∃ g ∈ Icc B.b_zero (31 / 100),
      S.R_dual B.b_zero u = V_of S.C S.T k_corr g - S.C * u * sin g ∧
      ∀ x ∈ Icc B.b_zero (31 / 100),
        S.R_dual B.b_zero u ≤ V_of S.C S.T k_corr x - S.C * u * sin x := by
  have hV : ContinuousOn (V_of S.C S.T k_corr) J_shoot :=
    (show ContinuousOn (fun x => V0_fun S.C x (S.T x)) J_shoot from
      fun x hx => (profile_deriv S hx).continuousWithinAt).add
      (show ContinuousOn k_corr J_shoot by unfold k_corr; fun_prop)
  obtain ⟨g, hg, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (b_mem B).2)
    ((hV.mono (dual_domain B)).sub (continuousOn_const.mul continuous_sin.continuousOn)
      (f := V_of S.C S.T k_corr) (g := fun x => S.C * u * sin x))
  have he : S.R_dual B.b_zero u = V_of S.C S.T k_corr g - S.C * u * sin g := by
    refine IsLeast.csInf_eq ⟨⟨g, hg, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx
  exact ⟨g, hg, he, fun x hx => he.trans_le (hmin hx)⟩

theorem dual_le (u : ℝ) {x : ℝ} (hx : x ∈ Icc B.b_zero (31 / 100)) :
    S.R_dual B.b_zero u ≤ V_of S.C S.T k_corr x - S.C * u * sin x := by
  obtain ⟨_, _, _, h⟩ := dual_min B u
  exact h x hx

theorem V_nonneg {x : ℝ} (hx : x ∈ Icc B.b_zero (31 / 100)) :
    0 ≤ V_of S.C S.T k_corr x :=
  B.hb_zero ▸ (profile_strictMono S).monotoneOn (b_mem B) (dual_domain B hx) hx.1

theorem D_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ S.D_dual B.b_zero u := by
  obtain ⟨g, hg, he, _⟩ := dual_min B u
  have hZ : 0 ≤ Z_of S.C S.T k_corr g := by
    unfold Z_of V_of k_corr
    linarith [S.hshape_Z0_pos g (dual_domain B hg), le_max_left (0 : ℝ) (-g - 82 / 100)]
  unfold ShootingBounds.D_dual
  rw [he]
  unfold Z_of B_coef at hZ
  linarith only [mul_nonneg (sub_nonneg.mpr hu.2) (V_nonneg B hg), mul_nonneg hu.1 hZ]

theorem dual_zero : S.R_dual B.b_zero 0 = 0 := by
  have hlo := D_nonneg B (left_mem_Icc.mpr zero_le_one)
  have hhi := dual_le B 0 (left_mem_Icc.mpr (b_mem B).2)
  exact le_antisymm (by simpa [B.hb_zero] using hhi)
    (by simpa [ShootingBounds.D_dual] using hlo)

end

end DelaunayChains.Switches
