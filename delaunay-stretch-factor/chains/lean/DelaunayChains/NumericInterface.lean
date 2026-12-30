import DelaunayChains.ODEModel

namespace DelaunayChains

open ODEModel Set

structure ShootingBounds where
  H : ℝ
  hH_root : IsCosineRoot H
  hH_lo : 73908 / 100000 < H
  hH_hi : H < 73909 / 100000
  wfun : ℝ → ℝ
  hwfun_spec : ∀ q, 0 < q → q < Real.pi → IsSwitchAngle q (wfun q)
  hwfun_zero : wfun 0 = 0
  C : ℝ
  g_star : ℝ
  q_star : ℝ
  t_star : ℝ
  T : ℝ → ℝ
  hroot : IsShootingRoot H wfun C g_star q_star t_star T
  hunique : ∀ C' g' q' t0' T',
    IsShootingRoot H wfun C' g' q' t0' T' →
    C' = C ∧ g' = g_star ∧ q' = q_star ∧ t0' = t_star
  hC_lo : C_lo18 < C
  hC_hi : C < C_hi18
  hg_star_box : -283907624545059411 / 10 ^ 18 < g_star ∧ g_star < -283907624545059409 / 10 ^ 18
  hq_star_box : 712253165885382070 / 10 ^ 18 < q_star ∧ q_star < 712253165885382072 / 10 ^ 18
  ht_star_box : 561160971073498773 / 10 ^ 18 < t_star ∧ t_star < 561160971073498775 / 10 ^ 18
  hshape_Tderiv_neg : ∀ x ∈ J_shoot, odeRHS C x (T x) < 0
  hshape_A_gt_one : ∀ x ∈ J_shoot, 1 < A_coef C x
  hshape_B_lt_one : ∀ x ∈ J_shoot, B_coef C x < 1
  hshape_P0_pos : ∀ x ∈ J_shoot, 1 / 50 < P0_fun C x (T x)
  hshape_Z0_pos : ∀ x ∈ J_shoot, 1 / 250 < V0_fun C x (T x) - 1 - B_coef C x
  hshape_slope_mono_0 : ∀ x ∈ J_shoot,
    0 < V0pp_fun C x (T x) + B_coef C x * P0_fun C x (T x) / A_coef C x
  hshape_slope_mono_corr : ∀ x ∈ J_shoot,
    0 < V0pp_fun C x (T x) + B_coef C x * (P0_fun C x (T x) - 1 / 50) / A_coef C x
  hV_neg_lo : V_of C T k_corr (-8793242643 / 10 ^ 10) < 0
  hV_pos_hi : 0 < V_of C T k_corr (-8793242639 / 10 ^ 10)
  hB_at_b_lt_neg1 : ∀ b ∈ Icc (-8793242643 / 10 ^ 10) (-8793242639 / 10 ^ 10),
    1 + B_coef C b < 0
  hslope_at_b : ∀ b ∈ Icc (-8793242643 / 10 ^ 10) (-8793242639 / 10 ^ 10),
    0 < (P0_fun C b (T b) - 1 / 50) / A_coef C b ∧
    (P0_fun C b (T b) - 1 / 50) / A_coef C b < 1
  hslope_at_right : 1 < P0_fun C (31 / 100) (T (31 / 100)) / A_coef C (31 / 100)
  hd_halfpi_lo : 128 / 100 < d_turn wfun L_pi2
  hd_halfpi_hi : d_turn wfun L_pi2 < 129 / 100
  hWe_top_lt_five : W_of C T k_corr (31 / 100) + 2 * C * (Real.sin (88 / 100) - Real.sin (31 / 100)) < 5

noncomputable def ShootingBounds.R_dual (S : ShootingBounds) (b u : ℝ) : ℝ :=
  sInf {y | ∃ g ∈ Icc b (31 / 100), y = V_of S.C S.T k_corr g - S.C * u * Real.sin g}

noncomputable def ShootingBounds.D_dual (S : ShootingBounds) (b u : ℝ) : ℝ :=
  S.R_dual b u - u

noncomputable def ShootingBounds.W_ext (S : ShootingBounds) (s : ℝ) : ℝ :=
  if s ≤ -S.H then 0
  else if s ≤ 31 / 100 then W_of S.C S.T k_corr s
  else W_of S.C S.T k_corr (31 / 100) + 2 * S.C * (Real.sin s - Real.sin (31 / 100))

structure BoxBounds (S : ShootingBounds) where
  b_zero : ℝ
  hb_mem : b_zero ∈ Icc (-8793242643 / 10 ^ 10) (-8793242639 / 10 ^ 10)
  hb_zero : V_of S.C S.T k_corr b_zero = 0
  cert_slide_pos_branch :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, ∀ Dp : ℝ,
      HasDerivWithinAt (S.D_dual b_zero) Dp (Icc 0 1) z →
      let e := 1 - x ^ 3
      let t := Real.sqrt (1 - x ^ 2)
      0 < S.C ^ 2 - (1 + e * Dp) ^ 2 ∧
      0 < (1 + x * z) * Real.sqrt (S.C ^ 2 - (1 + e * Dp) ^ 2) - t +
          t * ((1 + x + x ^ 2) / (1 + x)) * x * ((x + z) * Dp - S.D_dual b_zero z) -
          3 * t * x ^ 2 * S.D_dual b_zero z
  cert_outer_pos_off_contact :
    ∀ k ∈ J_shoot, ∀ q ∈ Icc (1 / 16 : ℝ) L_pi2,
      (1 / 64 < |k - S.g_star| ∨ 1 / 64 < |q - S.q_star|) →
      0 < Z_of S.C S.T k_corr k - rho_ratio S.wfun q * S.W_ext (-k - d_turn S.wfun q)
  cert_outer_contact_convex :
    ∀ k q : ℝ, |k - S.g_star| ≤ 1 / 64 → |q - S.q_star| ≤ 1 / 64 →
      -82 / 100 < k ∧ k < 31 / 100 ∧
      -S.H < j_arg S.wfun k q ∧ j_arg S.wfun k q < 31 / 100 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        let f := fun u => Phi_of S.C S.T k_corr S.wfun
          (S.g_star + u * (k - S.g_star)) (S.q_star + u * (q - S.q_star))
        (k ≠ S.g_star ∨ q ≠ S.q_star) → 0 < deriv (deriv f) t)
  cert_central1_pos_off_qe :
    ∀ q ∈ Icc L_pi2 (L_pi2 + S.H - 1 / 32),
      let a := L_pi2 - S.H
      let d := d_turn S.wfun q
      let k := max b_zero ((q - a) / 2 - d)
      let s := min ((a - q) / 2) (-d - b_zero)
      0 < -W_of S.C S.T k_corr k - rho_ratio S.wfun q * W_of S.C S.T k_corr s
  cert_central1_convex_near_qe :
    ∀ q ∈ Icc (L_pi2 + S.H - 1 / 32) (L_pi2 + S.H),
      let a := L_pi2 - S.H
      let d := d_turn S.wfun q
      b_zero < (q - a) / 2 - d ∧
      -82 / 100 < (q - a) / 2 - d ∧
      0 < deriv (deriv (fun r =>
        -W_of S.C S.T k_corr ((r - a) / 2 - d_turn S.wfun r) -
        rho_ratio S.wfun r * W_of S.C S.T k_corr ((a - r) / 2))) q
  cert_central2 :
    ∀ q ∈ Icc L_pi2 (L_pi2 + S.H), ∀ u ∈ Icc (0 : ℝ) 1,
      let x := -Real.cos q
      let d := d_turn S.wfun q
      let k1 := -41 / 40 + 3 * (q - L_pi2) / 4 + 63 * u / 100
      let k := min (S.H - d) k1
      let s := max (-S.H) (-d - k1)
      0 < (1 - x ^ 3) * S.D_dual b_zero u -
          (1 - u) * (1 + S.C * Real.sin k) -
          rho_ratio S.wfun q * W_of S.C S.T k_corr s

structure LimitFigureBounds where
  H : ℝ
  hH_root : IsCosineRoot H
  hH_bounds : 73908 / 100000 < H ∧ H < 73909 / 100000
  wfun : ℝ → ℝ
  hwfun_spec : ∀ q, 0 < q → q < Real.pi → IsSwitchAngle q (wfun q)
  tFam : ℝ → ℝ → ℝ
  htFam_anchor : ∀ c ∈ boxI, IsAnchoredProfile H c (tFam c)
  htFam_unique : ∀ c ∈ boxI, ∀ p : ℝ → ℝ, IsAnchoredProfile H c p →
    ∀ x ∈ J_anchor H, p x = tFam c x
  hstrip_w : ∀ p ∈ boxB, 293 / 10000 < wfun p.2 ∧ wfun p.2 < 294 / 10000
  hstrip_u : ∀ p ∈ boxB, 3989 / 10000 < p.1 + p.2 - wfun p.2 ∧ p.1 + p.2 - wfun p.2 < 399 / 1000
  hstrip_rho : ∀ p ∈ boxB, 0 < rho_ratio wfun p.2 ∧ rho_ratio wfun p.2 < 5 / 100
  hstrip_t : ∀ c ∈ boxI, ∀ x ∈ J_anchor H,
    56 / 100 < tFam c x ∧ tFam c x < 88 / 100 ∧
    -78 / 100 < odeRHS c x (tFam c x) ∧ odeRHS c x (tFam c x) < -62 / 100 ∧
    Q_poly c x (tFam c x) < -2 / 10
  hstrip_angles : ∀ c ∈ boxI, ∀ x ∈ J_anchor H,
    let p := Real.arcsin (tFam c x)
    25 / 100 < Real.sin (x + p) ∧ Real.sin (x + p) < 34 / 100 ∧
    93 / 100 < Real.cos (x + p) ∧
    7 / 10 < -Real.sin (x - p) ∧
    (-400 / 1000 ≤ x → 4 / 10 < Real.cos (x - p))
  hD_C_bounds : ∀ c ∈ boxI, ∀ p ∈ boxB,
    let Dc := deriv (fun c' => Phi_of c' (tFam c') (fun _ => 0) wfun p.1 p.2) c
    2 < Dc ∧ Dc < 3
  hD_CC_neg : ∀ c ∈ boxI, ∀ p ∈ boxB,
    deriv (deriv (fun c' => Phi_of c' (tFam c') (fun _ => 0) wfun p.1 p.2)) c < 0
  hD_gq_strongly_convex : ∀ c ∈ boxI, ∀ p1 ∈ boxB, ∀ p2 ∈ boxB,
    ∀ t ∈ Icc (0 : ℝ) 1,
      let f := fun u => Phi_of c (tFam c) (fun _ => 0) wfun
        (p1.1 + u * (p2.1 - p1.1)) (p1.2 + u * (p2.2 - p1.2))
      3 / 1000 * ((p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2) ≤ deriv (deriv f) t
  C_star : ℝ
  g_star : ℝ
  q_star : ℝ
  hrootA : IsAnchoredRoot H wfun tFam C_star g_star q_star
  hrootA_interior :
    |C_star - c0_center| < 1 / 10 ^ 11 ∧
    |g_star - g0_center| < 1 / 10 ^ 6 ∧
    |q_star - q0_center| < 1 / 10 ^ 6
  hrootA_unique : ∀ C' g' q',
    IsAnchoredRoot H wfun tFam C' g' q' →
    C' = C_star ∧ g' = g_star ∧ q' = q_star
  hgeom_sin_g : -281 / 1000 < Real.sin g_star ∧ Real.sin g_star < -28 / 100
  hgeom_p_at_g : Real.arcsin (tFam C_star g_star) < q_star
  hgeom_p_at_j : wfun q_star < Real.arcsin (tFam C_star (j_arg wfun g_star q_star))
  hgeom_init_center : 0 < Real.sin H - H * ell (tFam C_star (-H)) / tFam C_star (-H)
  hK0_lt_sqrt2 : (130 / 100 : ℝ) * (1 + 2 / 100) < Real.sqrt 2

end DelaunayChains
