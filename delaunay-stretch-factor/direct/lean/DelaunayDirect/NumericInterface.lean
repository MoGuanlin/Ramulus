import DelaunayDirect.DirectModel

namespace DelaunayDirect

open DirectModel Set

noncomputable section

structure MatchingRootBounds where
  a0 : ℝ
  ha0_root : IsCosineRoot a0
  hr0_bounds : 8317 / 10000 < r0_of a0 ∧ r0_of a0 < 8318 / 10000
  V_fam : ℝ → ℝ → ℝ
  beta_fam : ℝ → ℝ → ℝ
  hV_reg : ∀ c ∈ boxI, IsRegularODE a0 c domR (V_fam c)
  hV_unique : ∀ c ∈ boxI, ∀ V : ℝ → ℝ, IsRegularODE a0 c domR V →
    ∀ r ∈ domR, V r = V_fam c r
  hbeta_mem : ∀ c ∈ boxI, ∀ r ∈ domR, beta_fam c r ∈ Ioo (0 : ℝ) P_pi2
  hbeta_min : ∀ c ∈ boxI, ∀ r ∈ domR, ∀ j ∈ Ioo (0 : ℝ) P_pi2,
    odeObj c r (V_fam c r) (beta_fam c r) ≤ odeObj c r (V_fam c r) j
  C_circ : ℝ
  x_star : ℝ
  y_star : ℝ
  hmatch : IsMatchTriple a0 C_circ x_star y_star (V_fam C_circ)
  hmatch_unique : ∀ c x y V, IsMatchTriple a0 c x y V →
    c = C_circ ∧ x = x_star ∧ y = y_star
  hC_lo : C_lo15 < C_circ
  hC_hi : C_circ < C_hi15
  hbeta_r0_bounds : 10692 / 10000 < beta_fam C_circ (r0_of a0) ∧
                    beta_fam C_circ (r0_of a0) < 10693 / 10000
  hd_star_lt : d_ratio (Real.pi - x_star - y_star) < 5 / 100
  hbeta_deriv : ∀ r ∈ domR,
    deriv (beta_fam C_circ) r < 0 ∧
    20 / 100 < 1 + Real.cos (beta_fam C_circ r) * deriv (beta_fam C_circ) r
  hM_nonneg : ∀ x ∈ domR, ∀ y ∈ domR, 0 < Real.pi - x - y → Real.pi - x - y ≤ 1 →
    0 ≤ M_of C_circ (V_fam C_circ) x y

structure ProfileBounds (M : MatchingRootBounds) where
  V_ext : ℝ → ℝ
  beta_ext : ℝ → ℝ
  hV_ext_reg : IsRegularODE M.a0 M.C_circ (domExt M.a0) V_ext
  hV_ext_agree : ∀ r ∈ domR, V_ext r = M.V_fam M.C_circ r
  hbeta_ext_mem : ∀ r ∈ domExt M.a0, beta_ext r ∈ Ioo (0 : ℝ) P_pi2
  hbeta_ext_min : ∀ r ∈ domExt M.a0, ∀ j ∈ Ioo (0 : ℝ) P_pi2,
    odeObj M.C_circ r (V_ext r) (beta_ext r) ≤ odeObj M.C_circ r (V_ext r) j
  hV_ext_pos : ∀ r ∈ domExt M.a0, 25 / 10000 < V_ext r
  hV_ext_deriv_bound : ∀ r ∈ domExt M.a0, |deriv V_ext r| < 22 / 100
  hV_ext_convex : ∀ r ∈ domExt M.a0, 0 < deriv (deriv V_ext) r
  R_zero : ℝ
  hR_bounds : 18740123 / 10 ^ 7 < R_zero ∧ R_zero < 187401231 / 10 ^ 8
  hR_deriv : deriv V_ext R_zero = 0
  hVR_bounds : 26 / 10000 < V_ext R_zero ∧ V_ext R_zero < 262 / 100000
  hcos_bcap : 1013 / 1000 < M.C_circ * Real.cos (88 / 100)
  hG_deriv_bounds : ∀ r ∈ domExt M.a0,
    95 / 100 < M.C_circ * Real.sin r + deriv V_ext r ∧
    M.C_circ * Real.sin r + deriv V_ext r < 16 / 10

structure IntervalBounds (M : MatchingRootBounds) (P : ProfileBounds M) where
  r1_root : ℝ
  hr1_bounds : 10190416 / 10 ^ 7 < r1_root ∧ r1_root < 10190425 / 10 ^ 7
  hF_gt_204 : 204 / 100 < Real.pi - r0_of M.a0

structure PreliminaryCap where
  H_cap : ℝ → ℝ → ℝ → ℝ → ℝ
  hH_lip_psi : ∀ γ φ θ ψ1 ψ2,
    |γ - φ| < θ → θ < Real.pi - |γ + φ| →
    |H_cap γ φ θ ψ2 - H_cap γ φ θ ψ1| ≤ |ψ2 - ψ1|
  hH_face_mono : ∀ γ φ1 θ1 φ2 θ2 ψ,
    |γ - φ1| < θ1 → θ1 < Real.pi - |γ + φ1| →
    |γ - φ2| < θ2 → θ2 < Real.pi - |γ + φ2| →
    |φ2 - φ1| ≤ θ2 - θ1 →
    H_cap γ φ1 θ1 ψ ≤ H_cap γ φ2 θ2 ψ
  hH_ends_in : ∀ γ φ θ, |γ - φ| < θ → θ < Real.pi - |γ + φ| →
    P_pi2 - U0_cap * Real.cos γ ≤ H_cap γ φ θ γ
  hH_ends_out : ∀ γ φ θ, |γ - φ| < θ → θ < Real.pi - |γ + φ| →
    H_cap γ φ θ (-γ) ≤ U0_cap * Real.cos γ - P_pi2
  hH_trial_mono : ∀ φ z a θ1 θ2,
    -P_pi2 < φ → φ < P_pi2 → |z| ≤ 1 → |a| < Real.cos φ →
    0 < θ1 → θ1 ≤ θ2 → θ2 < Real.pi →
    let expr := fun θ =>
      let γ := Real.arcsin (Real.sin φ * Real.cos θ + a * Real.sin θ)
      let ψ := φ + z * Real.sin θ
      (P_pi2 - θ - H_cap γ φ θ ψ - U0_cap * Real.cos θ * Real.cos φ) / Real.sin θ
    expr θ1 ≤ expr θ2

end

end DelaunayDirect
