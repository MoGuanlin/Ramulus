import DelaunayChains.Basic.GeneralPosition
import DelaunayChains.DiskChain
import DelaunayChains.ChainReduction
import DelaunayChains.NumericInterface

namespace DelaunayChains.Interfaces

open ODEModel

def SignedDomain (σ : Bool) (γ ψ θ : ℝ) : Prop :=
  let s : ℝ := if σ then 1 else -1
  let φ := ψ - s * Real.sin θ
  |γ - φ| < θ ∧ θ < Real.pi - |γ + φ|

structure SignedPotentialCriterion (U : ℝ) where
  H : Bool → ℝ → ℝ → ℝ → ℝ
  ends_in : ∀ σ γ θ, SignedDomain σ γ γ θ →
    L_pi2 - U * Real.cos γ ≤ H σ γ γ θ
  ends_out : ∀ σ γ θ, SignedDomain σ γ (-γ) θ →
    H σ γ (-γ) θ ≤ U * Real.cos γ - L_pi2
  one_sign : ∀ σ γ ψ θ1 θ2,
    SignedDomain σ γ ψ θ1 → SignedDomain σ γ ψ θ2 → θ1 ≤ θ2 →
    H σ γ ψ θ1 ≤ H σ γ ψ θ2
  change_sign : ∀ σ γ ψ θ J,
    0 < θ → θ < Real.pi → IsSwitchForward θ J →
    SignedDomain σ γ ψ θ → SignedDomain (!σ) γ ψ J →
    H σ γ ψ θ ≤ H (!σ) γ ψ J
  pencil : ∀ σ φ η θ1 θ2,
    |φ| < L_pi2 → |η| < Real.cos φ →
    0 < θ1 → θ1 ≤ θ2 → θ2 < Real.pi →
    let s : ℝ := if σ then 1 else -1
    let expr := fun θ =>
      let γ := Real.arcsin (η * Real.sin θ + Real.cos θ * Real.sin φ)
      let ψ := φ + s * Real.sin θ
      (L_pi2 - θ - H σ γ ψ θ) / Real.sin θ +
        U * (η * Real.tan φ - (Real.cos θ / Real.sin θ) * Real.cos φ)
    expr θ1 ≤ expr θ2

structure MaximalChainContract where
  K_cap : ℕ → ℝ
  le_K_cap : ∀ (N n : ℕ), n ≤ N → ∀ (C : DiskChain n), C.P ≤ K_cap N * C.L
  attained : ∀ (N : ℕ), ∃ (n : ℕ) (C : DiskChain n),
    n ≤ N ∧
    C.P = K_cap N * C.L ∧
    C.d (Fin.last (n + 1)) = 0 ∧
    (∀ i : Fin (n + 1), |C.d i.castSucc| ≤ 2 * C.h i.castSucc) ∧
    (∀ j : Fin n, 0 < C.rail j.castSucc .upper + C.rail j.succ .upper ∧
                  0 < C.rail j.castSucc .lower + C.rail j.succ .lower)

structure CriterionContract where
  sufficiency : MaximalChainContract → ∀ {U : ℝ}, L_pi2 ≤ U →
    SignedPotentialCriterion U → ChainInequality U

structure PotentialContract (S : ShootingBounds) (B : BoxBounds S) where
  H : Bool → ℝ → ℝ → ℝ → ℝ
  ends_in : ∀ σ γ θ, SignedDomain σ γ γ θ →
    L_pi2 - S.C * Real.cos γ ≤ H σ γ γ θ
  ends_out : ∀ σ γ θ, SignedDomain σ γ (-γ) θ →
    H σ γ (-γ) θ ≤ S.C * Real.cos γ - L_pi2
  one_sign : ∀ σ γ ψ θ1 θ2,
    SignedDomain σ γ ψ θ1 → SignedDomain σ γ ψ θ2 → θ1 ≤ θ2 →
    H σ γ ψ θ1 ≤ H σ γ ψ θ2
  pencil : ∀ σ φ η θ1 θ2,
    |φ| < L_pi2 → |η| < Real.cos φ →
    0 < θ1 → θ1 ≤ θ2 → θ2 < Real.pi →
    let s : ℝ := if σ then 1 else -1
    let expr := fun θ =>
      let γ := Real.arcsin (η * Real.sin θ + Real.cos θ * Real.sin φ)
      let ψ := φ + s * Real.sin θ
      (L_pi2 - θ - H σ γ ψ θ) / Real.sin θ +
        S.C * (η * Real.tan φ - (Real.cos θ / Real.sin θ) * Real.cos φ)
    expr θ1 ≤ expr θ2

structure SwitchContract (S : ShootingBounds) (B : BoxBounds S) where
  criterion : PotentialContract S B → SignedPotentialCriterion S.C

structure IntegerCoordinatesContract where
  approx_pair :
    ∀ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S), u ≠ v →
    ∀ ε : ℝ, 0 < ε →
      ∃ (X : Finset Pt) (DX : DelaunayTriangulation X) (x y : X),
        GeneralPosition X ∧ IntegerSites X ∧ x ≠ y ∧
        d_D D u v / dist u v - ε < d_D DX x y / dist x y
  witnesses_to_intGP : ∀ {U : ℝ}, DelaunayWitnesses U → DelaunayIntGPWitnesses U

structure FigureContract (fig : LimitFigureBounds) where
  Sigma : Set Pt
  F_label : Pt → ℝ
  T_tip : Pt
  T_tip_star : Pt
  T_x : ℝ
  L_tip : ℝ
  hTx_pos : 0 < T_x
  hL_eq : L_tip = fig.C_star * T_x
  hT_mem : T_tip ∈ Sigma
  hTstar_mem : T_tip_star ∈ Sigma
  hdist_tips : dist T_tip_star T_tip = 2 * T_x
  hlabel_tips : F_label T_tip - F_label T_tip_star = 2 * L_tip
  hSigma_compact : IsCompact Sigma
  hF_cont : ContinuousOn F_label Sigma

structure MeshContract (fig : LimitFigureBounds) (P1 : FigureContract fig) where
  K_compact : Set Pt
  Fe : Pt → ℝ
  hSigma_sub_K : P1.Sigma ⊆ K_compact
  hK_compact : IsCompact K_compact
  hFe_cont : ContinuousOn Fe K_compact
  hFe_eq : ∀ p ∈ P1.Sigma, Fe p = P1.F_label p
  lower_witnesses : DelaunayWitnesses fig.C_star

structure RootContract (S : ShootingBounds) (fig : LimitFigureBounds) where
  roots_agree : S.C = fig.C_star ∧ S.g_star = fig.g_star ∧ S.q_star = fig.q_star
  profile_agree : ∀ x ∈ J_anchor S.H, S.T x = fig.tFam S.C x

end DelaunayChains.Interfaces
