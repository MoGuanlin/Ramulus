import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.IntermediateValue

namespace DelaunayChains.ODEModel

open Set

noncomputable section

noncomputable def L_pi2 : ℝ := Real.pi / 2

def c0_center : ℝ := 1593498601846173 / 10 ^ 15
def g0_center : ℝ := -283907624539494 / 10 ^ 15
def q0_center : ℝ := 712253165880650 / 10 ^ 15
def z0_center : ℝ := 561160971069982 / 10 ^ 15

def C_lo18 : ℝ := 1593498601846181497 / 10 ^ 18
def C_hi18 : ℝ := 1593498601846181498 / 10 ^ 18

def boxX : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | |p.1 - c0_center| ≤ 1 / 10 ^ 10 ∧
       |p.2.1 - g0_center| ≤ 1 / 10 ^ 10 ∧
       |p.2.2.1 - q0_center| ≤ 1 / 10 ^ 10 ∧
       |p.2.2.2 - z0_center| ≤ 1 / 10 ^ 10}

def boxI : Set ℝ :=
  Icc (c0_center - 1 / 10 ^ 8) (c0_center + 1 / 10 ^ 8)

def boxB : Set (ℝ × ℝ) :=
  {p | |p.1 - g0_center| ≤ 1 / 10 ^ 6 ∧ |p.2 - q0_center| ≤ 1 / 10 ^ 6}

def J_shoot : Set ℝ := Icc (-88 / 100) (31 / 100)

def J_anchor (H : ℝ) : Set ℝ := Icc (-H) (g0_center + 1 / 10 ^ 6)

def IsCosineRoot (H : ℝ) : Prop :=
  0 < H ∧ H < 1 ∧ Real.cos H = H

def IsSwitchAngle (q w : ℝ) : Prop :=
  0 < w ∧ w < q ∧ w + Real.sin w = q - Real.sin q

def IsSwitchForward (θ J : ℝ) : Prop :=
  θ < J ∧ J < Real.pi ∧ J - Real.sin J = θ + Real.sin θ

noncomputable def A_coef (c x : ℝ) : ℝ := c * Real.cos x
noncomputable def B_coef (c x : ℝ) : ℝ := c * Real.sin x

noncomputable def Q_poly (c x t : ℝ) : ℝ :=
  1 - B_coef c x - 3 * A_coef c x * t + (2 + B_coef c x) * t ^ 2

noncomputable def odeRHS (c x t : ℝ) : ℝ :=
  (1 - t ^ 2) * (1 - B_coef c x - A_coef c x * t) / Q_poly c x t

noncomputable def ell (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)

noncomputable def V0_fun (c x t : ℝ) : ℝ :=
  (1 - 2 * t ^ 2 + A_coef c x * t ^ 3) / (ell t) ^ 3 + B_coef c x / ell t

def k_corr (x : ℝ) : ℝ := max 0 (-x - 82 / 100) / 50

noncomputable def V_of (c : ℝ) (p k : ℝ → ℝ) (x : ℝ) : ℝ :=
  V0_fun c x (p x) + k x

noncomputable def Z_of (c : ℝ) (p k : ℝ → ℝ) (x : ℝ) : ℝ :=
  V_of c p k x - 1 - B_coef c x

noncomputable def W_of (c : ℝ) (p k : ℝ → ℝ) (x : ℝ) : ℝ :=
  V_of c p k x + 1 + B_coef c x

noncomputable def P0_fun (c x t : ℝ) : ℝ :=
  (A_coef c x - t) / (ell t) ^ 3 + B_coef c x * t / ell t

noncomputable def V0pp_fun (c x t : ℝ) : ℝ :=
  (A_coef c x * t * (2 - t ^ 2) - 1) / (ell t) ^ 3

def IsRegularProfile (c : ℝ) (J : Set ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ x ∈ J, 0 < p x ∧ p x < 1 ∧ Q_poly c x (p x) < 0 ∧
    HasDerivWithinAt p (odeRHS c x (p x)) J x

noncomputable def d_turn (wfun : ℝ → ℝ) (q : ℝ) : ℝ := q - wfun q
noncomputable def rho_ratio (wfun : ℝ → ℝ) (q : ℝ) : ℝ := Real.sin (wfun q) / Real.sin q
noncomputable def j_arg (wfun : ℝ → ℝ) (s r : ℝ) : ℝ := -s - r + wfun r

noncomputable def Phi_of (c : ℝ) (p k : ℝ → ℝ) (wfun : ℝ → ℝ) (s r : ℝ) : ℝ :=
  Z_of c p k s - rho_ratio wfun r * W_of c p k (j_arg wfun s r)

def IsShootingRoot (H : ℝ) (wfun : ℝ → ℝ) (C g q t0 : ℝ) (T : ℝ → ℝ) : Prop :=
  (C, g, q, t0) ∈ boxX ∧
  IsRegularProfile C J_shoot T ∧
  T g = t0 ∧
  W_of C T k_corr (-H) = 0 ∧
  Phi_of C T k_corr wfun g q = 0 ∧
  HasDerivAt (fun s => Phi_of C T k_corr wfun s q) 0 g ∧
  HasDerivAt (fun r => Phi_of C T k_corr wfun g r) 0 q

def IsAnchoredProfile (H : ℝ) (c : ℝ) (tc : ℝ → ℝ) : Prop :=
  IsRegularProfile c (J_anchor H) tc ∧
  W_of c tc (fun _ => 0) (-H) = 0 ∧
  8768 / 10000 < tc (-H) ∧ tc (-H) < 8769 / 10000

def IsAnchoredRoot (H : ℝ) (wfun : ℝ → ℝ) (tFam : ℝ → ℝ → ℝ) (C g q : ℝ) : Prop :=
  C ∈ boxI ∧ (g, q) ∈ boxB ∧
  IsAnchoredProfile H C (tFam C) ∧
  Phi_of C (tFam C) (fun _ => 0) wfun g q = 0 ∧
  HasDerivAt (fun s => Phi_of C (tFam C) (fun _ => 0) wfun s q) 0 g ∧
  HasDerivAt (fun r => Phi_of C (tFam C) (fun _ => 0) wfun g r) 0 q

theorem boxX_proj_mem_boxIB {C g q t0 : ℝ} (h : (C, g, q, t0) ∈ boxX) :
    C ∈ boxI ∧ (g, q) ∈ boxB := by
  rcases h with ⟨hC, hg, hq, _⟩
  rw [abs_le] at hC hg hq
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

theorem k_corr_eq_zero {x : ℝ} (hx : -82 / 100 ≤ x) : k_corr x = 0 := by
  unfold k_corr
  have hle : -x - 82 / 100 ≤ 0 := by linarith
  rw [max_eq_left hle, zero_div]

end

end DelaunayChains.ODEModel
