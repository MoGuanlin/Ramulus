import DelaunayChains.SignedCriterion.PencilGeometry
import DelaunayChains.SignedCriterion.OrderedMoves

noncomputable section

namespace DelaunayChains.SignedCriterion.Gate
open Real Set Interfaces ODEModel

variable (G : Gate) {O O' : Disk}

def eta : ℝ := G.midY / G.h

theorem h_mul_eta : G.h * G.eta = G.midY := mul_div_cancel₀ _ G.h_pos.ne'

theorem straddle_iff_eta (m h φ : ℝ) (hh : 0 < h) :
    0 < m + h * cos φ ∧ m - h * cos φ < 0 ↔ |m / h| < cos φ := by
  rw [abs_div, abs_of_pos hh, div_lt_iff₀ hh, mul_comm (cos φ), abs_lt,
    neg_lt_iff_pos_add, sub_neg]

theorem abs_eta_lt : |G.eta| < cos G.phi := by
  rw [eta, ← straddle_iff_eta _ _ _ G.h_pos, ← G.y_a, ← G.y_b]
  exact ⟨G.above, G.below⟩

theorem sin_gamma_pencil (hO : G.OnCircle O) :
    sin (gamma O) = G.eta * sin (G.theta O) + cos (G.theta O) * sin G.phi := by
  rw [G.sin_gamma hO, div_eq_iff O.radius_pos.ne', G.center_y hO, ← G.h_mul_eta,
    ← G.radius_mul_sin_theta hO, ← G.radius_mul_cos_theta hO]
  ring

theorem gamma_pencil (hO : G.OnCircle O) :
    gamma O = arcsin (G.eta * sin (G.theta O) + cos (G.theta O) * sin G.phi) := by
  have hγ := (abs_gamma_lt_iff O).mpr (G.center_height_lt hO)
  rw [← G.sin_gamma_pencil hO, arcsin_sin' (Ioo_subset_Icc_self (abs_lt.mp hγ))]

theorem crossingX_sub_center (O : Disk) :
    G.crossingX - x O.center = G.h * G.eta * tan G.phi - G.offset O * cos G.phi := by
  rw [G.center_x O, G.h_mul_eta, tan_eq_sin_div_cos, ← mul_div_assoc]
  apply mul_right_cancel₀ G.cos_phi_pos.ne'
  rw [sub_mul, G.crossingX_mul_cos, sub_mul, div_mul_cancel₀ _ G.cos_phi_pos.ne']
  ring

theorem crossingX_sub_center_angles (hO : G.OnCircle O) :
    G.crossingX - x O.center =
      O.radius * ((sin (gamma O) * sin G.phi - cos (G.theta O)) / cos G.phi) := by
  rw [← mul_div_assoc, eq_div_iff G.cos_phi_pos.ne', sub_mul, G.crossingX_mul_cos,
    G.center_x O, mul_sub, ← mul_assoc, G.sin_gamma hO, mul_div_cancel₀ _ O.radius_pos.ne',
    G.center_y hO, G.radius_mul_cos_theta hO]
  linear_combination -G.offset O * sin_sq_add_cos_sq G.phi

theorem exists_gate_of_pencil {φ η : ℝ} (hφ : |φ| < π / 2) (hη : |η| < cos φ)
    (x₀ h : ℝ) (hh : 0 < h) :
    ∃ G : Gate, G.midX = x₀ ∧ G.midY = h * η ∧ G.h = h ∧ G.phi = φ ∧ G.eta = η := by
  have hs := (straddle_iff_eta (h * η) h φ hh).mpr (by rwa [mul_div_cancel_left₀ _ hh.ne'])
  let G : Gate := ⟨!₂[x₀ - h * sin φ, h * η + h * cos φ],
    !₂[x₀ + h * sin φ, h * η - h * cos φ], hs.1, hs.2⟩
  have hx : x G.b - x G.a = 2 * h * sin φ := by
    change x₀ + h * sin φ - (x₀ - h * sin φ) = _
    ring
  have hy : y G.a - y G.b = 2 * h * cos φ := by
    change h * η + h * cos φ - (h * η - h * cos φ) = _
    ring
  have hd : dist G.a G.b = 2 * h := by
    apply (sq_eq_sq₀ dist_nonneg (mul_pos zero_lt_two hh).le).mp
    rw [dist_sq_coordinates, sub_sq_comm (x G.a), hx, hy, mul_pow (2 * h), mul_pow (2 * h),
      ← mul_add, sin_sq_add_cos_sq, mul_one]
  have hm : G.midY = h * η := by
    change (h * η + h * cos φ + (h * η - h * cos φ)) / 2 = _
    ring
  have hl : G.h = h := by rw [Gate.h, hd, mul_div_cancel_left₀ _ two_ne_zero]
  refine ⟨G, ?_, hm, hl, ?_, ?_⟩
  · change (x₀ - h * sin φ + (x₀ + h * sin φ)) / 2 = _
    ring
  · rw [phi, hx, hd, mul_div_cancel_left₀ _ (mul_pos zero_lt_two hh).ne',
      arcsin_sin' (Ioo_subset_Icc_self (abs_lt.mp hφ))]
  · rw [eta, hm, hl, mul_div_cancel_left₀ _ hh.ne']

theorem pencil_signedDomain (σ : Bool) {φ η θ : ℝ} (hφ : |φ| < π / 2)
    (hη : |η| < cos φ) (hθ : θ ∈ Ioo 0 π) :
    SignedDomain σ (arcsin (η * sin θ + cos θ * sin φ)) (φ + signValue σ * sin θ) θ := by
  obtain ⟨G, _, _, _, hp, he⟩ := exists_gate_of_pencil hφ hη 0 1 one_pos
  obtain ⟨O, ⟨hO, ht⟩, _⟩ := G.existsUnique_disk_of_theta hθ
  have hs := G.signedDomain hO σ
  rwa [G.gamma_pencil hO, psi, ht, hp, he] at hs

section Test
variable (U : ℝ) (H : Bool → ℝ → ℝ → ℝ → ℝ) (σ : Bool)

def pencilExpr (φ η θ : ℝ) : ℝ :=
  let γ := arcsin (η * sin θ + cos θ * sin φ)
  let ψ := φ + signValue σ * sin θ
  (L_pi2 - θ - H σ γ ψ θ) / sin θ + U * (η * tan φ - (cos θ / sin θ) * cos φ)

theorem W_div_h (hO : G.OnCircle O) :
    G.W U H O σ / G.h = pencilExpr U H σ G.phi G.eta (G.theta O) := by
  rw [W, G.gamma_pencil hO, psi, G.crossingX_sub_center O, G.radius_eq_div_sin hO,
    G.offset_eq_mul_cot hO, cot_eq_cos_div_sin, div_eq_iff G.h_pos.ne', pencilExpr]
  ring

theorem pencil_test_iff :
    (∀ φ η θ₁ θ₂, |φ| < L_pi2 → |η| < cos φ → 0 < θ₁ → θ₁ ≤ θ₂ → θ₂ < π →
      pencilExpr U H σ φ η θ₁ ≤ pencilExpr U H σ φ η θ₂) ↔
    ∀ (G : Gate) (O O' : Disk), G.OnCircle O → G.OnCircle O' → x O.center < x O'.center →
      G.W U H O' σ ≤ G.W U H O σ := by
  constructor
  · intro hp G O O' hO hO' hlt
    rw [← div_le_div_iff_of_pos_right G.h_pos, G.W_div_h U H σ hO', G.W_div_h U H σ hO]
    exact hp _ _ _ _ G.abs_phi_lt G.abs_eta_lt (G.theta_mem hO').1
      ((G.center_lt_iff_theta_lt hO hO').mp hlt).le (G.theta_mem hO).2
  · intro hw φ η θ₁ θ₂ hφ hη h₁ hle h₂
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    obtain ⟨G, _, _, _, hp, he⟩ := exists_gate_of_pencil hφ hη 0 1 one_pos
    obtain ⟨O₁, ⟨ho₁, ht₁⟩, _⟩ := G.existsUnique_disk_of_theta ⟨h₁, hlt.trans h₂⟩
    obtain ⟨O₂, ⟨ho₂, ht₂⟩, _⟩ := G.existsUnique_disk_of_theta ⟨h₁.trans hlt, h₂⟩
    have hc := (G.center_lt_iff_theta_lt ho₂ ho₁).mpr (by rwa [ht₁, ht₂])
    have h := (div_le_div_iff_of_pos_right G.h_pos).mpr (hw G O₂ O₁ ho₂ ho₁ hc)
    rwa [G.W_div_h U H σ ho₁, G.W_div_h U H σ ho₂, hp, he, ht₁, ht₂] at h

end Test

variable {U : ℝ} (crit : SignedPotentialCriterion U)

theorem pencil_le (σ : Bool) (hO : G.OnCircle O) (hO' : G.OnCircle O')
    (hlt : x O.center < x O'.center) : G.W U crit.H O' σ ≤ G.W U crit.H O σ :=
  (pencil_test_iff U crit.H σ).mp (crit.pencil σ) G O O' hO hO' hlt

theorem antitone_W_pencilDisk (σ : Bool) :
    Antitone (fun X => G.W U crit.H (G.pencilDisk X) σ) := by
  intro X Y h
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  exact G.pencil_le crit σ (G.onCircle_pencilDisk X) (G.onCircle_pencilDisk Y)
    (by rwa [G.center_lt_iff_offset_lt, G.offset_pencilDisk, G.offset_pencilDisk])

theorem chain_pencil_le {n : ℕ} (C : DiskChain n) (j : Fin n) :
    (ofChain C j).W U crit.H (C.disk j.succ) (prefixSign C j) ≤
      (ofChain C j).W U crit.H (C.disk j.castSucc) (prefixSign C j) :=
  (ofChain C j).pencil_le crit (prefixSign C j) (ofChain_left C j) (ofChain_right C j)
    (C.centers j.castSucc_lt_succ)

end DelaunayChains.SignedCriterion.Gate
