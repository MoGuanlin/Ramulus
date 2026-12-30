import DelaunayChains.SignedCriterion.GateGeometry
import DelaunayChains.Interfaces

noncomputable section

namespace DelaunayChains.SignedCriterion
open Real Set Side Interfaces

def gamma (O : Disk) : ℝ := arcsin (y O.center / O.radius)

def signValue (σ : Bool) : ℝ := if σ then 1 else -1

@[simp] theorem abs_signValue (σ : Bool) : |signValue σ| = 1 := by
  cases σ <;> simp [signValue]

theorem abs_gamma_lt_iff (O : Disk) : |gamma O| < π / 2 ↔ |y O.center| < O.radius := by
  rw [gamma, abs_lt, neg_pi_div_two_lt_arcsin, arcsin_lt_pi_div_two, ← abs_lt,
    abs_div, abs_of_pos O.radius_pos, div_lt_one O.radius_pos]

theorem arcHalfAngle_upper (O : Disk) : O.arcHalfAngle upper = π / 2 + gamma O := by
  rw [Disk.arcHalfAngle, Side.height, neg_div, arccos_eq_pi_div_two_sub_arcsin,
    arcsin_neg, sub_neg_eq_add, gamma]

theorem arcHalfAngle_lower (O : Disk) : O.arcHalfAngle lower = π / 2 - gamma O := by
  rw [Disk.arcHalfAngle, Side.height, neg_neg, arccos_eq_pi_div_two_sub_arcsin, gamma]

theorem signedDomain_iff_positions (σ : Bool) (γ ψ θ : ℝ) :
    SignedDomain σ γ ψ θ ↔
      let φ := ψ - signValue σ * sin θ
      θ + γ - φ ∈ Ioo 0 (π + 2 * γ) ∧ θ - γ + φ ∈ Ioo 0 (π - 2 * γ) := by
  dsimp only [SignedDomain, signValue]
  rw [lt_sub_comm, abs_lt, abs_lt, mem_Ioo, mem_Ioo]
  constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> constructor <;> constructor <;> linarith

theorem signedDomain_bounds {σ : Bool} {γ ψ θ : ℝ} (hs : SignedDomain σ γ ψ θ) :
    |γ| < π / 2 ∧ |ψ - signValue σ * sin θ| < π / 2 ∧ θ ∈ Ioo 0 π := by
  dsimp only [SignedDomain] at hs
  rw [lt_sub_comm, abs_lt, abs_lt] at hs
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hs
  rw [abs_lt, signValue, abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem arcParams_mem {φ θ : ℝ} (hφ : |φ| < π / 2) (hθ : θ ∈ Ioo 0 π) :
    θ - φ - π / 2 ∈ Ioo (-π) π ∧ θ + φ - π / 2 ∈ Ioo (-π) π := by
  obtain ⟨_, _⟩ := abs_lt.mp hφ
  obtain ⟨_, _⟩ := hθ
  constructor <;> constructor <;> linarith

private theorem height_pos_iff {O : Disk} (hw : |y O.center| < O.radius)
    (s : Side) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    0 < s.height (O.arcPoint s t) ↔ |t| < O.arcHalfAngle s := by
  obtain ⟨ha, hc⟩ := O.arcHalfAngle_spec s hw
  rw [O.height_arcPoint, ← neg_lt_iff_pos_add', ← hc, mul_lt_mul_iff_right₀ O.radius_pos,
    ← cos_abs t, strictAntiOn_cos.lt_iff_gt (Ioo_subset_Icc_self ha)
      ⟨abs_nonneg t, (abs_lt.mpr ht).le⟩]

theorem signedDomain_iff_straddle {O : Disk} (hw : |y O.center| < O.radius)
    (σ : Bool) {φ θ : ℝ} (hφ : |φ| < π / 2) (hθ : θ ∈ Ioo 0 π) :
    SignedDomain σ (gamma O) (φ + signValue σ * sin θ) θ ↔
      0 < y (O.arcPoint upper (θ - φ - π / 2)) ∧
      y (O.arcPoint lower (θ + φ - π / 2)) < 0 := by
  obtain ⟨hu, hl⟩ := arcParams_mem hφ hθ
  have ha := height_pos_iff hw upper hu
  have hb := height_pos_iff hw lower hl
  rw [Side.height, arcHalfAngle_upper, abs_lt] at ha
  rw [Side.height, neg_pos, arcHalfAngle_lower, abs_lt] at hb
  rw [ha, hb, signedDomain_iff_positions]
  simp only [add_sub_cancel_right, mem_Ioo]
  constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> constructor <;> constructor <;> linarith

namespace Gate
variable (G : Gate) {O : Disk}

def theta (O : Disk) : ℝ := arccos (G.offset O / O.radius)

def delta (σ : Bool) : ℝ := signValue σ * dist G.a G.b

def psi (O : Disk) (σ : Bool) : ℝ := G.phi + signValue σ * sin (G.theta O)

theorem abs_delta (σ : Bool) : |G.delta σ| = dist G.a G.b := by
  rw [delta, abs_mul, abs_signValue, one_mul, abs_of_pos G.length_pos]

theorem sin_gamma (hO : G.OnCircle O) : sin (gamma O) = y O.center / O.radius := by
  have h : |y O.center / O.radius| < 1 := by
    rw [abs_div, abs_of_pos O.radius_pos, div_lt_one O.radius_pos]
    exact G.center_height_lt hO
  exact sin_arcsin' (Ioo_subset_Icc_self (abs_lt.mp h))

private theorem offset_ratio_mem (hO : G.OnCircle O) :
    G.offset O / O.radius ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos O.radius_pos, div_lt_one O.radius_pos,
    ← sq_lt_sq₀ (abs_nonneg _) O.radius_pos.le, sq_abs, G.radius_sq hO]
  exact lt_add_of_pos_right _ (sq_pos_of_pos G.h_pos)

theorem theta_mem (hO : G.OnCircle O) : G.theta O ∈ Ioo 0 π :=
  ⟨arccos_pos.mpr (G.offset_ratio_mem hO).2, arccos_lt_pi.mpr (G.offset_ratio_mem hO).1⟩

theorem abs_psi_sub_phi (hO : G.OnCircle O) (σ : Bool) :
    |G.psi O σ - G.phi| = sin (G.theta O) := by
  rw [psi, add_sub_cancel_left, abs_mul, abs_signValue, one_mul,
    abs_of_pos (sin_pos_of_mem_Ioo (G.theta_mem hO))]

theorem radius_mul_cos_theta (hO : G.OnCircle O) :
    O.radius * cos (G.theta O) = G.offset O := by
  obtain ⟨hl, hr⟩ := G.offset_ratio_mem hO
  rw [theta, cos_arccos hl.le hr.le, mul_div_cancel₀ _ O.radius_pos.ne']

theorem radius_mul_sin_theta (hO : G.OnCircle O) :
    O.radius * sin (G.theta O) = G.h := by
  apply (sq_eq_sq₀ (mul_pos O.radius_pos (sin_pos_of_mem_Ioo (G.theta_mem hO))).le G.h_pos.le).mp
  rw [mul_pow, sin_sq, mul_sub, mul_one, ← mul_pow, G.radius_mul_cos_theta hO,
    G.radius_sq hO, add_sub_cancel_left]

theorem psi_eq (hO : G.OnCircle O) (σ : Bool) :
    G.psi O σ = G.phi + G.delta σ / (2 * O.radius) := by
  rw [psi, delta, ← show 2 * G.h = dist G.a G.b from mul_div_cancel₀ _ two_ne_zero,
    ← G.radius_mul_sin_theta hO]
  have hr := O.radius_pos.ne'
  field_simp

theorem upper_endpoint (hO : G.OnCircle O) :
    O.arcPoint upper (G.theta O - G.phi - π / 2) = G.a := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change x O.center + O.radius * sin (G.theta O - G.phi - π / 2) = x G.a
    rw [sin_sub_pi_div_two, cos_sub, G.x_a, G.center_x O,
      ← G.radius_mul_cos_theta hO, ← G.radius_mul_sin_theta hO]
    ring
  · change y O.center + O.radius * cos (G.theta O - G.phi - π / 2) = y G.a
    rw [cos_sub_pi_div_two, sin_sub, G.y_a, G.center_y hO,
      ← G.radius_mul_cos_theta hO, ← G.radius_mul_sin_theta hO]
    ring

theorem lower_endpoint (hO : G.OnCircle O) :
    O.arcPoint lower (G.theta O + G.phi - π / 2) = G.b := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change x O.center + O.radius * sin (G.theta O + G.phi - π / 2) = x G.b
    rw [sin_sub_pi_div_two, cos_add, G.x_b, G.center_x O,
      ← G.radius_mul_cos_theta hO, ← G.radius_mul_sin_theta hO]
    ring
  · change y O.center - O.radius * cos (G.theta O + G.phi - π / 2) = y G.b
    rw [cos_sub_pi_div_two, sin_add, G.y_b, G.center_y hO,
      ← G.radius_mul_cos_theta hO, ← G.radius_mul_sin_theta hO]
    ring

theorem arcPos_upper (hO : G.OnCircle O) :
    O.arcPos upper G.a = G.theta O - G.phi - π / 2 := by
  rw [← G.upper_endpoint hO]
  exact O.arcPos_arcPoint upper (Ioo_subset_Ioc_self (arcParams_mem G.abs_phi_lt (G.theta_mem hO)).1)

theorem arcPos_lower (hO : G.OnCircle O) :
    O.arcPos lower G.b = G.theta O + G.phi - π / 2 := by
  rw [← G.lower_endpoint hO]
  exact O.arcPos_arcPoint lower (Ioo_subset_Ioc_self (arcParams_mem G.abs_phi_lt (G.theta_mem hO)).2)

theorem positions (hO : G.OnCircle O) :
    O.arcPos upper G.a + O.arcHalfAngle upper = G.theta O + gamma O - G.phi ∧
    O.arcPos lower G.b + O.arcHalfAngle lower = G.theta O - gamma O + G.phi := by
  rw [G.arcPos_upper hO, G.arcPos_lower hO, arcHalfAngle_upper, arcHalfAngle_lower]
  constructor <;> ring

theorem signedDomain (hO : G.OnCircle O) (σ : Bool) :
    SignedDomain σ (gamma O) (G.psi O σ) (G.theta O) := by
  apply (signedDomain_iff_straddle (G.center_height_lt hO) σ G.abs_phi_lt (G.theta_mem hO)).mpr
  rw [G.upper_endpoint hO, G.lower_endpoint hO]
  exact ⟨G.above, G.below⟩

end Gate
end DelaunayChains.SignedCriterion
