module

public import DelaunayDirect.LowerGP.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

variable {R : ODERootData} {K : ℕ} {h : ℝ}

theorem eventually_mul_mesh_lt (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, c * h < ε := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact (ht.const_mul c).eventually_lt_const (by simpa only [mul_zero] using hε)

namespace BlockBounds

variable (b : BlockBounds R)

def terminalXCoeff : ℝ := (1 + 10 * b.widthCoeff + b.energyCoeff) / R.U_star

def terminalRatioCoeff : ℝ := (12.6 * b.widthCoeff + 1 + b.energyCoeff) / 0.44

end BlockBounds

namespace FixedBlocks

open BlockBounds

variable (F : FixedBlocks R h K)

local notation "L" => dist F.last.path.P₀.A F.last.path.P₀.B
local notation "w" => (L / 2)
local notation "r" => F.last.path.H₀.slack L
local notation "θ" => F.last.path.θ₀
local notation "X" => F.last.path.P₀.midX
local notation "M" => F.last.path.H₀.mean
local notation "Xₐ" => F.last.path.P₀.A 0
local notation "Hₐ" => F.last.path.H₀.A
local notation "U" => R.U_star
local notation "ρ" => (R.t_star / R.s)

theorem terminalX_eq : Xₐ = X - w * sin θ := by
  rw [F.last.path.active₀.dist_eq, F.last.path.active₀.midX_eq_add, add_sub_cancel_right]

theorem terminalLabel_eq : Hₐ = M + w - r / 2 := by
  unfold Ends.mean Ends.slack
  ring

theorem terminal_error_eq :
    Hₐ - U * Xₐ = w * (1 - R.f R.q + U * sin θ) - r / 2 + energy R M X L R.q := by
  rw [F.terminalLabel_eq, F.terminalX_eq, energy]
  ring

theorem eventually_last_angle_mem (R : ODERootData) (hK : 0 < K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ F : FixedBlocks R h K,
      F.last.path.θ₀ ∈ Ioo (-R.D) R.p := by
  have hg := lt_min (sub_pos.mpr R.phase_order.1) (sub_pos.mpr R.phase_order.2.1)
  filter_upwards [eventually_mul_mesh_lt (stage R K).angleCoeff hg] with h hh F
  obtain ⟨hl, hu⟩ := lt_min_iff.mp hh
  obtain ⟨ha, hb⟩ := abs_le.mp (F.abs_angle_sub_q_le hK)
  exact ⟨by linarith only [hl, ha], by linarith only [hu, hb]⟩

theorem midX_le_terminalX (hθ : θ ∈ Icc (-π) 0) : X ≤ Xₐ := by
  rw [F.terminalX_eq]
  exact (le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg dist_nonneg zero_le_two) (sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 hθ.1))

theorem midX_lower (C : DirectLowerNumericCert R) (hK : 2 ≤ K) :
    R.D * (1 - 10 * 0.046 ^ 2) / 1.6 - (stage R K).terminalXCoeff * h < X := by
  obtain ⟨hE, hw, hm⟩ := F.finite_bounds (two_pos.trans_le hK)
  have hf := mul_le_mul_of_nonneg_left (abs_le.mp C.abs_f_q_lt.le).1
    (show 0 ≤ w from div_nonneg dist_nonneg zero_le_two)
  obtain ⟨ht, ht'⟩ := R.lower_controls.2.2.2.2
  have hp : ρ ^ K ≤ 0.046 ^ 2 :=
    (pow_le_pow_of_le_one ht.le (ht'.trans (by norm_num)).le hK).trans
      (pow_le_pow_left₀ ht.le ht'.le 2)
  have hd := mul_le_mul_of_nonneg_left hp R.D_mem.1.le
  have hc : 0 ≤ R.D * (1 - 10 * 0.046 ^ 2) := mul_nonneg R.D_mem.1.le (by norm_num)
  refine lt_of_le_of_lt (sub_le_sub
    (div_le_div_of_nonneg_left hc R.price_pos R.price_bounds.2.le) le_rfl) ?_
  rw [terminalXCoeff, div_mul_eq_mul_div, div_sub_div_same, div_lt_iff₀' R.price_pos]
  linarith only [hd, hf, hw, hm, le_of_abs_le hE]

theorem eventually_terminalX (C : DirectLowerNumericCert R) (hK : 2 ≤ K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ F : FixedBlocks R h K,
      F.last.path.P₀.midX ≤ F.last.path.P₀.A 0 ∧ 0.44 < F.last.path.P₀.A 0 := by
  have hg : 0 < R.D * (1 - 10 * 0.046 ^ 2) / 1.6 - 0.44 := by
    rw [sub_pos, lt_div_iff₀ (by norm_num : (0 : ℝ) < 1.6)]
    linarith only [R.D_bracket.1]
  filter_upwards [eventually_last_angle_mem R (two_pos.trans_le hK),
    eventually_mul_mesh_lt (stage R K).terminalXCoeff hg] with h ha hh F
  have hm := F.midX_le_terminalX
    ⟨by linarith only [(ha F).1, R.D_mem.2, two_le_pi], (ha F).2.le.trans R.phase_order.2.2.2.le⟩
  exact ⟨hm, (lt_sub_comm.mp hh).trans ((F.midX_lower C hK).trans_le hm)⟩

theorem terminal_separation (hx : 0.44 < Xₐ) :
    dist F.rightTerminal.point F.leftTerminal.point = 2 * Xₐ ∧
      0.88 < dist F.rightTerminal.point F.leftTerminal.point := by
  rw [F.terminal_dist, abs_of_pos (lt_trans (by norm_num) hx)]
  exact ⟨rfl, by linarith only [hx]⟩

private theorem abs_terminal_factor_le (C : DirectLowerNumericCert R) (a : ℝ) :
    |1 - R.f R.q + U * sin a| ≤ 12.6 := by
  have hs : |U * sin a| ≤ 1.6 := by
    rw [abs_mul, abs_of_pos R.price_pos]
    exact (mul_le_of_le_one_right R.price_pos.le (abs_sin_le_one a)).trans R.price_bounds.2.le
  have hf := abs_sub 1 (R.f R.q)
  rw [abs_one] at hf
  exact (abs_add_le _ _).trans (by linarith only [hf, C.abs_f_q_lt, hs])

theorem abs_terminal_error_le (C : DirectLowerNumericCert R) (hK : 0 < K) :
    |Hₐ - U * Xₐ| ≤ w * 12.6 + h + (stage R K).energyCoeff * h := by
  have hw : 0 ≤ w := div_nonneg dist_nonneg zero_le_two
  have ht : |w * (1 - R.f R.q + U * sin θ)| ≤ w * 12.6 := by
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (abs_terminal_factor_le C θ) hw
  have hr : |r / 2| ≤ h := by
    rw [abs_of_nonneg (div_nonneg F.slack_mem.1 zero_le_two)]
    linarith only [F.slack_mem.2]
  rw [F.terminal_error_eq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht hr))
    (F.finite_bounds hK).1)

theorem abs_terminalRatio_sub_le (C : DirectLowerNumericCert R) (hK : 0 < K)
    (hx : 0.44 < Xₐ) :
    |F.terminalRatio - U| ≤ 12.6 * R.D / 0.44 * ρ ^ K + (stage R K).terminalRatioCoeff * h := by
  have hx₀ : 0 < Xₐ := lt_trans (by norm_num) hx
  have hc : (0 : ℝ) < 0.44 := by norm_num
  rw [F.terminalRatio_eq hx₀, div_sub' hx₀.ne', mul_comm Xₐ, abs_div, abs_of_pos hx₀]
  calc
    _ ≤ |Hₐ - U * Xₐ| / 0.44 := div_le_div_of_nonneg_left (abs_nonneg _) hc hx.le
    _ ≤ ((R.D * ρ ^ K + (stage R K).widthCoeff * h) * 12.6 + h +
          (stage R K).energyCoeff * h) / 0.44 := by
      apply div_le_div_of_nonneg_right _ hc.le
      exact (F.abs_terminal_error_le C hK).trans (by linarith only [(F.finite_bounds hK).2.1])
    _ = _ := by unfold terminalRatioCoeff; ring

theorem eventually_terminal_bounds (C : DirectLowerNumericCert R) (he : Even K) (hK : 2 ≤ K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ F : FixedBlocks R h K,
      ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B) ∧
      F.last.precedingAngle < F.closingAngle ∧
      F.last.path.P₀.midX ≤ F.last.path.P₀.A 0 ∧ 0.44 < F.last.path.P₀.A 0 ∧
      dist F.rightTerminal.point F.leftTerminal.point = 2 * F.last.path.P₀.A 0 ∧
      0.88 < dist F.rightTerminal.point F.leftTerminal.point ∧
      |F.terminalRatio - U| ≤ 12.6 * R.D / 0.44 * ρ ^ K + (stage R K).terminalRatioCoeff * h := by
  filter_upwards [eventually_closing_angle C he hK zero_lt_one,
    eventually_terminalX C hK] with h hf ht
  obtain ⟨F, _, V, _, hr⟩ := hf
  obtain ⟨hm, hx⟩ := ht F
  obtain ⟨hd, hd'⟩ := F.terminal_separation hx
  exact ⟨F, V, hr, hm, hx, hd, hd', F.abs_terminalRatio_sub_le C (two_pos.trans_le hK) hx⟩

end FixedBlocks

end DelaunayDirect.LowerGP
