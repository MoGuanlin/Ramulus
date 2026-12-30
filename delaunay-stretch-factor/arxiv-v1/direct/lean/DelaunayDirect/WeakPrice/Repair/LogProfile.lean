module

public import DelaunayDirect.WeakPrice.Repair.TransitionTests
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped ContDiff

variable {Y r τ : ℝ}

theorem continuous_y : Continuous y := continuous_const.sub continuous_id.abs

theorem y_mem (hr : |r| ≤ 1) : y r ∈ Icc (0 : ℝ) 1 := ⟨y_nonneg hr, y_le_one r⟩

theorem y_le_sign_gap (hτ : IsSign τ) (r : ℝ) : y r ≤ 1 - τ * r := by
  apply sub_le_sub_left
  exact (le_abs_self _).trans_eq (by rw [abs_mul, hτ.abs_eq_one, one_mul])

namespace Level

variable (l : Level)

def ψ (Y : ℝ) : ℝ := Y * (1 + log (1 / max Y l.ζ₀))

theorem ψ_of_le_ζ₀ (h : Y ≤ l.ζ₀) : l.ψ Y = Y * l.L := by
  rw [ψ, max_eq_right h, L]

theorem ψ_of_ζ₀_le (h : l.ζ₀ ≤ Y) : l.ψ Y = Y * (1 + log (1 / Y)) := by
  rw [ψ, max_eq_left h]

theorem ψ_zero : l.ψ 0 = 0 := by rw [ψ, zero_mul]

theorem ψ_nonneg (hY : Y ∈ Icc (0 : ℝ) 1) : 0 ≤ l.ψ Y := by
  have hp := l.ζ₀_pos.trans_le (le_max_right Y _)
  have hm := max_le hY.2 (l.ζ₀_lt_ζ₁.trans l.ζ₁_lt_one).le
  exact mul_nonneg hY.1 (add_nonneg zero_le_one (log_nonneg (one_le_one_div hp hm)))

theorem ψ_le_L_mul (hY : 0 ≤ Y) : l.ψ Y ≤ l.L * Y := by
  rw [ψ, mul_comm l.L]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (log_le_log
    (one_div_pos.mpr (l.ζ₀_pos.trans_le (le_max_right Y _)))
    (one_div_le_one_div_of_le l.ζ₀_pos (le_max_right _ _))) _) hY

theorem ψ_le_one (hY : 0 ≤ Y) : l.ψ Y ≤ 1 := by
  have hp := l.ζ₀_pos.trans_le (le_max_right Y _)
  calc
    l.ψ Y ≤ Y * (1 / max Y l.ζ₀) := mul_le_mul_of_nonneg_left
      (by linarith only [log_le_sub_one_of_pos (one_div_pos.mpr hp)]) hY
    _ ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one hp]; exact le_max_left _ _

end Level

inductive ProfilePiece (l : Level)
  | logarithmic (σ : SideSign)
  | linear (σ : SideSign)
  deriving Fintype

namespace ProfilePiece

variable {l : Level} {σ : SideSign}

def region : ProfilePiece l → Set ℝ
  | logarithmic σ => {r | |r| ≤ 1 ∧ σ.val * r = |r| ∧ l.ζ₀ ≤ y r}
  | linear σ => {r | |r| ≤ 1 ∧ σ.val * r = |r| ∧ y r ≤ l.ζ₀}

def formula : ProfilePiece l → ℝ → ℝ
  | logarithmic σ => fun r => (1 - σ.val * r) * (1 - log (1 - σ.val * r))
  | linear σ => fun r => (1 - σ.val * r) * l.L

theorem abs_le_one (p : ProfilePiece l) (hp : r ∈ p.region) : |r| ≤ 1 := by
  cases p <;> exact hp.1

theorem isClosed_region (p : ProfilePiece l) : IsClosed p.region := by
  have hc : IsClosed {r : ℝ | |r| ≤ 1} := isClosed_le continuous_id.abs continuous_const
  have hs (σ : SideSign) : IsClosed {r : ℝ | σ.val * r = |r|} :=
    isClosed_eq (continuous_const.mul continuous_id) continuous_id.abs
  cases p with
  | logarithmic σ => exact hc.inter ((hs σ).inter (isClosed_le continuous_const continuous_y))
  | linear σ => exact hc.inter ((hs σ).inter (isClosed_le continuous_y continuous_const))

theorem exists_mem_region (l : Level) (hr : |r| ≤ 1) : ∃ p : ProfilePiece l, r ∈ p.region := by
  obtain ⟨σ, hσ, hs⟩ := exists_sign_mul_nonneg r
  have he : σ * r = |r| := by rw [← abs_of_nonneg hs, abs_mul, hσ.abs_eq_one, one_mul]
  rcases le_total l.ζ₀ (y r) with h | h
  · exact ⟨logarithmic ⟨σ, hσ⟩, hr, he, h⟩
  · exact ⟨linear ⟨σ, hσ⟩, hr, he, h⟩

theorem eqOn_formula (p : ProfilePiece l) :
    EqOn (fun r => l.ψ (y r)) p.formula p.region := by
  intro r hp
  change l.ψ (y r) = p.formula r
  cases p with
  | logarithmic σ =>
    rw [l.ψ_of_ζ₀_le hp.2.2, y_eq_of_sign hp.2.1, one_div, log_inv, ← sub_eq_add_neg, formula]
  | linear σ => rw [l.ψ_of_le_ζ₀ hp.2.2, y_eq_of_sign hp.2.1, formula]

theorem formula_mem (p : ProfilePiece l) (hp : r ∈ p.region) :
    p.formula r ∈ Icc (0 : ℝ) 1 := by
  have hy := y_mem (p.abs_le_one hp)
  rw [← p.eqOn_formula hp]
  exact ⟨l.ψ_nonneg hy, l.ψ_le_one hy.1⟩

theorem formula_le_L_mul_sign_gap (p : ProfilePiece l) (hp : r ∈ p.region) (hτ : IsSign τ) :
    p.formula r ≤ l.L * (1 - τ * r) := by
  rw [← p.eqOn_formula hp]
  exact (l.ψ_le_L_mul (y_nonneg (p.abs_le_one hp))).trans
    (mul_le_mul_of_nonneg_left (y_le_sign_gap hτ r) (zero_le_one.trans l.one_le_L))

private theorem affine_pos (hp : r ∈ (logarithmic (l := l) σ).region) : 0 < 1 - σ.val * r :=
  (l.ζ₀_pos.trans_le hp.2.2).trans_eq (y_eq_of_sign hp.2.1)

theorem contDiffAt_formula (p : ProfilePiece l) (hp : r ∈ p.region) :
    ContDiffAt ℝ ∞ p.formula r := by
  cases p with
  | logarithmic σ =>
    have hd : ContDiffAt ℝ ∞ (fun t : ℝ => 1 - σ.val * t) r := by fun_prop
    exact hd.mul (contDiffAt_const.sub (hd.log (affine_pos hp).ne'))
  | linear σ => simp only [formula]; fun_prop

theorem hasDerivAt_formula (p : ProfilePiece l) (hp : r ∈ p.region) :
    HasDerivAt p.formula (deriv p.formula r) r :=
  ((p.contDiffAt_formula hp).differentiableAt (by simp)).hasDerivAt

theorem hasDerivAt_logarithmic (hp : r ∈ (logarithmic (l := l) σ).region) :
    HasDerivAt (logarithmic (l := l) σ).formula (-σ.val * log (1 / y r)) r := by
  have ha := (hasDerivAt_const_mul (x := r) σ.val).const_sub 1
  have hn := (affine_pos hp).ne'
  refine (ha.mul ((ha.log hn).const_sub 1)).congr_deriv ?_
  rw [y_eq_of_sign hp.2.1, one_div, log_inv, neg_div, neg_neg, mul_div_cancel₀ _ hn]
  ring

theorem hasDerivAt_linear (l : Level) (σ : SideSign) (r : ℝ) :
    HasDerivAt (linear (l := l) σ).formula (-σ.val * l.L) r :=
  ((hasDerivAt_const_mul σ.val).const_sub 1).mul_const l.L

theorem abs_deriv_formula_le (p : ProfilePiece l) (hp : r ∈ p.region) :
    |deriv p.formula r| ≤ l.L := by
  cases p with
  | logarithmic σ =>
    have hy := l.ζ₀_pos.trans_le hp.2.2
    have hn := log_nonneg (one_le_one_div hy (y_le_one r))
    rw [(hasDerivAt_logarithmic hp).deriv, σ.property.abs_neg_mul, abs_of_nonneg hn]
    exact (log_le_log (one_div_pos.mpr hy) (one_div_le_one_div_of_le l.ζ₀_pos hp.2.2)).trans
      (le_add_of_nonneg_left zero_le_one)
  | linear σ =>
    rw [(hasDerivAt_linear l σ r).deriv, σ.property.abs_neg_mul,
      abs_of_nonneg (zero_le_one.trans l.one_le_L)]

def J (p : ProfilePiece l) (τ r : ℝ) : ℝ := p.formula r - (r - τ) * deriv p.formula r

theorem J_logarithmic (hp : r ∈ (logarithmic (l := l) σ).region) (τ : ℝ) :
    (logarithmic (l := l) σ).J τ r = y r + (1 - σ.val * τ) * log (1 / y r) := by
  have he : l.ψ (y r) = (logarithmic (l := l) σ).formula r := eqOn_formula _ hp
  rw [J, ← he, l.ψ_of_ζ₀_le hp.2.2, (hasDerivAt_logarithmic hp).deriv, y_eq_of_sign hp.2.1]
  ring

theorem J_linear (l : Level) (σ : SideSign) (τ r : ℝ) :
    (linear (l := l) σ).J τ r = (1 - σ.val * τ) * l.L := by
  rw [J, (hasDerivAt_linear l σ r).deriv, formula]
  ring

theorem J_logarithmic_near (hp : r ∈ (logarithmic (l := l) σ).region) :
    (logarithmic (l := l) σ).J σ.val r = y r := by
  rw [J_logarithmic hp, σ.property.mul_self, sub_self, zero_mul, add_zero]

theorem le_J_logarithmic_far (hp : r ∈ (logarithmic (l := l) σ).region) :
    2 - y r ≤ (logarithmic (l := l) σ).J (-σ.val) r := by
  have hy := l.ζ₀_pos.trans_le hp.2.2
  have hlog : 1 - y r ≤ log (1 / y r) := by
    simpa only [one_div, inv_inv] using one_sub_inv_le_log_of_pos (inv_pos.mpr hy)
  rw [J_logarithmic hp, mul_neg, σ.property.mul_self]
  linarith only [hlog]

theorem J_linear_near (l : Level) (σ : SideSign) (r : ℝ) :
    (linear (l := l) σ).J σ.val r = 0 := by
  rw [J_linear, σ.property.mul_self, sub_self, zero_mul]

theorem J_linear_far (l : Level) (σ : SideSign) (r : ℝ) :
    (linear (l := l) σ).J (-σ.val) r = 2 * l.L := by
  rw [J_linear, mul_neg, σ.property.mul_self, sub_neg_eq_add, one_add_one_eq_two]

theorem sign_gap_le_J (p : ProfilePiece l) (hp : r ∈ p.region) (hτ : IsSign τ)
    (hne : p ≠ linear ⟨τ, hτ⟩) : 1 - τ * r ≤ p.J τ r := by
  cases p with
  | logarithmic σ =>
    rcases hτ.eq_or_eq_neg σ.property with rfl | rfl
    · rw [J_logarithmic_near hp, y_eq_of_sign hp.2.1]
    · refine le_trans ?_ (le_J_logarithmic_far hp)
      rw [y_eq_of_sign hp.2.1]
      exact le_of_eq (by ring)
  | linear σ =>
    rcases hτ.eq_or_eq_neg σ.property with rfl | rfl
    · exact (hne rfl).elim
    · rw [J_linear_far, neg_mul, hp.2.1]
      linarith only [l.one_le_L, hp.1]

theorem J_nonneg (p : ProfilePiece l) (hp : r ∈ p.region) (hτ : IsSign τ) : 0 ≤ p.J τ r := by
  by_cases he : p = linear ⟨τ, hτ⟩
  · rw [he]
    exact (J_linear_near l ⟨τ, hτ⟩ r).ge
  · exact (sign_gap_nonneg hτ (p.abs_le_one hp)).trans (p.sign_gap_le_J hp hτ he)

end ProfilePiece

end DelaunayDirect.WeakPrice.Repair
