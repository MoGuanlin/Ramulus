module

public import DelaunayDirect.WeakPrice.Repair.LogProfile
import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped ContDiff

variable {l : Level} {R : Rounding l} {F : Nodal l} {X : Triple}
variable {V A k r σ τ : ℝ}

def correctedH (F : Nodal l) (V : ℝ) : Reading := fun A k r =>
  transitionF F V A k r + 10 * l.s * cos A * l.ψ (y r)

theorem correctedH_endpoint (F : Nodal l) (V A k : ℝ) (hσ : IsSign σ) :
    correctedH F V A k σ = σ * k := by
  rw [correctedH, transitionF_endpoint F V A k hσ, y, hσ.abs_eq_one, sub_self,
    l.ψ_zero, mul_zero, add_zero]

theorem correctedH_pi_div_two (F : Nodal l) (V k r : ℝ) :
    correctedH F V (π / 2) k r = transitionF F V (π / 2) k r := by
  rw [correctedH, cos_pi_div_two, mul_zero, zero_mul, add_zero]

theorem Feasible.correctedH_reverse (hF : Feasible R F V) (ha : A ∈ Icc l.aₛ (π / 2))
    (k r : ℝ) : correctedH F V A (-k) (-r) = correctedH F V A k r := by
  rw [correctedH, correctedH, hF.transitionF_reverse ha, y, y, abs_neg]

theorem Feasible.correctedH_odd (hF : Feasible R F V) (k r : ℝ) :
    correctedH F V (π / 2) (-k) r = -correctedH F V (π / 2) k r := by
  rw [correctedH_pi_div_two, correctedH_pi_div_two, hF.transitionF_odd]

private theorem abs_ten_mul_s_cos_le (l : Level) (A : ℝ) : |10 * l.s * cos A| ≤ 10 * l.s := by
  have hs : 0 ≤ 10 * l.s := mul_nonneg (by norm_num) l.s_pos.le
  rw [abs_mul, abs_of_nonneg hs]
  exact mul_le_of_le_one_right hs (abs_cos_le_one A)

theorem Level.s_mul_T (l : Level) : l.s * l.T = l.ε ^ 2 := by
  rw [s, T, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero 3 l.ε_pos.ne'), ← pow_add]

theorem Level.ten_mul_s_L_le_quarter (l : Level) : 10 * l.s * l.L ≤ l.ε / 4 := by
  calc
    _ ≤ 10 * l.s * l.T :=
      mul_le_mul_of_nonneg_left l.L_lt_T.le (mul_nonneg (by norm_num) l.s_pos.le)
    _ = 10 * l.ε ^ 2 := by rw [mul_assoc, l.s_mul_T]
    _ ≤ l.ε / 4 := by
      have hε : l.ε ≤ 1 / 40 := l.ε_le.trans (by norm_num)
      linarith only [mul_le_mul_of_nonneg_left hε l.ε_pos.le]

structure CorrectionPiece (l : Level) where
  transition : TransitionPiece l
  profile : ProfilePiece l
  deriving Fintype

namespace CorrectionPiece

def region (p : CorrectionPiece l) : Set Triple :=
  p.transition.region ∩ (fun X : Triple => X.2.2) ⁻¹' p.profile.region

def formula (p : CorrectionPiece l) (F : Nodal l) (V : ℝ) : Reading := fun A k r =>
  p.transition.formula F V A k r + 10 * l.s * cos A * p.profile.formula r

theorem region_subset (p : CorrectionPiece l) : p.region ⊆ l.transitionBox :=
  fun _ h => p.transition.region_subset h.1

theorem isClosed_region (p : CorrectionPiece l) : IsClosed p.region :=
  p.transition.isClosed_region.inter
    (p.profile.isClosed_region.preimage (continuous_snd.comp continuous_snd))

theorem exists_mem_region (hX : X ∈ l.transitionBox) : ∃ p : CorrectionPiece l, X ∈ p.region := by
  obtain ⟨t, ht⟩ := TransitionPiece.exists_mem_region hX
  obtain ⟨q, hq⟩ := ProfilePiece.exists_mem_region l (abs_le.mpr hX.2.2)
  exact ⟨⟨t, q⟩, ht, hq⟩

theorem eqOn_formula (p : CorrectionPiece l) (F : Nodal l) (V : ℝ) :
    EqOn (onTriple (correctedH F V)) (onTriple (p.formula F V)) p.region := by
  intro X hp
  exact congrArg₂ (· + ·) (p.transition.eqOn_formula F V hp.1)
    (congrArg (10 * l.s * cos X.1 * ·) (p.profile.eqOn_formula hp.2))

theorem contDiffAt_formula (p : CorrectionPiece l) (F : Nodal l) (V : ℝ) (hp : X ∈ p.region) :
    ContDiffAt ℝ ∞ (onTriple (p.formula F V)) X := by
  have hc : ContDiffAt ℝ ∞ (fun X : Triple => 10 * l.s * cos X.1) X := by fun_prop
  have hr : ContDiffAt ℝ ∞ (fun X : Triple => X.2.2) X := by fun_prop
  exact (p.transition.contDiffAt_formula F V hp.1).add
    (hc.mul ((p.profile.contDiffAt_formula hp.2).comp X hr))

theorem hasJet_correction (p : CorrectionPiece l) (F : Nodal l) (V : ℝ)
    (hp : (A, k, r) ∈ p.region) :
    let J := jet (p.transition.formula F V) A k r
    HasJet (p.formula F V) A k r
      ⟨J.val + 10 * l.s * cos A * p.profile.formula r,
       J.d₁ - 10 * l.s * sin A * p.profile.formula r, J.d₂,
       J.d₃ + 10 * l.s * cos A * deriv p.profile.formula r⟩ := by
  have ht := p.transition.hasJet_formula F V hp.1
  have hc := ((hasDerivAt_cos A).const_mul (10 * l.s)).mul_const (p.profile.formula r)
  refine ⟨rfl, (ht.first.add hc).congr_deriv ?_, ht.second.add_const _,
    ht.third.add ((p.profile.hasDerivAt_formula hp.2).const_mul (10 * l.s * cos A))⟩
  dsimp only
  ring

theorem hasJet_formula (p : CorrectionPiece l) (F : Nodal l) (V : ℝ)
    (hp : (A, k, r) ∈ p.region) :
    HasJet (p.formula F V) A k r (jet (p.formula F V) A k r) :=
  hasJet_of_contDiffAt (p.contDiffAt_formula F V hp)

theorem formula_bounds (p : CorrectionPiece l) (hF : Feasible R F V)
    (hp : (A, k, r) ∈ p.region) :
    let J := jet (p.formula F V) A k r
    |J.d₂| ≤ 1 ∧ J.d₁ ≤ 0 ∧ |J.d₁| ≤ l.B + 2 + 22 * l.μ / l.s + 10 * l.s := by
  obtain ⟨hk, ha, hB⟩ := p.transition.formula_bounds hF hp.1
  have hs : 0 ≤ 10 * l.s := mul_nonneg (by norm_num) l.s_pos.le
  have hx := l.s_pos.le.trans (l.s_le_sin (p.region_subset hp).1)
  have hψ := p.profile.formula_mem hp.2
  have h₀ := mul_nonneg (mul_nonneg hs hx) hψ.1
  have h₁ := (mul_le_of_le_one_right (mul_nonneg hs hx) hψ.2).trans
    (mul_le_of_le_one_right hs (sin_le_one A))
  rw [(p.hasJet_correction F V hp).jet_eq]
  exact ⟨hk, sub_nonpos.mpr (ha.trans h₀),
    (abs_sub ..).trans (add_le_add hB ((abs_of_nonneg h₀).trans_le h₁))⟩

theorem abs_d₃_sub_le (p : CorrectionPiece l) (F : Nodal l) (V : ℝ)
    (hp : (A, k, r) ∈ p.region) :
    |(jet (p.formula F V) A k r).d₃ - (jet (p.transition.formula F V) A k r).d₃| ≤
      10 * l.s * l.L := by
  rw [(p.hasJet_correction F V hp).jet_eq]
  dsimp only
  rw [add_sub_cancel_left, abs_mul]
  exact mul_le_mul (abs_ten_mul_s_cos_le l A) (p.profile.abs_deriv_formula_le hp.2)
    (abs_nonneg _) (mul_nonneg (by norm_num) l.s_pos.le)

theorem abs_d₃_sub_le_quarter (p : CorrectionPiece l) (F : Nodal l) (V : ℝ)
    (hp : (A, k, r) ∈ p.region) :
    |(jet (p.formula F V) A k r).d₃ - (jet (p.transition.formula F V) A k r).d₃| ≤ l.ε / 4 :=
  (p.abs_d₃_sub_le F V hp).trans l.ten_mul_s_L_le_quarter

theorem formula_sqrt (p : CorrectionPiece l) (hF : Feasible R F V)
    (hp : (A, k, r) ∈ p.region) :
    let v₀ := (jet (p.transition.formula F V) A k r).d₃
    let v := (jet (p.formula F V) A k r).d₃
    |v| ≤ V + 3 * l.ε ∧
      √((V + 2 * l.ε) ^ 2 - v₀ ^ 2) + l.ε / 2 ≤ √((V + 3 * l.ε) ^ 2 - v ^ 2) :=
  sqrt_sub_sq_perturb_of_abs_le (p.transition.formula_tests hF hp.1).2.2.1
    ((p.abs_d₃_sub_le_quarter F V hp).trans (by linarith only [l.ε_pos])) (le_of_eq (by ring))

theorem N_sub (p : CorrectionPiece l) (F : Nodal l) (V τ : ℝ)
    (hp : (A, k, r) ∈ p.region) :
    N τ (sin A) (cos A) k r (jet (p.formula F V) A k r) -
      N τ (sin A) (cos A) k r (jet (p.transition.formula F V) A k r) =
      10 * l.s * (-(cos A ^ 2 * p.profile.J τ r) + sin A ^ 2 * p.profile.formula r) := by
  rw [(p.hasJet_correction F V hp).jet_eq]
  simp only [N, ProfilePiece.J]
  ring

theorem N_sub_le (p : CorrectionPiece l) (F : Nodal l) (V : ℝ)
    (hp : (A, k, r) ∈ p.region) (hτ : IsSign τ) :
    N τ (sin A) (cos A) k r (jet (p.formula F V) A k r) -
      N τ (sin A) (cos A) k r (jet (p.transition.formula F V) A k r) ≤
      sin A * (1 - τ * r) * (l.ε / 4) := by
  have hs : 0 ≤ 10 * l.s := mul_nonneg (by norm_num) l.s_pos.le
  have hx := l.s_pos.le.trans (l.s_le_sin (p.region_subset hp).1)
  have hg := sign_gap_nonneg hτ (p.profile.abs_le_one hp.2)
  have hJ := mul_nonneg (sq_nonneg (cos A)) (p.profile.J_nonneg hp.2 hτ)
  rw [p.N_sub F V τ hp]
  calc
    _ ≤ 10 * l.s * (sin A ^ 2 * p.profile.formula r) :=
      mul_le_mul_of_nonneg_left (add_le_of_nonpos_left (neg_nonpos.mpr hJ)) hs
    _ ≤ 10 * l.s * (sin A * (l.L * (1 - τ * r))) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_of_le_one_right hx (sin_le_one A))
        (p.profile.formula_le_L_mul_sign_gap hp.2 hτ) (p.profile.formula_mem hp.2).1 hx) hs
    _ = sin A * (1 - τ * r) * (10 * l.s * l.L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left l.ten_mul_s_L_le_quarter (mul_nonneg hx hg)

theorem formula_tests (p : CorrectionPiece l) (hF : Feasible R F V)
    (hp : (A, k, r) ∈ p.region) :
    CenteredTests (V + 3 * l.ε) (sin A) (cos A) k r (jet (p.formula F V) A k r) := by
  have hx := l.s_pos.le.trans (l.s_le_sin (p.region_subset hp).1)
  have hr := p.profile.abs_le_one hp.2
  have ht := p.transition.formula_tests hF hp.1
  obtain ⟨hk, ha, _⟩ := p.formula_bounds hF hp
  obtain ⟨hv, hs⟩ := p.formula_sqrt hF hp
  rw [centeredTests_iff_signedTest] at ht ⊢
  refine ⟨hk, ha, hv, fun τ hτ => signedTest_nonpos_of_sqrt_add_le hτ hx hr hs ?_⟩
  refine (add_le_of_nonpos_left (ht.2.2.2 τ hτ)).trans ((p.N_sub_le F V hp hτ).trans ?_)
  exact mul_le_mul_of_nonneg_left (by linarith only [l.ε_pos])
    (mul_nonneg hx (sign_gap_nonneg hτ hr))

end CorrectionPiece

end DelaunayDirect.WeakPrice.Repair
