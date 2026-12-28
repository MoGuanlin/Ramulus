module

public import DelaunayDirect.WeakPrice.Repair.LogCorrection
import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped ContDiff

variable {l : Level} {R : Rounding l} {F : Nodal l} {J : Jet} {X : Triple}
variable {V A k r σ τ : ℝ}

def Z (τ C k r : ℝ) (J : Jet) : ℝ :=
  1 - τ * J.d₂ - C * (J.val - k * J.d₂ - (r - τ) * J.d₃)

theorem N_eq_Z_sub (τ X C k r : ℝ) (J : Jet) :
    N τ X C k r J = Z τ C k r J - X * J.d₁ := by
  unfold N Z
  ring

theorem CenteredTests.Z_le {P X C : ℝ} (h : CenteredTests P X C k r J)
    (hx : 0 ≤ X) (hr : |r| ≤ 1) (hτ : IsSign τ) :
    Z τ C k r J ≤ X * (1 - τ * r) * P := by
  have hs : √(P ^ 2 - J.d₃ ^ 2) ≤ P :=
    sqrt_le_iff.mpr ⟨(abs_nonneg _).trans h.2.2.1, sub_le_self _ (sq_nonneg _)⟩
  calc
    _ ≤ N τ X C k r J := by
      rw [N_eq_Z_sub]
      exact (le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hx h.2.1)
    _ ≤ _ := (h.2.2.2 τ hτ).trans (mul_le_mul_of_nonneg_left hs
      (mul_nonneg hx (sign_gap_nonneg hτ hr)))

theorem Level.cos_aₛ (l : Level) : cos l.aₛ = c l.s := by
  rw [(l.truncated_angle_coefficients (left_mem_Icc.mpr l.aₛ_lt_pi_div_two.le)).2, l.w_aₛ]

theorem Level.c_s_pos (l : Level) : 0 < c l.s := by
  rw [← l.cos_aₛ]
  exact cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos pi_div_two_pos).trans l.aₛ_pos, l.aₛ_lt_pi_div_two⟩

theorem Level.four_lt_ten_mul_c_s_sq (l : Level) : 4 < 10 * c l.s ^ 2 := by
  have hx : x l.s ≤ 1 / 2 := by
    refine l.x_s_le_two_mul_s.trans (l.two_mul_s_lt_S.le.trans ?_)
    rw [S]
    linarith only [l.ε_lt_half]
  have hsq := sq_le_sq' (by linarith only [l.s_pos, l.s_le_x_s]) hx
  linarith only [hsq, x_sq_add_c_sq l.s]

theorem Level.trace_cost_le (l : Level) (hV : V ∈ Icc (3/2) (8/5)) :
    x l.s * (V + 2 * l.ε) ≤ 10 * l.s * c l.s ^ 2 := by
  calc
    _ ≤ x l.s * 2 := mul_le_mul_of_nonneg_left ((l.V₂_lt_V₃ V).trans (l.V₃_lt_two hV)).le
      (l.s_pos.le.trans l.s_le_x_s)
    _ ≤ _ := by
      linarith only [l.x_s_le_two_mul_s, mul_lt_mul_of_pos_left l.four_lt_ten_mul_c_s_sq l.s_pos]

theorem TransitionPiece.Z_trace_le (p : TransitionPiece l) (hF : Feasible R F V)
    (hp : (l.aₛ, k, r) ∈ p.region) (hτ : IsSign τ) :
    Z τ (c l.s) k r (jet (p.formula F V) l.aₛ k r) ≤ x l.s * (1 - τ * r) * (V + 2 * l.ε) := by
  have ht := p.formula_tests hF hp
  rw [l.sin_aₛ, l.cos_aₛ] at ht
  exact ht.Z_le (l.s_pos.le.trans l.s_le_x_s) (abs_le.mpr (p.region_subset hp).2.2) hτ

theorem CorrectionPiece.Z_correction (p : CorrectionPiece l) (F : Nodal l) (V τ : ℝ)
    (hp : (A, k, r) ∈ p.region) :
    Z τ (cos A) k r (jet (p.formula F V) A k r) =
      Z τ (cos A) k r (jet (p.transition.formula F V) A k r) -
        10 * l.s * cos A ^ 2 * p.profile.J τ r := by
  rw [(p.hasJet_correction F V hp).jet_eq]
  simp only [Z, ProfilePiece.J]
  ring

theorem TransitionPiece.eq_endpoint_of_linear (p : TransitionPiece l) {σ : SideSign}
    (hp : (A, k, r) ∈ p.region) (hq : r ∈ (ProfilePiece.linear (l := l) σ).region) :
    p = endpoint σ := by
  have hz : l.ζ A r < l.ζ₀ := calc
    _ ≤ l.S * y r := l.ζ_le_S_mul_y A hq.1
    _ ≤ l.S * l.ζ₀ := mul_le_mul_of_nonneg_left hq.2.2 l.S_pos.le
    _ < _ := mul_lt_of_lt_one_left l.ζ₀_pos l.S_lt_one
  cases p with
  | endpoint σ' =>
    obtain ⟨hX, _, hs⟩ := mem_endpoint_iff.mp hp
    have hn := l.ne_zero_of_ζ_le_ζ₁ hX.1 (hz.trans l.ζ₀_lt_ζ₁).le
    exact congrArg endpoint (Subtype.ext (mul_right_cancel₀ hn (hs.trans hq.2.1.symm)))
  | band i b σ' => exact (hz.not_ge (mem_band_iff.mp hp).2.1.1).elim
  | core i => exact ((hz.trans l.ζ₀_lt_ζ₁).not_ge (mem_core_iff.mp hp).2.1).elim

theorem Level.Z_endpointD_near (l : Level) (hV : V ∈ Icc (3/2) (8/5))
    (ha : A ∈ Icc 0 (π / 2)) (hσ : IsSign σ) (C k r : ℝ) :
    Z σ C k r (jet (l.endpointD V σ) A k r) = 0 := by
  rw [(l.hasJet_endpointD hV ha σ k r).jet_eq]
  simp only [Z, endpointD]
  rcases hσ with rfl | rfl <;> ring

theorem CorrectionPiece.Z_linear_near (p : CorrectionPiece l) (hF : Feasible R F V)
    (hp : (A, k, r) ∈ p.region) {σ : SideSign} (he : p.profile = .linear σ) :
    Z σ.val (cos A) k r (jet (p.formula F V) A k r) = 0 := by
  have hq : r ∈ (ProfilePiece.linear (l := l) σ).region := he ▸ hp.2
  have ht := p.transition.eq_endpoint_of_linear hp.1 hq
  rw [p.Z_correction F V _ hp, he, ProfilePiece.J_linear_near, mul_zero, sub_zero, ht]
  exact l.Z_endpointD_near hF.price (l.truncatedAngle_subset (p.region_subset hp).1)
    σ.property _ k r

theorem CorrectionPiece.Z_trace_nonpos (p : CorrectionPiece l) (hF : Feasible R F V)
    (hp : (l.aₛ, k, r) ∈ p.region) (hτ : IsSign τ) :
    Z τ (c l.s) k r (jet (p.formula F V) l.aₛ k r) ≤ 0 := by
  rw [← l.cos_aₛ]
  by_cases he : p.profile = .linear ⟨τ, hτ⟩
  · exact (p.Z_linear_near hF hp he).le
  rw [p.Z_correction F V τ hp, l.cos_aₛ]
  refine sub_nonpos.mpr ((p.transition.Z_trace_le hF hp.1 hτ).trans ?_)
  rw [mul_right_comm (x l.s)]
  exact mul_le_mul (l.trace_cost_le hF.price) (p.profile.sign_gap_le_J hp.2 hτ he)
    (sign_gap_nonneg hτ (p.profile.abs_le_one hp.2))
    (mul_nonneg (mul_nonneg (by norm_num) l.s_pos.le) (sq_nonneg _))

def Level.freeze (l : Level) (f : Reading) : Reading := fun _ => f l.aₛ

def Jet.freeze (J : Jet) : Jet := { J with d₁ := 0 }

theorem HasJet.freeze {f : Reading} (h : HasJet f l.aₛ k r J) (A : ℝ) :
    HasJet (l.freeze f) A k r J.freeze :=
  ⟨h.value, hasDerivAt_const A _, h.second, h.third⟩

theorem N_freeze (τ X C k r : ℝ) (J : Jet) :
    N τ X C k r J.freeze = Z τ C k r J := by
  rw [N_eq_Z_sub]
  simp only [Jet.freeze, Z, mul_zero, sub_zero]

theorem trace_term_nonneg_of_Z_nonpos {C : ℝ} (hc : 0 < C)
    (hτ : IsSign τ) (hk : |J.d₂| ≤ 1) (hz : Z τ C k r J ≤ 0) :
    0 ≤ J.val - k * J.d₂ - (r - τ) * J.d₃ :=
  (mul_nonneg_iff_of_pos_left hc).mp ((sign_gap_nonneg hτ hk).trans (sub_nonpos.mp hz))

namespace CorrectionPiece

theorem N_freeze_nonpos (p : CorrectionPiece l) (hF : Feasible R F V)
    (hp : (l.aₛ, k, r) ∈ p.region) (ha : A ∈ Icc 0 l.aₛ) (hτ : IsSign τ) :
    N τ (sin A) (cos A) k r (jet (p.formula F V) l.aₛ k r).freeze ≤ 0 := by
  have hz := p.Z_trace_nonpos hF hp hτ
  have ht := trace_term_nonneg_of_Z_nonpos l.c_s_pos hτ (p.formula_tests hF hp).1 hz
  have hc : c l.s ≤ cos A := by
    rw [← l.cos_aₛ]
    exact cos_le_cos_of_nonneg_of_le_pi ha.1
      (l.aₛ_lt_pi_div_two.le.trans (half_le_self pi_pos.le)) ha.2
  rw [N_freeze]
  exact sub_nonpos.mpr ((sub_nonpos.mp hz).trans (mul_le_mul_of_nonneg_right hc ht))

theorem hasJet_freeze (p : CorrectionPiece l) (F : Nodal l) (V A : ℝ)
    (hp : (l.aₛ, k, r) ∈ p.region) :
    HasJet (l.freeze (p.formula F V)) A k r (jet (p.formula F V) l.aₛ k r).freeze :=
  (p.hasJet_formula F V hp).freeze A

theorem frozen_tests (p : CorrectionPiece l) (hF : Feasible R F V)
    (hp : (l.aₛ, k, r) ∈ p.region) (ha : A ∈ Icc 0 l.aₛ) :
    CenteredTests (V + 3 * l.ε) (sin A) (cos A) k r (jet (l.freeze (p.formula F V)) A k r) := by
  rw [(p.hasJet_freeze F V A hp).jet_eq]
  have ht := p.formula_tests hF hp
  have hx := sin_nonneg_of_nonneg_of_le_pi ha.1
    (ha.2.trans (l.aₛ_lt_pi_div_two.le.trans (half_le_self pi_pos.le)))
  refine ⟨ht.1, le_rfl, ht.2.2.1, fun τ hτ => (p.N_freeze_nonpos hF hp ha hτ).trans ?_⟩
  exact mul_nonneg (mul_nonneg hx (sign_gap_nonneg hτ (p.profile.abs_le_one hp.2))) (sqrt_nonneg _)

end CorrectionPiece

def firstHalfBox : Set Triple :=
  Icc 0 (π / 2) ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1

def firstHalfH (F : Nodal l) (V : ℝ) : Reading := fun A => correctedH F V (max l.aₛ A)

theorem firstHalfH_of_le (F : Nodal l) (V k r : ℝ) (ha : A ≤ l.aₛ) :
    firstHalfH F V A k r = correctedH F V l.aₛ k r := by
  rw [firstHalfH, max_eq_left ha]

theorem firstHalfH_of_ge (F : Nodal l) (V k r : ℝ) (ha : l.aₛ ≤ A) :
    firstHalfH F V A k r = correctedH F V A k r := by
  rw [firstHalfH, max_eq_right ha]

inductive FirstHalfPiece (l : Level)
  | frozen (p : CorrectionPiece l)
  | original (p : CorrectionPiece l)
  deriving Fintype

namespace FirstHalfPiece

def region : FirstHalfPiece l → Set Triple
  | frozen p => {X | X.1 ∈ Icc 0 l.aₛ} ∩ (fun X : Triple => (l.aₛ, X.2)) ⁻¹' p.region
  | original p => p.region

def formula : FirstHalfPiece l → Nodal l → ℝ → Reading
  | frozen p => fun F V => l.freeze (p.formula F V)
  | original p => p.formula

theorem mem_frozen_iff {p : CorrectionPiece l} :
    (A, k, r) ∈ (frozen p).region ↔ A ∈ Icc 0 l.aₛ ∧ (l.aₛ, k, r) ∈ p.region := Iff.rfl

theorem region_subset (p : FirstHalfPiece l) : p.region ⊆ firstHalfBox := by
  intro X hp
  cases p with
  | frozen p =>
    exact ⟨⟨hp.1.1, hp.1.2.trans l.aₛ_lt_pi_div_two.le⟩, (p.region_subset hp.2).2⟩
  | original p =>
    have h := p.region_subset hp
    exact ⟨l.truncatedAngle_subset h.1, h.2⟩

theorem isClosed_region (p : FirstHalfPiece l) : IsClosed p.region := by
  cases p with
  | frozen p =>
    exact (isClosed_Icc.preimage continuous_fst).inter
      (p.isClosed_region.preimage (continuous_const.prodMk continuous_snd))
  | original p => exact p.isClosed_region

theorem exists_mem_region (l : Level) (hX : X ∈ firstHalfBox) :
    ∃ p : FirstHalfPiece l, X ∈ p.region := by
  rcases le_total X.1 l.aₛ with ha | ha
  · have ht : (l.aₛ, X.2) ∈ l.transitionBox := ⟨left_mem_Icc.mpr l.aₛ_lt_pi_div_two.le, hX.2⟩
    obtain ⟨p, hp⟩ := CorrectionPiece.exists_mem_region ht
    exact ⟨frozen p, ⟨hX.1.1, ha⟩, hp⟩
  · have ht : X ∈ l.transitionBox := ⟨⟨ha, hX.1.2⟩, hX.2⟩
    obtain ⟨p, hp⟩ := CorrectionPiece.exists_mem_region ht
    exact ⟨original p, hp⟩

theorem eqOn_formula (p : FirstHalfPiece l) (F : Nodal l) (V : ℝ) :
    EqOn (onTriple (firstHalfH F V)) (onTriple (p.formula F V)) p.region := by
  rintro ⟨A, k, r⟩ hp
  cases p with
  | frozen p =>
    obtain ⟨ha, ht⟩ := mem_frozen_iff.mp hp
    simp only [onTriple, formula, Level.freeze, firstHalfH_of_le F V k r ha.2]
    simpa only [onTriple] using p.eqOn_formula F V ht
  | original p =>
    have ht : (A, k, r) ∈ p.region := hp
    have ha := (p.region_subset ht).1
    simp only [onTriple, formula, firstHalfH_of_ge F V k r ha.1]
    simpa only [onTriple] using p.eqOn_formula F V ht

theorem contDiffAt_formula (p : FirstHalfPiece l) (F : Nodal l) (V : ℝ) (hp : X ∈ p.region) :
    ContDiffAt ℝ ∞ (onTriple (p.formula F V)) X := by
  cases p with
  | frozen p =>
    have ht : (l.aₛ, X.2) ∈ p.region := hp.2
    have hd : ContDiffAt ℝ ∞ (fun Y : Triple => (l.aₛ, Y.2)) X := by fun_prop
    exact (p.contDiffAt_formula F V ht).comp X hd
  | original p => exact p.contDiffAt_formula F V hp

theorem hasJet_formula (p : FirstHalfPiece l) (F : Nodal l) (V : ℝ)
    (hp : (A, k, r) ∈ p.region) :
    HasJet (p.formula F V) A k r (jet (p.formula F V) A k r) :=
  hasJet_of_contDiffAt (p.contDiffAt_formula F V hp)

theorem formula_tests (p : FirstHalfPiece l) (hF : Feasible R F V)
    (hp : (A, k, r) ∈ p.region) :
    CenteredTests (V + 3 * l.ε) (sin A) (cos A) k r (jet (p.formula F V) A k r) := by
  cases p with
  | frozen p => exact p.frozen_tests hF hp.2 hp.1
  | original p => exact p.formula_tests hF hp

end FirstHalfPiece

end DelaunayDirect.WeakPrice.Repair
