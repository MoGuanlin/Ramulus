module

public import DelaunayDirect.WeakPrice.Repair.TraceFreezing
import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped ContDiff

variable {l : Level} {R : Rounding l} {F : Nodal l} {X : Triple}
variable {V A k r σ : ℝ}

theorem Level.twenty_two_mul_μ_div_s (l : Level) :
    22 * l.μ / l.s = 22 / 8192 * l.T := by
  rw [div_eq_iff l.s_pos.ne', mul_assoc, mul_comm l.T, l.s_mul_T, μ, S]
  ring

theorem Level.T_le_B (l : Level) : l.T ≤ l.B :=
  inv_anti₀ (pow_pos l.ε_pos 11) (pow_le_pow_of_le_one l.ε_pos.le
    (l.ε_lt_half.le.trans (by norm_num)) (by decide : 3 ≤ 11))

theorem Level.angularBound_le_two_mul_B (l : Level) :
    l.B + 2 + 22 * l.μ / l.s + 10 * l.s ≤ 2 * l.B := by
  rw [l.twenty_two_mul_μ_div_s]
  linarith only [l.s_lt_half, l.twenty_lt_half_B, l.T_le_B]

theorem FirstHalfPiece.abs_d₁_formula_le (p : FirstHalfPiece l) (hF : Feasible R F V)
    (hp : (A, k, r) ∈ p.region) :
    |(jet (p.formula F V) A k r).d₁| ≤ l.B + 2 + 22 * l.μ / l.s + 10 * l.s := by
  cases p with
  | original p => exact (p.formula_bounds hF hp).2.2
  | frozen p =>
    rw [formula, (p.hasJet_freeze F V A hp.2).jet_eq]
    simp only [Jet.freeze, abs_zero]
    exact (abs_nonneg _).trans (p.formula_bounds hF hp.2).2.2

theorem firstHalfH_endpoint (F : Nodal l) (V A k : ℝ) (hσ : IsSign σ) :
    firstHalfH F V A k σ = σ * k :=
  correctedH_endpoint F V _ k hσ

theorem Feasible.firstHalfH_reverse (hF : Feasible R F V) (ha : A ≤ π / 2) (k r : ℝ) :
    firstHalfH F V A (-k) (-r) = firstHalfH F V A k r :=
  hF.correctedH_reverse ⟨le_max_left _ A, max_le l.aₛ_lt_pi_div_two.le ha⟩ k r

theorem Feasible.firstHalfH_odd (hF : Feasible R F V) (k r : ℝ) :
    firstHalfH F V (π / 2) (-k) r = -firstHalfH F V (π / 2) k r := by
  rw [firstHalfH_of_ge F V _ _ l.aₛ_lt_pi_div_two.le,
    firstHalfH_of_ge F V _ _ l.aₛ_lt_pi_div_two.le, hF.correctedH_odd]

def repairedH (F : Nodal l) (V : ℝ) : Reading := fun A k r =>
  if A ≤ π / 2 then firstHalfH F V A k r else -firstHalfH F V (π - A) (-k) r

theorem repairedH_of_le (F : Nodal l) (V k r : ℝ) (ha : A ≤ π / 2) :
    repairedH F V A k r = firstHalfH F V A k r := ite_eq_left ha

theorem Feasible.repairedH_of_ge (hF : Feasible R F V) (ha : π / 2 ≤ A) (k r : ℝ) :
    repairedH F V A k r = -firstHalfH F V (π - A) (-k) r := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [repairedH_of_le F V k r le_rfl, sub_half, hF.firstHalfH_odd, neg_neg]
  · exact ite_eq_right ha.not_ge

theorem repairedH_endpoint (F : Nodal l) (V A k : ℝ) (hσ : IsSign σ) :
    repairedH F V A k σ = σ * k := by
  simp only [repairedH, firstHalfH_endpoint F V _ _ hσ, mul_neg, neg_neg, ite_self]

theorem Feasible.repairedH_reverse (hF : Feasible R F V) (A k r : ℝ) :
    repairedH F V A (-k) (-r) = repairedH F V A k r := by
  rcases le_total A (π / 2) with ha | ha
  · rw [repairedH_of_le F V _ _ ha, repairedH_of_le F V _ _ ha, hF.firstHalfH_reverse ha]
  · rw [hF.repairedH_of_ge ha, hF.repairedH_of_ge ha,
      hF.firstHalfH_reverse (by rwa [sub_le_comm, sub_half] : π - A ≤ π / 2)]

def angleReflectPoint (X : Triple) : Triple := (π - X.1, -X.2.1, X.2.2)

def angleSharp (f : Reading) : Reading := fun A k r => -f (π - A) (-k) r

theorem HasJet.angleSharp {f : Reading} {J : Jet} (h : HasJet f (π - A) (-k) r J) :
    HasJet (angleSharp f) A k r J.sharp := by
  refine ⟨congrArg Neg.neg h.value, ?_, ?_, h.third.fun_neg⟩
  · exact (h.first.comp A ((hasDerivAt_id' A).const_sub π)).fun_neg.congr_deriv
      (by simp [Jet.sharp])
  · exact (h.second.comp k (hasDerivAt_id' k).fun_neg).fun_neg.congr_deriv
      (by simp [Jet.sharp])

theorem N_angleSharp (τ A k r : ℝ) (J : Jet) :
    N τ (sin A) (cos A) k r J.sharp = N τ (sin (π - A)) (cos (π - A)) (-k) r J := by
  simp only [N, Jet.sharp, sin_pi_sub, cos_pi_sub]
  ring

theorem centeredTests_angleSharp_iff (P A k r : ℝ) (J : Jet) :
    CenteredTests P (sin A) (cos A) k r J.sharp ↔
      CenteredTests P (sin (π - A)) (cos (π - A)) (-k) r J := by
  simp only [CenteredTests, N_angleSharp]
  simp only [Jet.sharp, abs_neg, neg_sq, sin_pi_sub]

def centeredBox : Set Triple := Icc 0 π ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1

theorem contDiff_angleReflectPoint : ContDiff ℝ ∞ angleReflectPoint := by
  unfold angleReflectPoint
  fun_prop

theorem angleReflectPoint_mem_firstHalfBox_iff :
    angleReflectPoint X ∈ firstHalfBox ↔
      X.1 ∈ Icc (π / 2) π ∧ X.2 ∈ Icc (-1) 1 ×ˢ Icc (-1) 1 := by
  have ha : π - X.1 ∈ Icc 0 (π / 2) ↔ X.1 ∈ Icc (π / 2) π := by
    rw [mem_Icc, mem_Icc, sub_nonneg, sub_le_comm, sub_half, and_comm]
  have hk : -X.2.1 ∈ Icc (-1) 1 ↔ X.2.1 ∈ Icc (-1) 1 := by
    rw [mem_Icc, mem_Icc, ← abs_le, abs_neg, abs_le]
  simp only [firstHalfBox, angleReflectPoint, mem_prod, ha, hk]

inductive FullPiece (l : Level)
  | direct (p : FirstHalfPiece l)
  | reflected (p : FirstHalfPiece l)
  deriving Fintype

namespace FullPiece

def region : FullPiece l → Set Triple
  | direct p => p.region
  | reflected p => angleReflectPoint ⁻¹' p.region

def formula : FullPiece l → Nodal l → ℝ → Reading
  | direct p => p.formula
  | reflected p => fun F V => angleSharp (p.formula F V)

theorem mem_reflected_iff {p : FirstHalfPiece l} :
    (A, k, r) ∈ (reflected p).region ↔ (π - A, -k, r) ∈ p.region := Iff.rfl

theorem region_subset (p : FullPiece l) : p.region ⊆ centeredBox := by
  intro X hp
  cases p with
  | direct p =>
    have h := p.region_subset (show X ∈ p.region from hp)
    exact ⟨⟨h.1.1, h.1.2.trans (half_le_self pi_pos.le)⟩, h.2⟩
  | reflected p =>
    have hm : angleReflectPoint X ∈ p.region := hp
    obtain ⟨ha, ht⟩ := angleReflectPoint_mem_firstHalfBox_iff.mp (p.region_subset hm)
    exact ⟨⟨pi_div_two_pos.le.trans ha.1, ha.2⟩, ht⟩

theorem isClosed_region (p : FullPiece l) : IsClosed p.region := by
  cases p with
  | direct p => exact p.isClosed_region
  | reflected p => exact p.isClosed_region.preimage contDiff_angleReflectPoint.continuous

theorem exists_mem_region (l : Level) (hX : X ∈ centeredBox) :
    ∃ p : FullPiece l, X ∈ p.region := by
  rcases le_total X.1 (π / 2) with ha | ha
  · have ht : X ∈ firstHalfBox := ⟨⟨hX.1.1, ha⟩, hX.2⟩
    obtain ⟨p, hp⟩ := FirstHalfPiece.exists_mem_region l ht
    exact ⟨direct p, hp⟩
  · have ht : angleReflectPoint X ∈ firstHalfBox :=
      angleReflectPoint_mem_firstHalfBox_iff.mpr ⟨⟨ha, hX.1.2⟩, hX.2⟩
    obtain ⟨p, hp⟩ := FirstHalfPiece.exists_mem_region l ht
    exact ⟨reflected p, hp⟩

theorem iUnion_region (l : Level) : (⋃ p : FullPiece l, p.region) = centeredBox :=
  Subset.antisymm (iUnion_subset region_subset) fun _ h => mem_iUnion.mpr (exists_mem_region l h)

theorem eqOn_formula (p : FullPiece l) (hF : Feasible R F V) :
    EqOn (onTriple (repairedH F V)) (onTriple (p.formula F V)) p.region := by
  rintro ⟨A, k, r⟩ hp
  cases p with
  | direct p =>
    have ht : (A, k, r) ∈ p.region := hp
    simp only [onTriple, formula, repairedH_of_le F V k r (p.region_subset ht).1.2]
    simpa only [onTriple] using p.eqOn_formula F V ht
  | reflected p =>
    have ht : angleReflectPoint (A, k, r) ∈ p.region := hp
    have ha := (angleReflectPoint_mem_firstHalfBox_iff.mp (p.region_subset ht)).1
    simp only [onTriple, formula, angleSharp, hF.repairedH_of_ge ha.1, neg_inj]
    simpa only [onTriple, angleReflectPoint] using p.eqOn_formula F V ht

theorem contDiffAt_formula (p : FullPiece l) (F : Nodal l) (V : ℝ) (hp : X ∈ p.region) :
    ContDiffAt ℝ ∞ (onTriple (p.formula F V)) X := by
  cases p with
  | direct p => exact p.contDiffAt_formula F V hp
  | reflected p =>
    have ht : angleReflectPoint X ∈ p.region := hp
    exact ((p.contDiffAt_formula F V ht).comp X contDiff_angleReflectPoint.contDiffAt).neg

theorem hasJet_formula (p : FullPiece l) (F : Nodal l) (V : ℝ)
    (hp : (A, k, r) ∈ p.region) :
    HasJet (p.formula F V) A k r (jet (p.formula F V) A k r) :=
  hasJet_of_contDiffAt (p.contDiffAt_formula F V hp)

theorem jet_reflected {p : FirstHalfPiece l} (F : Nodal l) (V : ℝ)
    (hp : (A, k, r) ∈ (reflected p).region) :
    jet ((reflected p).formula F V) A k r = (jet (p.formula F V) (π - A) (-k) r).sharp :=
  (p.hasJet_formula F V (mem_reflected_iff.mp hp)).angleSharp.jet_eq

theorem formula_tests (p : FullPiece l) (hF : Feasible R F V)
    (hp : (A, k, r) ∈ p.region) :
    CenteredTests (V + 3 * l.ε) (sin A) (cos A) k r (jet (p.formula F V) A k r) := by
  cases p with
  | direct p => exact p.formula_tests hF hp
  | reflected p =>
    rw [jet_reflected F V hp, centeredTests_angleSharp_iff]
    exact p.formula_tests hF (mem_reflected_iff.mp hp)

theorem abs_d₁_formula_le (p : FullPiece l) (hF : Feasible R F V)
    (hp : (A, k, r) ∈ p.region) :
    |(jet (p.formula F V) A k r).d₁| ≤ l.B + 2 + 22 * l.μ / l.s + 10 * l.s := by
  cases p with
  | direct p => exact p.abs_d₁_formula_le hF hp
  | reflected p =>
    rw [jet_reflected F V hp]
    exact p.abs_d₁_formula_le hF (mem_reflected_iff.mp hp)

theorem abs_d₁_formula_le_two_mul_B (p : FullPiece l) (hF : Feasible R F V)
    (hp : (A, k, r) ∈ p.region) : |(jet (p.formula F V) A k r).d₁| ≤ 2 * l.B :=
  (p.abs_d₁_formula_le hF hp).trans l.angularBound_le_two_mul_B

end FullPiece

theorem Feasible.continuousOn_repairedH (hF : Feasible R F V) :
    ContinuousOn (onTriple (repairedH F V)) centeredBox := by
  rw [← FullPiece.iUnion_region l]
  refine (locallyFinite_of_finite _).continuousOn_iUnion FullPiece.isClosed_region ?_
  intro p
  exact ContinuousOn.congr (fun _ h => (p.contDiffAt_formula F V h).continuousAt.continuousWithinAt)
    (p.eqOn_formula hF)

theorem Feasible.repairedH_tests (hF : Feasible R F V) (hX : (A, k, r) ∈ centeredBox) :
    (∃ p : FullPiece l, (A, k, r) ∈ p.region) ∧
    ∀ p : FullPiece l, (A, k, r) ∈ p.region →
      let J := jet (p.formula F V) A k r
      repairedH F V A k r = p.formula F V A k r ∧ HasJet (p.formula F V) A k r J ∧
      CenteredTests (V + 3 * l.ε) (sin A) (cos A) k r J ∧
      |J.d₁| ≤ l.B + 2 + 22 * l.μ / l.s + 10 * l.s ∧ |J.d₁| ≤ 2 * l.B := by
  refine ⟨FullPiece.exists_mem_region l hX, fun p hp =>
    ⟨?_, p.hasJet_formula F V hp, p.formula_tests hF hp, p.abs_d₁_formula_le hF hp,
      p.abs_d₁_formula_le_two_mul_B hF hp⟩⟩
  simpa only [onTriple] using p.eqOn_formula hF hp

end DelaunayDirect.WeakPrice.Repair
