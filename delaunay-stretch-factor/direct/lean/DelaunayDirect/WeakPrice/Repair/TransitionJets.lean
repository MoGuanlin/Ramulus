module

public import DelaunayDirect.WeakPrice.Repair.EndpointTransition

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped ContDiff

variable {l : Level} {R : Rounding l} {F : Nodal l} {i : Cell l}
variable {V A k r σ : ℝ} {b : CutoffBranch}

def frozenBandJet (F : Nodal l) (V : ℝ) (i : Cell l) (σ A k r : ℝ) : Jet :=
  (jet (cellE F i) A k r).mix (jet (l.endpointD V σ) A k r)
    (l.χ (l.ζ A r)) (l.ω (l.ζ A r))

theorem hasJet_of_contDiffAt {f : Reading} (h : ContDiffAt ℝ ∞ (onTriple f) (A, k, r)) :
    HasJet f A k r (jet f A k r) := by
  have hj := hasJet_fderivJet (h.differentiableAt (by simp))
  rw [hj.jet_eq]
  exact hj

theorem TransitionPiece.hasJet_formula (p : TransitionPiece l) (F : Nodal l) (V : ℝ)
    (hp : (A, k, r) ∈ p.region) :
    HasJet (p.formula F V) A k r (jet (p.formula F V) A k r) :=
  hasJet_of_contDiffAt (p.contDiffAt_formula F V hp)

private theorem hasDerivAt_weighted_sum {c e d : ℝ → ℝ} {c' e' d' x : ℝ}
    (hc : HasDerivAt c c' x) (he : HasDerivAt e e' x) (hd : HasDerivAt d d' x) :
    HasDerivAt (fun t => c t * e t + (1 - c t) * d t)
      (c x * e' + (1 - c x) * d' + (e x - d x) * c') x :=
  ((hc.mul he).add ((hc.const_sub 1).mul hd)).congr_deriv (by ring)

theorem hasJet_bandF (F : Nodal l) (V : ℝ) (i : Cell l) (ht : (A, k, r) ∈ l.truncatedBox)
    (hz : l.ζ₀ ≤ l.ζ A r) (hb : b.Active l A) (hσr : σ * r = |r|) :
    let J := frozenBandJet F V i σ A k r
    let Δ := cellE F i A k r - l.endpointD V σ A k r
    let K := jet (l.bandχ b σ) A k r
    HasJet (bandF F V i b σ) A k r ⟨J.val, J.d₁ + Δ * K.d₁, J.d₂, J.d₃ + Δ * K.d₃⟩ := by
  have he := hasJet_of_contDiffAt (contDiffAt_cellE F i ht)
  have hd := hasJet_of_contDiffAt (A := A) (k := k) (r := r) (l.contDiff_endpointD V σ).contDiffAt
  have hc := hasJet_of_contDiffAt (l.contDiffAt_bandχ hz hb hσr k)
  dsimp only [frozenBandJet, Jet.mix]
  rw [← l.bandχ_eq hb hσr k, ← l.bandω_eq hb hσr k]
  exact ⟨rfl, hasDerivAt_weighted_sum hc.first he.first hd.first,
    (he.second.const_mul (l.bandχ b σ A k r)).add (hd.second.const_mul (l.bandω b σ A k r)),
    hasDerivAt_weighted_sum hc.third he.third hd.third⟩

theorem Level.abs_d₁_endpointD_le (l : Level) (hV : V ∈ Icc (3/2) (8/5))
    (ha : A ∈ Icc 0 (π / 2)) (hr : |r| ≤ 1) (hσr : σ * r = |r|) (k : ℝ) :
    |(jet (l.endpointD V σ) A k r).d₁| ≤ 2 := by
  have hd := l.d₁_endpointD_mem hV ha hr hσr k
  exact abs_le.mpr ⟨hd.1, hd.2.trans zero_le_two⟩

theorem Feasible.frozenBandJet_bounds (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hi : (w A, k, u r) ∈ cellBox i) (hσr : σ * r = |r|) :
    let J := frozenBandJet F V i σ A k r
    |J.d₂| ≤ 1 ∧ J.d₁ ≤ 0 ∧ |J.d₁| ≤ l.B + 2 ∧ |J.d₃| ≤ l.W V := by
  have hr := l.abs_lt_one_of_ζ₀_le ha hz.1
  have hσ : IsSign σ := by
    rw [l.eq_sign_of_ζ_le_ζ₁ ha hz.2 hσr]
    exact l.isSign_sign_of_ζ_le_ζ₁ ha hz.2
  have he := hF.cellE_tests ha hr hi
  have hd := l.endpointD_tests hF.price ha hr.le hz.2 hσ hσr k
  have hχ := (l.χ_mem hz).1
  have hω := (l.ω_mem hz).1
  have mix {a d M : ℝ} (h : |a| ≤ M) (h' : |d| ≤ M) :
      |l.χ (l.ζ A r) * a + l.ω (l.ζ A r) * d| ≤ M :=
    abs_le.mpr (convex_Icc (-M) M (abs_le.mp h) (abs_le.mp h') hχ hω (l.χ_add_ω _))
  refine ⟨mix he.1 hd.1, add_nonpos (mul_nonpos_of_nonneg_of_nonpos hχ he.2.1)
    (mul_nonpos_of_nonneg_of_nonpos hω hd.2.1), ?_, ?_⟩
  · have h₁ := hF.abs_d₁_cellE_le (mem_truncatedCell_of_ζ₀_le ha hz.1 hi).1 hi
    have h₂ := l.abs_d₁_endpointD_le hF.price (l.truncatedAngle_subset ha) hr.le hσr k
    exact mix (h₁.trans (le_add_of_nonneg_right zero_le_two))
      (h₂.trans (le_add_of_nonneg_left l.B_pos.le))
  · have hw : V + l.ε ≤ l.W V := le_add_of_nonneg_right (half_pos l.ε_pos).le
    exact mix (he.2.2.1.trans hw) hd.2.2.1

theorem Feasible.band_weight_bounds (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hi : (w A, k, u r) ∈ cellBox i) (hb : b.Active l A) (hσr : σ * r = |r|) :
    let Δ := cellE F i A k r - l.endpointD V σ A k r
    let K := jet (l.bandχ b σ) A k r
    Δ * K.d₁ ≤ 0 ∧ |Δ * K.d₁| ≤ 22 * l.μ / l.s ∧ |Δ * K.d₃| ≤ 11 * l.j (l.ζ A r) := by
  obtain rfl := l.eq_sign_of_ζ_le_ζ₁ ha hz.2 hσr
  have hσ := l.isSign_sign_of_ζ_le_ζ₁ ha hz.2
  obtain ⟨hΔ, ho⟩ := hF.cellE_endpoint_comparison ha hz hi
  have hc := l.d₁_bandχ_mem ha hz hb hσr k
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · cases b with
    | sine => exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ho hb)) hc.1
    | cap =>
      rw [(l.hasJet_bandχ_cap ha hz.1 hb hσr k).jet_eq]
      exact (mul_zero _).le
  · rw [abs_mul, abs_of_nonneg hc.1]
    have h₁₁ := hΔ.trans (mul_le_of_le_one_right (by norm_num) (y_le_one r))
    exact (mul_le_mul h₁₁ hc.2 hc.1 (by norm_num)).trans_eq (by ring)
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hΔ (abs_nonneg _)).trans_eq ?_
    rw [mul_assoc, l.y_mul_abs_d₃_bandχ ha hz hb hσ hσr k]

theorem Feasible.bandF_bounds (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hi : (w A, k, u r) ∈ cellBox i) (hb : b.Active l A) (hσr : σ * r = |r|) :
    let J := jet (bandF F V i b σ) A k r
    |J.d₂| ≤ 1 ∧ J.d₁ ≤ 0 ∧ |J.d₁| ≤ l.B + 2 + 22 * l.μ / l.s := by
  have ht := (mem_truncatedCell_of_ζ₀_le ha hz.1 hi).1
  obtain ⟨hk, ha₀, hB, _⟩ := hF.frozenBandJet_bounds ha hz hi hσr
  obtain ⟨hs, hc, _⟩ := hF.band_weight_bounds ha hz hi hb hσr
  rw [(hasJet_bandF F V i ht hz.1 hb hσr).jet_eq]
  exact ⟨hk, add_nonpos ha₀ hs, (abs_add_le _ _).trans (add_le_add hB hc)⟩

theorem Feasible.abs_d₃_bandF_sub_le (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hi : (w A, k, u r) ∈ cellBox i) (hb : b.Active l A) (hσr : σ * r = |r|) :
    |(jet (bandF F V i b σ) A k r).d₃ - (frozenBandJet F V i σ A k r).d₃| ≤
      11 * l.j (l.ζ A r) := by
  have ht := (mem_truncatedCell_of_ζ₀_le ha hz.1 hi).1
  rw [(hasJet_bandF F V i ht hz.1 hb hσr).jet_eq]
  dsimp only
  rw [add_sub_cancel_left]
  exact (hF.band_weight_bounds ha hz hi hb hσr).2.2

theorem Level.eleven_mul_j_le (l : Level) {Z : ℝ} (hZ : Z ∈ Icc l.ζ₀ l.ζ₁) :
    11 * l.j Z ≤ 22 * l.μ := by
  linarith only [l.j_le hZ]

theorem Level.twenty_two_mul_μ_le (l : Level) : 22 * l.μ ≤ l.ε * l.S / 4 := by
  rw [μ]
  linarith only [mul_pos l.ε_pos l.S_pos]

theorem Level.twenty_two_mul_μ_le_quarter (l : Level) : 22 * l.μ ≤ l.ε / 4 :=
  l.twenty_two_mul_μ_le.trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right l.ε_pos.le l.S_lt_one.le) (by norm_num))

theorem Feasible.abs_d₃_bandF_sub_le_quarter (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hi : (w A, k, u r) ∈ cellBox i) (hb : b.Active l A) (hσr : σ * r = |r|) :
    |(jet (bandF F V i b σ) A k r).d₃ - (frozenBandJet F V i σ A k r).d₃| ≤ l.ε / 4 := by
  calc
    _ ≤ 11 * l.j (l.ζ A r) := hF.abs_d₃_bandF_sub_le ha hz hi hb hσr
    _ ≤ 22 * l.μ := l.eleven_mul_j_le hz
    _ ≤ l.ε / 4 := l.twenty_two_mul_μ_le_quarter

theorem TransitionPiece.formula_bounds (p : TransitionPiece l) (hF : Feasible R F V)
    (hp : (A, k, r) ∈ p.region) :
    let J := jet (p.formula F V) A k r
    |J.d₂| ≤ 1 ∧ J.d₁ ≤ 0 ∧ |J.d₁| ≤ l.B + 2 + 22 * l.μ / l.s := by
  have hc : 0 ≤ 22 * l.μ / l.s :=
    div_nonneg (mul_nonneg (by norm_num) l.μ_pos.le) l.s_pos.le
  cases p with
  | endpoint σ =>
    obtain ⟨hX, hz, hs⟩ := mem_endpoint_iff.mp hp
    have hr := abs_le.mpr hX.2.2
    have hd := l.endpointD_tests hF.price hX.1 hr (hz.trans l.ζ₀_lt_ζ₁.le) σ.property hs k
    have hB := l.abs_d₁_endpointD_le hF.price (l.truncatedAngle_subset hX.1) hr hs k
    exact ⟨hd.1, hd.2.1, hB.trans ((le_add_of_nonneg_left l.B_pos.le).trans
      (le_add_of_nonneg_right hc))⟩
  | band i b σ =>
    obtain ⟨ha, hz, hi, hb, hs⟩ := mem_band_iff.mp hp
    exact hF.bandF_bounds ha hz hi hb hs
  | core i =>
    obtain ⟨ha, hz, hi⟩ := mem_core_iff.mp hp
    have he := hF.cellE_tests ha (l.abs_lt_one_of_ζ₀_le ha (l.ζ₀_lt_ζ₁.le.trans hz)) hi
    have hB := hF.abs_d₁_cellE_le hp.1.1 hi
    exact ⟨he.1, he.2.1, hB.trans ((le_add_of_nonneg_right zero_le_two).trans
      (le_add_of_nonneg_right hc))⟩

end DelaunayDirect.WeakPrice.Repair
