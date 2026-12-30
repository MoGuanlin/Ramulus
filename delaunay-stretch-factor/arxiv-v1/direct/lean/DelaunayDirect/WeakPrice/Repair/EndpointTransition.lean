module

public import DelaunayDirect.WeakPrice.Repair.TransitionWeights
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.LocallyFinite

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped ContDiff

variable {l : Level} {R : Rounding l} {F : Nodal l} {i : Cell l} {X : Triple}
variable {V A k r σ : ℝ} {b : CutoffBranch}

def Level.transitionBox (l : Level) : Set Triple :=
  Icc l.aₛ (π / 2) ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1

theorem Level.isClosed_transitionBox (l : Level) : IsClosed l.transitionBox :=
  isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)

theorem Level.truncatedBox_subset_transitionBox (l : Level) : l.truncatedBox ⊆ l.transitionBox :=
  fun _ h => ⟨h.1, h.2.1, abs_le.mp ((abs_le.mpr h.2.2).trans (tanh_lt_one _).le)⟩

def transitionF (F : Nodal l) (V : ℝ) : Reading := fun A k r =>
  if l.ζ A r ≤ l.ζ₀ then l.endpointD V (SignType.sign r) A k r
  else if l.ζ₁ ≤ l.ζ A r then truncatedE F A k r
  else l.χ (l.ζ A r) * truncatedE F A k r +
    l.ω (l.ζ A r) * l.endpointD V (SignType.sign r) A k r

theorem transitionF_eq_endpointD_sign (F : Nodal l) (V k : ℝ) (hz : l.ζ A r ≤ l.ζ₀) :
    transitionF F V A k r = l.endpointD V (SignType.sign r) A k r := by
  rw [transitionF, ite_eq_left hz]

theorem Level.eq_sign_of_ζ_le_ζ₁ (l : Level) (ha : A ∈ Icc l.aₛ (π / 2))
    (hz : l.ζ A r ≤ l.ζ₁) (hσr : σ * r = |r|) : σ = (SignType.sign r : ℝ) :=
  mul_right_cancel₀ (l.ne_zero_of_ζ_le_ζ₁ ha hz) (hσr.trans (sign_mul_self r).symm)

theorem transitionF_eq_endpointD (F : Nodal l) (V k : ℝ) (ha : A ∈ Icc l.aₛ (π / 2))
    (hz : l.ζ A r ≤ l.ζ₀) (hσr : σ * r = |r|) :
    transitionF F V A k r = l.endpointD V σ A k r := by
  rw [transitionF_eq_endpointD_sign F V k hz, l.eq_sign_of_ζ_le_ζ₁ ha (hz.trans l.ζ₀_lt_ζ₁.le) hσr]

theorem transitionF_eq_truncatedE (F : Nodal l) (V k : ℝ) (hz : l.ζ₁ ≤ l.ζ A r) :
    transitionF F V A k r = truncatedE F A k r := by
  rw [transitionF, ite_eq_right (l.ζ₀_lt_ζ₁.trans_le hz).not_ge, ite_eq_left hz]

theorem transitionF_eq_cellE (F : Nodal l) (V : ℝ) (hz : l.ζ₁ ≤ l.ζ A r)
    (hi : (w A, k, u r) ∈ cellBox i) : transitionF F V A k r = cellE F i A k r :=
  (transitionF_eq_truncatedE F V k hz).trans (truncatedE_eq_cellE F hi)

theorem transitionF_eq_mix (F : Nodal l) (V k : ℝ) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁) :
    transitionF F V A k r = l.χ (l.ζ A r) * truncatedE F A k r +
      l.ω (l.ζ A r) * l.endpointD V (SignType.sign r) A k r := by
  unfold transitionF
  split
  · next h => rw [h.antisymm hz.1, l.χ_ζ₀, l.ω_ζ₀, zero_mul, one_mul, zero_add]
  · split
    · next h => rw [hz.2.antisymm h, l.χ_ζ₁, l.ω_ζ₁, one_mul, zero_mul, add_zero]
    · rfl

theorem transitionF_endpoint (F : Nodal l) (V A k : ℝ) (hσ : IsSign σ) :
    transitionF F V A k σ = σ * k := by
  have hz := (l.ζ_eq_zero_of_sign A hσ).trans_le l.ζ₀_pos.le
  have hs : (SignType.sign σ : ℝ) = σ := by
    rcases hσ with rfl | rfl <;> simp
  rw [transitionF_eq_endpointD_sign F V k hz, hs, l.endpointD_endpoint V A k hσ]

theorem Feasible.transitionF_reverse (hF : Feasible R F V) (ha : A ∈ Icc l.aₛ (π / 2))
    (k r : ℝ) : transitionF F V A (-k) (-r) = transitionF F V A k r := by
  by_cases hz : l.ζ A r ≤ l.ζ₀
  · rw [transitionF_eq_endpointD_sign F V (-k) ((l.ζ_neg A r).trans_le hz),
      transitionF_eq_endpointD_sign F V k hz, l.endpointD_sign_reverse]
  · have hr := l.abs_lt_one_of_ζ₀_le ha (le_of_not_ge hz)
    simp only [transitionF, l.ζ_neg, hF.truncatedE_reverse A k hr, l.endpointD_sign_reverse]

theorem Feasible.transitionF_odd (hF : Feasible R F V) (k r : ℝ) :
    transitionF F V (π / 2) (-k) r = -transitionF F V (π / 2) k r := by
  unfold transitionF
  split
  · exact l.endpointD_odd ..
  · split
    · exact hF.truncatedE_odd ..
    · rw [hF.truncatedE_odd, l.endpointD_odd, mul_neg, mul_neg, neg_add]

def bandF (F : Nodal l) (V : ℝ) (i : Cell l) (b : CutoffBranch) (σ : ℝ) : Reading :=
  fun A k r => l.bandχ b σ A k r * cellE F i A k r +
    l.bandω b σ A k r * l.endpointD V σ A k r

theorem transitionF_eq_bandF (F : Nodal l) (V : ℝ) (ha : A ∈ Icc l.aₛ (π / 2))
    (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁) (hi : (w A, k, u r) ∈ cellBox i)
    (hb : b.Active l A) (hσr : σ * r = |r|) :
    transitionF F V A k r = bandF F V i b σ A k r := by
  rw [transitionF_eq_mix F V k hz, bandF, l.bandχ_eq hb hσr, l.bandω_eq hb hσr,
    truncatedE_eq_cellE F hi, l.eq_sign_of_ζ_le_ζ₁ ha hz.2 hσr]

theorem contDiffAt_bandF (F : Nodal l) (V : ℝ) (i : Cell l) (h : (A, k, r) ∈ l.truncatedBox)
    (hz : l.ζ₀ ≤ l.ζ A r) (hb : b.Active l A) (hσr : σ * r = |r|) :
    ContDiffAt ℝ ∞ (onTriple (bandF F V i b σ)) (A, k, r) :=
  ((l.contDiffAt_bandχ hz hb hσr k).mul (contDiffAt_cellE F i h)).add
    ((l.contDiffAt_bandω hz hb hσr k).mul (l.contDiff_endpointD V σ).contDiffAt)

def truncatedCell (i : Cell l) : Set Triple :=
  l.truncatedBox ∩ (fun X : Triple => (w X.1, X.2.1, u X.2.2)) ⁻¹' cellBox i

theorem isClosed_truncatedCell (i : Cell l) : IsClosed (truncatedCell i) := by
  have hc : ContinuousOn (fun X : Triple => (w X.1, X.2.1, u X.2.2)) l.truncatedBox :=
    fun _ h => (l.contDiffAt_truncatedChart h).continuousAt.continuousWithinAt
  have ht : IsClosed l.truncatedBox := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  exact hc.preimage_isClosed_of_isClosed ht (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc))

theorem mem_truncatedCell_of_ζ₀_le (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ₀ ≤ l.ζ A r)
    (hi : (w A, k, u r) ∈ cellBox i) : (A, k, r) ∈ truncatedCell i :=
  ⟨l.mem_truncatedBox_of_ζ₀_le ha (abs_le.mpr (cellBox_subset_programBox i hi).2.1)
    (l.abs_lt_one_of_ζ₀_le ha hz).le hz, hi⟩

theorem Level.exists_mem_truncatedCell (l : Level) (hX : X ∈ l.transitionBox)
    (hz : l.ζ₀ ≤ l.ζ X.1 X.2.2) : ∃ i : Cell l, X ∈ truncatedCell i := by
  have ht := l.mem_truncatedBox_of_ζ₀_le hX.1 (abs_le.mpr hX.2.1) (abs_le.mpr hX.2.2) hz
  obtain ⟨i, hi⟩ := exists_mem_cellBox (l.mem_programBox_of_mem_truncatedBox ht)
  exact ⟨i, ht, hi⟩

abbrev SideSign := {σ : ℝ // IsSign σ}

instance : Fintype SideSign := ((finite_singleton (1 : ℝ)).insert (-1)).fintype

inductive TransitionPiece (l : Level)
  | endpoint (σ : SideSign)
  | band (i : Cell l) (b : CutoffBranch) (σ : SideSign)
  | core (i : Cell l)
  deriving Fintype

namespace TransitionPiece

def region : TransitionPiece l → Set Triple
  | endpoint σ => l.transitionBox ∩
      ({X | l.ζ X.1 X.2.2 ≤ l.ζ₀} ∩ {X | σ.val * X.2.2 = |X.2.2|})
  | band i b σ => truncatedCell i ∩ ({X | l.ζ X.1 X.2.2 ∈ Icc l.ζ₀ l.ζ₁} ∩
      ({X | b.Active l X.1} ∩ {X | σ.val * X.2.2 = |X.2.2|}))
  | core i => truncatedCell i ∩ {X | l.ζ₁ ≤ l.ζ X.1 X.2.2}

def formula (p : TransitionPiece l) (F : Nodal l) (V : ℝ) : Reading :=
  match p with
  | endpoint σ => l.endpointD V σ
  | band i b σ => bandF F V i b σ
  | core i => cellE F i

theorem mem_endpoint_iff {σ : SideSign} :
    (A, k, r) ∈ (endpoint (l := l) σ).region ↔
      (A, k, r) ∈ l.transitionBox ∧ l.ζ A r ≤ l.ζ₀ ∧ σ.val * r = |r| := Iff.rfl

theorem mem_band_iff {σ : SideSign} :
    (A, k, r) ∈ (band i b σ).region ↔ A ∈ Icc l.aₛ (π / 2) ∧ l.ζ A r ∈ Icc l.ζ₀ l.ζ₁ ∧
      (w A, k, u r) ∈ cellBox i ∧ b.Active l A ∧ σ.val * r = |r| := by
  constructor
  · rintro ⟨⟨ht, hi⟩, hz, hb, hs⟩
    exact ⟨ht.1, hz, hi, hb, hs⟩
  · rintro ⟨ha, hz, hi, hb, hs⟩
    exact ⟨mem_truncatedCell_of_ζ₀_le ha hz.1 hi, hz, hb, hs⟩

theorem mem_core_iff :
    (A, k, r) ∈ (core i).region ↔
      A ∈ Icc l.aₛ (π / 2) ∧ l.ζ₁ ≤ l.ζ A r ∧ (w A, k, u r) ∈ cellBox i := by
  constructor
  · rintro ⟨⟨ht, hi⟩, hz⟩
    exact ⟨ht.1, hz, hi⟩
  · rintro ⟨ha, hz, hi⟩
    exact ⟨mem_truncatedCell_of_ζ₀_le ha (l.ζ₀_lt_ζ₁.le.trans hz) hi, hz⟩

theorem region_subset (p : TransitionPiece l) : p.region ⊆ l.transitionBox := by
  intro X h
  cases p with
  | endpoint σ => exact h.1
  | band i b σ | core i => exact l.truncatedBox_subset_transitionBox h.1.1

private theorem isClosed_sign (σ : SideSign) :
    IsClosed {X : Triple | σ.val * X.2.2 = |X.2.2|} :=
  isClosed_eq (by fun_prop) (by fun_prop)

private theorem isClosed_active (l : Level) (b : CutoffBranch) :
    IsClosed {X : Triple | b.Active l X.1} := by
  cases b with
  | sine => exact isClosed_le (continuous_sin.comp continuous_fst) continuous_const
  | cap => exact isClosed_le continuous_const (continuous_sin.comp continuous_fst)

theorem isClosed_region (p : TransitionPiece l) : IsClosed p.region := by
  cases p with
  | endpoint σ =>
    exact l.isClosed_transitionBox.inter
      ((isClosed_le l.continuous_ζ continuous_const).inter (isClosed_sign σ))
  | band i b σ =>
    exact (isClosed_truncatedCell i).inter
      ((isClosed_Icc.preimage l.continuous_ζ).inter ((isClosed_active l b).inter (isClosed_sign σ)))
  | core i => exact (isClosed_truncatedCell i).inter (isClosed_le continuous_const l.continuous_ζ)

theorem exists_mem_region (hX : X ∈ l.transitionBox) : ∃ p : TransitionPiece l, X ∈ p.region := by
  rcases le_total (l.ζ X.1 X.2.2) l.ζ₀ with he | he
  · have hs := l.isSign_sign_of_ζ_le_ζ₁ hX.1 (he.trans l.ζ₀_lt_ζ₁.le)
    exact ⟨endpoint ⟨_, hs⟩, hX, he, sign_mul_self _⟩
  obtain ⟨i, hi⟩ := l.exists_mem_truncatedCell hX he
  rcases le_total l.ζ₁ (l.ζ X.1 X.2.2) with hc | hc
  · exact ⟨core i, hi, hc⟩
  obtain ⟨b, hb⟩ := CutoffBranch.exists_active l X.1
  exact ⟨band i b ⟨_, l.isSign_sign_of_ζ_le_ζ₁ hX.1 hc⟩, hi, ⟨he, hc⟩, hb, sign_mul_self _⟩

theorem eqOn_formula (p : TransitionPiece l) (F : Nodal l) (V : ℝ) :
    EqOn (onTriple (transitionF F V)) (onTriple (p.formula F V)) p.region := by
  rintro ⟨A, k, r⟩ h
  cases p with
  | endpoint σ =>
    obtain ⟨hX, hz, hs⟩ := mem_endpoint_iff.mp h
    exact transitionF_eq_endpointD F V k hX.1 hz hs
  | band i b σ =>
    obtain ⟨ha, hz, hi, hb, hs⟩ := mem_band_iff.mp h
    exact transitionF_eq_bandF F V ha hz hi hb hs
  | core i =>
    obtain ⟨_, hz, hi⟩ := mem_core_iff.mp h
    exact transitionF_eq_cellE F V hz hi

theorem contDiffAt_formula (p : TransitionPiece l) (F : Nodal l) (V : ℝ) (hX : X ∈ p.region) :
    ContDiffAt ℝ ∞ (onTriple (p.formula F V)) X := by
  cases p with
  | endpoint σ => exact (l.contDiff_endpointD V σ).contDiffAt
  | band i b σ =>
    obtain ⟨⟨ht, _⟩, hz, hb, hs⟩ := hX
    exact contDiffAt_bandF F V i ht hz.1 hb hs
  | core i => exact contDiffAt_cellE F i hX.1.1

end TransitionPiece

end DelaunayDirect.WeakPrice.Repair
