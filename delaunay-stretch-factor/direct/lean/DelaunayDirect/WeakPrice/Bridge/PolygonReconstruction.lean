module

public import DelaunayDirect.WeakPrice.Repair.RepairedReading
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonReading

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped ContDiff

variable {l : Level} {R : Rounding l} {F : Nodal l} {V : ℝ} {q : Triple}
variable {T k Z P : ℝ} {g : Reading} {J : Jet}

def formulaAngle (T : ℝ) : ℝ := π / 2 - 2 * arctan (r T)

theorem hasDerivAt_formulaAngle (T : ℝ) :
    HasDerivAt formulaAngle (-2 / lambda T) T := by
  refine (((hasDerivAt_r T).arctan.const_mul 2).const_sub (π / 2)).congr_deriv ?_
  rw [one_add_r_sq]
  ring

def readingFormula (g : Reading) : Reading := fun T k Z =>
  (k + g (formulaAngle T) k (r Z)) / 2

theorem contDiffAt_readingFormula (ht : q.1 ∈ Icc 0 1)
    (hg : ContDiffAt ℝ ∞ (onTriple g) (readingChart q)) :
    ContDiffAt ℝ ∞ (onTriple (readingFormula g)) q := by
  let χ : Triple → Triple := fun y => (formulaAngle y.1, y.2.1, r y.2.2)
  have hχ : ContDiff ℝ ∞ χ := by
    have ha : ContDiff ℝ ∞ (fun y : Triple => arctan (r y.1)) :=
      ContDiff.arctan (by unfold r; fun_prop)
    exact (contDiff_const.sub (contDiff_const.mul ha)).prodMk
      (contDiff_snd.fst.prodMk (by unfold r; fun_prop))
  have he : readingChart q = χ q := by rw [readingChart, a_eq_arctan ht]; rfl
  rw [he] at hg
  exact (contDiffAt_snd.fst.add (hg.comp q hχ.contDiffAt)).div_const 2

theorem HasJet.readingFormula (h : HasJet g (a T) k (r Z) J) (ht : T ∈ Icc 0 1) :
    HasJet (Repair.readingFormula g) T k Z (readingJet T k J) := by
  rw [show a T = formulaAngle T from a_eq_arctan ht] at h
  refine ⟨by rw [Repair.readingFormula, h.value]; rfl, ?_, ?_, ?_⟩
  · refine (((h.first.comp T (hasDerivAt_formulaAngle T)).const_add k).div_const 2).congr_deriv ?_
    simp only [readingJet]
    ring
  · exact ((hasDerivAt_id' k).add h.second).div_const 2
  · refine (((h.third.comp Z (hasDerivAt_r Z)).const_add k).div_const 2).congr_deriv ?_
    simp only [readingJet]
    ring

theorem polygon_ℓ (T : ℝ) : UnitPolygon.ℓ T = ell T := by
  rw [UnitPolygon.ℓ, UnitPolygon.w₀, ← mul_assoc]
  rfl

theorem CenteredTests.readingJet_support
    (h : CenteredTests P (ell T) (-cosPhi T) k (r Z) J)
    (ht : T ∈ Icc 0 1) (hz : 0 ≤ Z) :
    cone (ell T * Z * J.d₃) (Bf T k Z (readingJet T k J)) ≤ ell T * Z * P := by
  have hn := h.2.2.2 (-1) isSign_neg_one
  rw [← Bf_readingJet, show 1 - -1 * r Z = 2 * Z by unfold r; ring] at hn
  have hB : Bf T k Z (readingJet T k J) ≤ ell T * Z * √(P ^ 2 - J.d₃ ^ 2) := by
    linarith only [hn]
  have hx : 0 ≤ ell T * Z := mul_nonneg (div_nonneg
    (mul_nonneg (mul_nonneg two_pos.le ht.1) (sub_nonneg.mpr ht.2)) (lambda_pos T).le) hz
  rcases hx.eq_or_lt with he | hp
  · rw [← he, zero_mul] at hB
    simp [← he, cone, max_eq_right hB]
  · exact (cone_le_iff hp ((abs_nonneg _).trans h.2.2.1)).mpr ⟨h.2.2.1, hB⟩

theorem CenteredTests.readingBounds
    (h : CenteredTests P (ell q.1) (-cosPhi q.1) q.2.1 (r q.2.2) J)
    (hq : q ∈ Q) (he : fderivJet g q = readingJet q.1 q.2.1 J) :
    UnitPolygon.ReadingBounds P q (onTriple g q) (fderiv ℝ (onTriple g) q) := by
  constructor
  · change (fderivJet g q).d₂ ∈ Icc 0 1
    rw [he]
    obtain ⟨hl, hu⟩ := abs_le.mp h.1
    simp only [readingJet, mem_Icc]
    constructor <;> linarith only [hl, hu]
  · rw [polygon_ℓ, mul_comm P]
    change cone (ell q.1 * q.2.2 * (fderivJet g q).d₃)
      (Bf q.1 q.2.1 q.2.2 (fderivJet g q)) ≤ _
    rw [he]
    exact h.readingJet_support hq.1 hq.2.2.1

namespace FullPiece

def readingRegion (p : FullPiece l) : Set Triple := Q ∩ readingChart ⁻¹' p.region

theorem isClosed_readingRegion (p : FullPiece l) : IsClosed p.readingRegion :=
  lipschitzOnWith_readingChart.continuousOn.preimage_isClosed_of_isClosed
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)) p.isClosed_region

theorem iUnion_readingRegion (l : Level) :
    (⋃ p : FullPiece l, p.readingRegion) = UnitPolygon.readingBox := by
  refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun q hq => ?_
  obtain ⟨p, hp⟩ := exists_mem_region l (readingChart_mapsTo_centeredBox hq)
  exact mem_iUnion.mpr ⟨p, hq, hp⟩

theorem eqOn_readingFormula (p : FullPiece l) (hF : Feasible R F V) :
    EqOn (onTriple (readingFormula (p.formula F V)))
      (UnitPolygon.readingAt (repairedReading F V)) p.readingRegion := by
  intro q hq
  have he := p.eqOn_formula hF (show readingChart q ∈ p.region from hq.2)
  simp only [onTriple, readingChart] at he
  rw [onTriple, readingFormula, UnitPolygon.readingAt, repairedReading, he,
    a_eq_arctan hq.1.1]
  rfl

theorem contDiffAt_readingFormula (p : FullPiece l) (F : Nodal l) (V : ℝ)
    (hq : q ∈ p.readingRegion) :
    ContDiffAt ℝ ∞ (onTriple (readingFormula (p.formula F V))) q :=
  Repair.contDiffAt_readingFormula hq.1.1 (p.contDiffAt_formula F V hq.2)

theorem fderivJet_readingFormula (p : FullPiece l) (F : Nodal l) (V : ℝ)
    (hq : q ∈ p.readingRegion) :
    fderivJet (readingFormula (p.formula F V)) q =
      readingJet q.1 q.2.1 (jetAt (p.formula F V) (readingChart q)) := by
  have hd := (p.contDiffAt_readingFormula F V hq).differentiableAt (by simp)
  have hj := p.hasJet_formula F V (show (a q.1, q.2.1, r q.2.2) ∈ p.region from hq.2)
  exact (hasJet_fderivJet hd).jet_eq.symm.trans (hj.readingFormula hq.1.1).jet_eq

theorem readingBounds (p : FullPiece l) (hF : Feasible R F V) (hq : q ∈ p.readingRegion) :
    UnitPolygon.ReadingBounds (V + 3 * l.ε) q (UnitPolygon.readingAt (repairedReading F V) q)
      (fderiv ℝ (onTriple (readingFormula (p.formula F V))) q) := by
  rw [← p.eqOn_readingFormula hF hq]
  have hc := ((hF.repairedReading_tests hq.1).2 p hq.2).2.2.1
  exact hc.readingBounds hq.1 (p.fderivJet_readingFormula F V hq)

theorem isReadingPiece (p : FullPiece l) (hF : Feasible R F V) :
    UnitPolygon.IsReadingPiece (V + 3 * l.ε) (repairedReading F V) p.readingRegion where
  closed := p.isClosed_readingRegion
  formula q hq :=
    ⟨_, _, (p.eqOn_readingFormula hF).eventuallyEq_nhdsWithin,
      ((p.contDiffAt_readingFormula F V hq).differentiableAt (by simp)).hasFDerivAt,
      fun _ => p.readingBounds hF hq⟩

end FullPiece

theorem Feasible.isReconstructedReading (hF : Feasible R F V) :
    UnitPolygon.IsReconstructedReading (V + 3 * l.ε) (repairedReading F V) where
  lipschitz := ⟨_, hF.lipschitzOnWith_repairedReading⟩
  endpoints := fun _ _ _ _ => repairedReading_ends F V _ _
  reverse := fun _ _ _ _ _ _ => hF.repairedReading_reverse _ _ _
  mono_t := fun _ _ hk hz => hF.monotoneOn_repairedReading_angle hk hz
  cover := by
    let e := (Fintype.equivFin (FullPiece l)).symm
    refine ⟨_, fun i => (e i).readingRegion, fun i => (e i).isReadingPiece hF, ?_⟩
    rw [e.surjective.iUnion_comp FullPiece.readingRegion, FullPiece.iUnion_readingRegion]

end DelaunayDirect.WeakPrice.Repair
