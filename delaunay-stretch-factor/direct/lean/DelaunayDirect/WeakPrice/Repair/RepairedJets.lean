module

public import DelaunayDirect.WeakPrice.Repair.CoordinateSecants
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Filter MeasureTheory Real Set
open scoped Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Finite ι] {S : ι → Set E} {f : E → ℝ} {g : ι → E → ℝ} {x : E}

theorem exists_fderiv_apply_eq_of_finite_closed_cover (hclosed : ∀ i, IsClosed (S i))
    (hcover : ∀ᶠ y in 𝓝 x, ∃ i, y ∈ S i) (heq : ∀ i, EqOn f (g i) (S i))
    (hf : DifferentiableAt ℝ f x) (hg : ∀ i, x ∈ S i → DifferentiableAt ℝ (g i) x) (v : E) :
    ∃ i, x ∈ S i ∧ fderiv ℝ f x v = fderiv ℝ (g i) x v := by
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨i, hi⟩ := frequently_exists.mp (ht.eventually hcover).frequently
  have hx := (hclosed i).mem_of_frequently_of_tendsto hi ht
  refine ⟨i, hx, tendsto_nhds_unique_of_frequently_eq
    (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
    ((hg i hx).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right ?_⟩
  exact hi.mono fun t h => by rw [heq i h, heq i hx]

theorem exists_fderiv_eq_of_finite_closed_cover (hclosed : ∀ i, IsClosed (S i))
    (hcover : ∀ᶠ y in 𝓝 x, ∃ i, y ∈ S i) (heq : ∀ i, EqOn f (g i) (S i))
    (hf : DifferentiableAt ℝ f x) (hg : ∀ i, x ∈ S i → DifferentiableAt ℝ (g i) x) :
    ∃ i, x ∈ S i ∧ fderiv ℝ f x = fderiv ℝ (g i) x := by
  by_contra! hne
  let D (i : {i // x ∈ S i}) : Module.Dual ℝ E :=
    (fderiv ℝ f x).toLinearMap - (fderiv ℝ (g i) x).toLinearMap
  have hD (i : {i // x ∈ S i}) : ∃ v, D i v ≠ 0 := by
    by_contra! h
    exact hne i i.property (ContinuousLinearMap.ext fun v => sub_eq_zero.mp (h v))
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists D hD
  obtain ⟨i, hi, he⟩ := exists_fderiv_apply_eq_of_finite_closed_cover hclosed hcover heq hf hg v
  exact hv ⟨i, hi⟩ (sub_eq_zero.mpr he)

end

variable {l : Level} {R : Rounding l} {F : Nodal l} {V : ℝ} {X : Triple}

theorem jetAt_eq_of_fderiv_eq {f g : Reading}
    (hf : DifferentiableAt ℝ (onTriple f) X) (hg : DifferentiableAt ℝ (onTriple g) X)
    (he : onTriple f X = onTriple g X)
    (hd : fderiv ℝ (onTriple f) X = fderiv ℝ (onTriple g) X) :
    jetAt f X = jetAt g X := by
  rw [jetAt, jetAt, (hasJet_fderivJet hf).jet_eq, (hasJet_fderivJet hg).jet_eq]
  simp only [fderivJet, he, hd]

theorem Feasible.exists_repairedH_fderiv_eq (hF : Feasible R F V) (hX : X ∈ interior centeredBox)
    (hd : DifferentiableAt ℝ (onTriple (repairedH F V)) X) :
    ∃ p : FullPiece l, X ∈ p.region ∧
      fderiv ℝ (onTriple (repairedH F V)) X = fderiv ℝ (onTriple (p.formula F V)) X := by
  refine exists_fderiv_eq_of_finite_closed_cover FullPiece.isClosed_region ?_
    (fun p => p.eqOn_formula hF) hd (fun p hp => (p.contDiffAt_formula F V hp).differentiableAt
      (by simp))
  filter_upwards [mem_interior_iff_mem_nhds.mp hX] with Y hY using FullPiece.exists_mem_region l hY

theorem Feasible.exists_repairedH_jet_eq (hF : Feasible R F V) (hX : X ∈ interior centeredBox)
    (hd : DifferentiableAt ℝ (onTriple (repairedH F V)) X) :
    ∃ p : FullPiece l, X ∈ p.region ∧ jetAt (repairedH F V) X = jetAt (p.formula F V) X := by
  obtain ⟨p, hp, he⟩ := hF.exists_repairedH_fderiv_eq hX hd
  exact ⟨p, hp, jetAt_eq_of_fderiv_eq hd ((p.contDiffAt_formula F V hp).differentiableAt
    (by simp)) (p.eqOn_formula hF hp) he⟩

theorem Feasible.repairedH_tests_of_differentiableAt (hF : Feasible R F V)
    (hX : X ∈ interior centeredBox) (hd : DifferentiableAt ℝ (onTriple (repairedH F V)) X) :
    let J := jetAt (repairedH F V) X
    HasJet (repairedH F V) X.1 X.2.1 X.2.2 J ∧
      CenteredTests (V + 3 * l.ε) (sin X.1) (cos X.1) X.2.1 X.2.2 J ∧
      |J.d₁| ≤ l.B + 2 + 22 * l.μ / l.s + 10 * l.s ∧ |J.d₁| ≤ 2 * l.B := by
  refine ⟨?_, ?_⟩
  · have hj := hasJet_fderivJet hd
    rw [jetAt, hj.jet_eq]
    exact hj
  · obtain ⟨p, hp, he⟩ := hF.exists_repairedH_jet_eq hX hd
    rw [he]
    exact ⟨p.formula_tests hF hp, p.abs_d₁_formula_le hF hp, p.abs_d₁_formula_le_two_mul_B hF hp⟩

theorem isClosed_centeredBox : IsClosed centeredBox :=
  isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)

theorem interior_centeredBox : interior centeredBox = Ioo 0 π ×ˢ Ioo (-1) 1 ×ˢ Ioo (-1) 1 := by
  simp only [centeredBox, interior_prod_eq, interior_Icc]

theorem interior_centeredBox_ae_eq : interior centeredBox =ᵐ[volume] centeredBox := by
  rw [interior_centeredBox, centeredBox]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)

theorem ae_mem_interior_centeredBox : ∀ᵐ X ∂volume.restrict centeredBox, X ∈ interior centeredBox := by
  rw [← Measure.restrict_congr_set interior_centeredBox_ae_eq]
  exact ae_restrict_mem isOpen_interior.measurableSet

theorem Feasible.ae_differentiableAt_repairedH (hF : Feasible R F V) :
    ∀ᵐ X ∂volume.restrict centeredBox, DifferentiableAt ℝ (onTriple (repairedH F V)) X := by
  have := volume_triple_isAddHaarMeasure
  filter_upwards [hF.lipschitzOnWith_repairedH.ae_differentiableWithinAt
    isClosed_centeredBox.measurableSet, ae_mem_interior_centeredBox] with X hd hX
  exact hd.differentiableAt (mem_interior_iff_mem_nhds.mp hX)

theorem Feasible.ae_repairedH_tests (hF : Feasible R F V) :
    ∀ᵐ X ∂volume.restrict centeredBox,
      let J := jetAt (repairedH F V) X
      HasJet (repairedH F V) X.1 X.2.1 X.2.2 J ∧
        CenteredTests (V + 3 * l.ε) (sin X.1) (cos X.1) X.2.1 X.2.2 J ∧
        |J.d₁| ≤ l.B + 2 + 22 * l.μ / l.s + 10 * l.s ∧ |J.d₁| ≤ 2 * l.B := by
  filter_upwards [ae_mem_interior_centeredBox, hF.ae_differentiableAt_repairedH] with X hX hd
  exact hF.repairedH_tests_of_differentiableAt hX hd

end DelaunayDirect.WeakPrice.Repair
