module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.InverseJacobian
import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Function MeasureTheory

variable {b : ℕ} {p : Center} {V y : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {F : State → ℝ}

theorem isCompact_valueBox (b : ℕ) : IsCompact (valueBox b) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem isCompact_enlargedBox (b : ℕ) (p : Center) : IsCompact (enlargedBox b p) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem integrableOn_valueAt (hq : CoreValueSpec b V Q) :
    IntegrableOn (valueAt Q) (valueBox b) := by
  have hs := (isCompact_valueBox b).measurableSet
  have hm : AEMeasurable (valueAt Q) (volume.restrict (valueBox b)) :=
    aemeasurable_restrict_of_measurable_subtype hs hq.measurable
  refine IntegrableOn.of_bound (isCompact_valueBox b).measure_lt_top hm.aestronglyMeasurable 2
    (ae_restrict_of_forall_mem hs fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact hq.bound hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

theorem continuousOn_inverseStep (hb : 32 ≤ b) (hp : p ∈ centerBox b) (y : ℝ) :
    ContinuousOn (inverseStep y) (enlargedBox b p) :=
  fun _ hx => (differentiableAt_inverseStep hb hp y hx).continuousAt.continuousWithinAt

theorem continuousOn_J_stepSize (hb : 32 ≤ b) (hp : p ∈ centerBox b) :
    ContinuousOn (fun x : State => J (stepSize x.1) x.2.1) (enlargedBox b p) := by
  have hl : Continuous lam := by unfold lam; fun_prop
  have hn := hl.comp_continuousOn (continuousOn_inverseStep hb hp 0).snd.fst
  have hd : Continuous (fun x : State => lam x.2.1 * Aminus (stepSize x.1) x.2.1 ^ 2) := by
    unfold Aminus Dₕ ℓ w₀ c₀ stepSize
    fun_prop (disch := intro x; exact (lam_pos _).ne')
  exact hn.div hd.continuousOn fun x hx =>
    (inverse_denominators hb hp hx (right_mem_Icc.mpr (stepSize_pos x.1).le)).2.2.2.ne'

theorem integrableOn_mul_pullback (hb : 32 ≤ b) (hp : p ∈ centerBox b) (y : ℝ)
    (hF : IntegrableOn F (enlargedBox b p)) :
    IntegrableOn (fun x => F x * (J (stepSize x.1) x.2.1 * Ψ b p (inverseStep y x)))
      (enlargedBox b p) :=
  hF.mul_continuousOn ((continuousOn_J_stepSize hb hp).fun_mul
    ((Ψ_contDiff b p).continuous.comp_continuousOn (continuousOn_inverseStep hb hp y)))
    (isCompact_enlargedBox b p)

theorem integrable_mul_Ψ (hF : IntegrableOn F (enlargedBox b p)) :
    Integrable (fun x => F x * Ψ b p x) :=
  (integrableOn_iff_integrable_of_support_subset ((support_mul_subset_right F (Ψ b p)).trans
    (Ψ_support.trans testBox_subset_enlargedBox))).mp
    (hF.mul_continuousOn (Ψ_contDiff b p).continuous.continuousOn (isCompact_enlargedBox b p))

theorem integral_mul_Ψ_eq_setIntegral {s : Set State} (hs : testBox b p ⊆ s) (F : State → ℝ) :
    (∫ x, F x * Ψ b p x) = ∫ x in s, F x * Ψ b p x := by
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [notMem_support.mp (show x ∉ support (Ψ b p) from fun h => hx (hs (Ψ_support h))), mul_zero]

theorem change_of_variables_forwardStep (hb : 32 ≤ b) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b)
    (hF : IntegrableOn F (enlargedBox b p)) :
    Integrable (fun x => F (forwardStep y x) * Ψ b p x) ∧
    (∫ x, F (forwardStep y x) * Ψ b p x) =
      ∫ x in enlargedBox b p, F x * (J (stepSize x.1) x.2.1 * Ψ b p (inverseStep y x)) := by
  have : Measure.IsAddHaarMeasure (volume : Measure State) := by
    simp only [State, Measure.volume_eq_prod]
    apply Measure.prod.instIsAddHaarMeasure
  let g (x : State) := F (forwardStep y x) * Ψ b p x
  have hs := (isCompact_enlargedBox b p).measurableSet
  have hd := hasFDerivWithinAt_inverseStep hb hp y
  have hi := (forwardStep_inverseStep hb hp y).injOn
  have him := testBox_subset_inverseStep_image hb hp hy
  have he : EqOn (fun x => |(fderiv ℝ (inverseStep y) x).det| • g (inverseStep y x))
      (fun x => F x * (J (stepSize x.1) x.2.1 * Ψ b p (inverseStep y x))) (enlargedBox b p) := by
    intro x hx
    simp only [g, abs_det_fderiv_inverseStep hb hp y hx, smul_eq_mul,
      forwardStep_inverseStep hb hp y hx]
    exact mul_left_comm _ _ _
  constructor
  · have hsup : support g ⊆ inverseStep y '' enlargedBox b p :=
      (support_mul_subset_right (F ∘ forwardStep y) (Ψ b p)).trans (Ψ_support.trans him)
    apply (integrableOn_iff_integrable_of_support_subset hsup).mp
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd hi g).mpr
    exact (integrableOn_mul_pullback hb hp y hF).congr_fun he.symm hs
  · exact (integral_mul_Ψ_eq_setIntegral him (F ∘ forwardStep y)).trans
      ((integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hi g).trans
        (setIntegral_congr_fun hs he))

theorem inv_stepSize (σ : ℝ) : (stepSize σ)⁻¹ = exp σ := by
  rw [stepSize, exp_neg, inv_inv]

theorem integrableOn_exp_mul_valueAt (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) :
    IntegrableOn (fun x : State => exp x.1 * valueAt Q x) (enlargedBox b p) :=
  IntegrableOn.continuousOn_mul (continuous_exp.comp continuous_fst).continuousOn
    ((integrableOn_valueAt hq).mono_set (enlargedBox_subset_valueBox hb hp))
    (isCompact_enlargedBox b p)

theorem integrable_weighted_one_triangle (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) :
    Integrable (fun x => (exp (forwardStep y x).1 * valueAt Q (forwardStep y x) -
      exp x.1 * valueAt Q x) * Ψ b p x) := by
  have hF := integrableOn_exp_mul_valueAt hq hb hp
  simp only [sub_mul]
  exact (change_of_variables_forwardStep hb hp hy hF).1.sub (integrable_mul_Ψ hF)

theorem integrableOn_density_difference (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (y : ℝ) :
    IntegrableOn (fun x => valueAt Q x * (stepSize x.1)⁻¹ *
      (J (stepSize x.1) x.2.1 * Ψ b p (inverseStep y x) - Ψ b p x)) (enlargedBox b p) := by
  have hF := integrableOn_exp_mul_valueAt hq hb hp
  simp only [inv_stepSize, mul_comm (valueAt Q _) (exp _), mul_sub]
  exact (integrableOn_mul_pullback hb hp y hF).sub (integrable_mul_Ψ hF).integrableOn

theorem integral_weighted_one_triangle_eq (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) :
    (∫ x, (exp (forwardStep y x).1 * valueAt Q (forwardStep y x) -
      exp x.1 * valueAt Q x) * Ψ b p x) =
    ∫ x in enlargedBox b p, valueAt Q x * (stepSize x.1)⁻¹ *
      (J (stepSize x.1) x.2.1 * Ψ b p (inverseStep y x) - Ψ b p x) := by
  have hF := integrableOn_exp_mul_valueAt hq hb hp
  obtain ⟨hout, he⟩ := change_of_variables_forwardStep hb hp hy hF
  have hin := integrable_mul_Ψ hF
  have hpull := integrableOn_mul_pullback hb hp y hF
  simp only [sub_mul]
  rw [integral_sub hout hin, he,
    integral_mul_Ψ_eq_setIntegral testBox_subset_enlargedBox (fun x => exp x.1 * valueAt Q x),
    ← integral_sub hpull hin.integrableOn]
  refine setIntegral_congr_fun (isCompact_enlargedBox b p).measurableSet fun x _ => ?_
  rw [← mul_sub, inv_stepSize, mul_comm (valueAt Q x) (exp x.1)]

theorem integrable_weighted_travelBound (b : ℕ) (p : Center) (V y : ℝ) :
    Integrable (fun x : State =>
      (V * travelBound y x.1 x.2.1 x.2.2.2 + 4 * exp x.1 / H₀ b) * Ψ b p x) := by
  apply integrable_mul_Ψ
  apply ContinuousOn.integrableOn_compact (isCompact_enlargedBox b p)
  apply Continuous.continuousOn
  unfold travelBound stepSize ℓ w₀ lam
  fun_prop (disch := intro x; exact (lam_pos _).ne')

theorem integral_density_difference_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) :
    (∫ x in enlargedBox b p, valueAt Q x * (stepSize x.1)⁻¹ *
      (J (stepSize x.1) x.2.1 * Ψ b p (inverseStep y x) - Ψ b p x)) ≤
    ∫ x : State, (V * travelBound y x.1 x.2.1 x.2.2.2 + 4 * exp x.1 / H₀ b) * Ψ b p x := by
  rw [← integral_weighted_one_triangle_eq hq hb hp hy]
  exact integral_mono (integrable_weighted_one_triangle hq hb hp hy)
    (integrable_weighted_travelBound b p V y) (weighted_one_triangle hq hb hp hy)

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
