module

public import DelaunayDirect.WeakPrice.IntegratedErrors.TestConvergence
import Mathlib.Analysis.Convex.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set Filter MeasureTheory
open scoped Topology

variable {K C : Set Params} {g ψ : Params → ℝ}

theorem tendsto_integral_cutoff_pow_mul (hg : IntegrableOn g K)
    (hC : MeasurableSet C) (hCK : C ⊆ K) (hψ : Continuous ψ)
    (hb : ∀ P, ψ P ∈ Icc 0 1) (hone : ∀ P, P ∈ C ↔ ψ P = 1) :
    Tendsto (fun n : ℕ => ∫ P in K, ψ P ^ n * g P) atTop (𝓝 (∫ P in C, g P)) := by
  have ht : Tendsto (fun n : ℕ => ∫ P in K, ψ P ^ n * g P) atTop
      (𝓝 (∫ P in K, C.indicator g P)) := by
    refine tendsto_integral_of_dominated_convergence (fun P => ‖g P‖) ?_
      hg.integrable.norm ?_ ?_
    · exact fun n => (hψ.pow n).aestronglyMeasurable.fun_mul hg.integrable.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun P => ?_
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (hb P).1 n)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hb P).1 (hb P).2)
    · refine ae_of_all _ fun P => ?_
      by_cases hP : P ∈ C
      · simp only [indicator_of_mem hP, (hone P).mp hP, one_pow, one_mul]
        exact tendsto_const_nhds
      · have hlt := (hb P).2.lt_of_ne (mt (hone P).mpr hP)
        rw [indicator_of_notMem hP]
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (hb P).1 hlt).mul_const (g P)
  rwa [setIntegral_indicator hC, inter_eq_self_of_subset_right hCK] at ht

theorem integral_compact_nonpos_of_test_integrals_nonpos (hg : IntegrableOn g K)
    (htest : ∀ ψ : Params → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ interior K →
      (∀ P, 0 ≤ ψ P) → (∫ P in K, ψ P * g P) ≤ 0)
    (hC : IsCompact C) (hs : C ⊆ interior K) : (∫ P in C, g P) ≤ 0 := by
  obtain ⟨U, hU, hCU, hUK⟩ := normal_exists_closure_subset hC.isClosed isOpen_interior hs
  obtain ⟨ψ, hψ, hr, he, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hC.isClosed hCU
  have hb := range_subset_iff.mp hr
  have hd : ContDiff ℝ 1 ψ := hψ.of_le (WithTop.coe_le_coe.mpr le_top)
  refine le_of_tendsto (tendsto_integral_cutoff_pow_mul hg hC.measurableSet
    (hs.trans interior_subset) hd.continuous hb hone) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine htest _ (hd.pow n) ?_ fun P => pow_nonneg (hb P).1 n
  rwa [tsupport, Function.support_pow _ hn.ne', he]

theorem ae_nonpos_of_integral_nonpos_on_compacts (hK : MeasurableSet K)
    (hg : IntegrableOn g K) (h : ∀ C ⊆ K, IsCompact C → (∫ P in C, g P) ≤ 0) :
    ∀ᵐ P ∂volume.restrict K, g P ≤ 0 := by
  rw [ae_iff]
  simp only [not_le]
  obtain ⟨s, hs, hm, he⟩ := (nullMeasurableSet_lt (f := fun _ => (0 : ℝ))
    aemeasurable_const hg.integrable.aemeasurable).exists_measurable_subset_ae_eq
  rw [← measure_congr he, Measure.restrict_apply hm]
  by_contra hne
  obtain ⟨C, hC, hc, hpos⟩ := (hm.inter hK).exists_lt_isCompact (pos_iff_ne_zero.mpr hne)
  have hCK : C ⊆ K := hC.trans inter_subset_right
  have hgt : ∀ P ∈ C, 0 < g P := fun _ hP => hs (hC hP).1
  have hn : 0 ≤ᵐ[volume.restrict C] g :=
    (ae_restrict_mem hc.measurableSet).mono fun P hP => (hgt P hP).le
  apply (h C hCK hc).not_gt
  refine (setIntegral_pos_iff_support_of_nonneg_ae hn (hg.mono_set hCK)).mpr ?_
  exact hpos.trans_le (measure_mono fun P hP => ⟨(hgt P hP).ne', hP⟩)

variable {a b : ℝ}

theorem Icc_prod_transverseBox_ae_eq_interior (a b : ℝ) :
    Icc a b ×ˢ transverseBox =ᵐ[volume] interior (Icc a b ×ˢ transverseBox) := by
  have hc : Convex ℝ (Icc a b ×ˢ transverseBox) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  exact (interior_ae_eq_of_null_frontier (hc.addHaar_frontier
    (volume.prod (volume.prod volume)))).symm

theorem ae_nonpos_on_strip_of_test_integrals_nonpos (hg : IntegrableOn g (Icc a b ×ˢ transverseBox))
    (htest : ∀ ψ : Params → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ interior (Icc a b ×ˢ transverseBox) →
      (∀ P, 0 ≤ ψ P) → (∫ P in Icc a b ×ˢ transverseBox, ψ P * g P) ≤ 0) :
    ∀ᵐ P ∂volume.restrict (Icc a b ×ˢ transverseBox), g P ≤ 0 := by
  rw [Measure.restrict_congr_set (Icc_prod_transverseBox_ae_eq_interior a b)]
  exact ae_nonpos_of_integral_nonpos_on_compacts isOpen_interior.measurableSet
    (hg.mono_set interior_subset) fun _ hs hc =>
      integral_compact_nonpos_of_test_integrals_nonpos hg htest hc hs

theorem ae_nonpos_on_strip_of_test_integrals_Q_nonpos (ha : 0 ≤ a) (hb : b ≤ 1)
    (hg : IntegrableOn g (Icc a b ×ˢ transverseBox))
    (htest : ∀ ψ : Params → ℝ, ContDiff ℝ 1 ψ →
      Function.support ψ ⊆ Ioo a b ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1 →
      (∀ P ∈ Q, 0 ≤ ψ P) → (∫ P in Q, ψ P * g P) ≤ 0) :
    ∀ᵐ P ∂volume.restrict (Icc a b ×ˢ transverseBox), g P ≤ 0 := by
  refine ae_nonpos_on_strip_of_test_integrals_nonpos hg fun ψ hψ hs h₀ => ?_
  have hs' := (subset_tsupport ψ).trans hs
  simp only [transverseBox, interior_prod_eq, interior_Icc] at hs'
  rw [← integral_mul_Q_eq_strip ha hb hs' g]
  exact htest ψ hψ hs' (fun P _ => h₀ P)

variable {f : Params → ℝ}

theorem integrableOn_readingH_of_locallyLipschitzOn (hI : Icc a b ⊆ Ioo (0 : ℝ) 1)
    (hl : LocallyLipschitzOn angularStrip f) (v : ℝ × ℝ) (V : ℝ) :
    IntegrableOn (readingH v f V) (Icc a b ×ˢ transverseBox) := by
  have hc : ContinuousOn f (Icc a b ×ˢ transverseBox) :=
    hl.continuousOn.mono (prod_mono hI Subset.rfl)
  obtain ⟨ht, hk, hz⟩ := integrableOn_partials_of_locallyLipschitzOn hI hl
  exact integrableOn_readingH_of_partials isCompact_Icc_prod_transverseBox
    (hc.integrableOn_compact isCompact_Icc_prod_transverseBox) ht hk hz v V

namespace Trial.Feasible

variable {ι : Type*} {L : Filter ι} [L.NeBot] {m : ι → ℕ} {p : ∀ i, Trial (m i)}
  (hp : ∀ᶠ i in L, (p i).Feasible)
  (hf : TendstoLocallyUniformlyOn (fun i => (p i).interpolant) f L angularStrip)
  (hl : LocallyLipschitzOn angularStrip f)
  (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
  (hA : Tendsto (fun i => A (p i).interpolant (p i).V) L (𝓝 0))

include hp hf hl ha hab hb hA

theorem ae_readingH_limit_nonpos_strip {V : ℝ} (hV : Tendsto (fun i => (p i).V) L (𝓝 V))
    {v : ℝ × ℝ} (hv : v ∈ upperSemicircle) :
    ∀ᵐ P ∂volume.restrict (Icc a b ×ˢ transverseBox), readingH v f V P ≤ 0 := by
  refine ae_nonpos_on_strip_of_test_integrals_Q_nonpos ha.le hb.le
    (integrableOn_readingH_of_locallyLipschitzOn (Icc_subset_Ioo ha hb) hl v V) ?_
  exact fun _ hψ hs h₀ =>
    integral_mul_readingH_limit_nonpos hp hf hl ha hab hb hψ hs hA h₀ hV hv

theorem ae_neg_dt_limit_nonpos_strip :
    ∀ᵐ P ∂volume.restrict (Icc a b ×ˢ transverseBox), -dt f P ≤ 0 := by
  have ht := (integrableOn_partials_of_locallyLipschitzOn (Icc_subset_Ioo ha hb) hl).1
  refine ae_nonpos_on_strip_of_test_integrals_Q_nonpos ha.le hb.le ht.neg ?_
  exact fun _ hψ hs h₀ =>
    integral_mul_neg_dt_limit_nonpos hp hf hl ha hab hb hψ hs hA h₀

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
