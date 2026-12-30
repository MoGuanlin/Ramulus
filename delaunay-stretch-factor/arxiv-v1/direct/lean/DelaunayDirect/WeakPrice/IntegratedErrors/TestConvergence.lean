module

public import DelaunayDirect.WeakPrice.IntegratedErrors.TestCoefficients
public import DelaunayDirect.WeakPrice.IntegratedErrors.ResidualTests
public import DelaunayDirect.WeakPrice.IntegratedErrors.StripLimit
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set Filter MeasureTheory
open scoped Topology

variable {ι : Type*} {L : Filter ι} {m : ι → ℕ} {p : ∀ i, Trial (m i)}
  {f ψ : Params → ℝ} {V a b : ℝ}

theorem tendsto_integral_mul_interpolant {K : Set Params} {g : Params → ℝ}
    (hf : TendstoLocallyUniformlyOn (fun i => (p i).interpolant) f L angularStrip)
    (hK : IsCompact K) (hs : K ⊆ angularStrip) (hc : ContinuousOn f K)
    (hg : IntegrableOn g K) :
    Tendsto (fun i => ∫ P in K, g P * (p i).interpolant P) L (𝓝 (∫ P in K, g P * f P)) := by
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hf.mono hs)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (∫ P in K, ‖g P‖)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with i hi
  rw [dist_comm, dist_eq_norm, ← integral_sub (hg.mul_continuousOn hc hK)
    (hg.mul_continuousOn (p i).continuous_interpolant.continuousOn hK)]
  refine lt_of_le_of_lt ?_ hδε
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.integrable.norm.mul_const δ) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with P hP
  rw [← mul_sub, norm_mul, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hi P hP).le (norm_nonneg _)

theorem integral_mul_Q_eq_strip (ha : 0 ≤ a) (hb : b ≤ 1)
    (hs : Function.support ψ ⊆ Ioo a b ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1) (g : Params → ℝ) :
    (∫ P in Q, ψ P * g P) = ∫ P in Icc a b ×ˢ transverseBox, ψ P * g P := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Q
    (prod_mono (Icc_subset_Icc ha hb) Subset.rfl) ?_
  intro P hP
  have hz : ψ P = 0 := Function.notMem_support.mp fun h =>
    hP.2 ⟨Ioo_subset_Icc_self (hs h).1, hP.1.2⟩
  exact mul_eq_zero_of_left hz _

namespace Trial.Feasible

variable (hp : ∀ᶠ i in L, (p i).Feasible)
  (hf : TendstoLocallyUniformlyOn (fun i => (p i).interpolant) f L angularStrip)
  (hl : LocallyLipschitzOn angularStrip f)

include hp hf hl

section Strip

variable (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hψ : IsStripTest ψ a b)

include ha hab hb hψ

theorem tendsto_integral_mul_readingH_strip (hV : Tendsto (fun i => (p i).V) L (𝓝 V))
    (v : ℝ × ℝ) :
    Tendsto (fun i => ∫ P in Icc a b ×ˢ transverseBox,
      ψ P * readingH v (p i).interpolant (p i).V P) L
      (𝓝 (∫ P in Icc a b ×ˢ transverseBox, ψ P * readingH v f V P)) := by
  have hI := Icc_subset_Ioo ha hb
  have hK : Icc a b ×ˢ transverseBox ⊆ Q := prod_mono (Icc_subset_Icc ha.le hb.le) Subset.rfl
  obtain ⟨_, hL⟩ := exists_lipschitzOnWith_strip hI hl
  have hw := tendsto_integral_mul_interpolant hf isCompact_Icc_prod_transverseBox
    (prod_mono hI Subset.rfl) hL.continuousOn (hψ.integrableOn_valueWeight v)
  rw [hψ.integral_mul_readingH ha.le hab hb.le hL v V]
  refine (hw.sub (hV.const_mul _)).congr' ?_
  filter_upwards [hp] with i hi
  exact (hψ.integral_mul_readingH ha.le hab hb.le
    (hi.lipschitzOnWith_interpolant.mono hK) v (p i).V).symm

theorem tendsto_integral_mul_neg_dt_strip :
    Tendsto (fun i => ∫ P in Icc a b ×ˢ transverseBox, ψ P * -dt (p i).interpolant P) L
      (𝓝 (∫ P in Icc a b ×ˢ transverseBox, ψ P * -dt f P)) := by
  have hI := Icc_subset_Ioo ha hb
  have hK : Icc a b ×ˢ transverseBox ⊆ Q := prod_mono (Icc_subset_Icc ha.le hb.le) Subset.rfl
  obtain ⟨_, hL⟩ := exists_lipschitzOnWith_strip hI hl
  have hw := tendsto_integral_mul_interpolant hf isCompact_Icc_prod_transverseBox
    (prod_mono hI Subset.rfl) hL.continuousOn hψ.integrableOn_partials.1
  rw [hψ.integral_mul_neg_dt ha.le hab hb.le hL]
  refine hw.congr' ?_
  filter_upwards [hp] with i hi
  exact (hψ.integral_mul_neg_dt ha.le hab hb.le (hi.lipschitzOnWith_interpolant.mono hK)).symm

end Strip

section Supported

variable (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hψ : ContDiff ℝ 1 ψ)
  (hs : Function.support ψ ⊆ Ioo a b ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1)

include ha hab hb hψ hs

theorem tendsto_integral_mul_readingH_Q (hV : Tendsto (fun i => (p i).V) L (𝓝 V))
    (v : ℝ × ℝ) :
    Tendsto (fun i => ∫ P in Q, ψ P * readingH v (p i).interpolant (p i).V P) L
      (𝓝 (∫ P in Q, ψ P * readingH v f V P)) := by
  have ht := IsStripTest.of_support_subset hψ.contDiffOn hs
  rw [integral_mul_Q_eq_strip ha.le hb.le hs (readingH v f V)]
  exact (tendsto_integral_mul_readingH_strip hp hf hl ha hab hb ht hV v).congr fun i =>
    (integral_mul_Q_eq_strip ha.le hb.le hs (readingH v (p i).interpolant (p i).V)).symm

theorem tendsto_integral_mul_neg_dt_Q :
    Tendsto (fun i => ∫ P in Q, ψ P * -dt (p i).interpolant P) L
      (𝓝 (∫ P in Q, ψ P * -dt f P)) := by
  have ht := IsStripTest.of_support_subset hψ.contDiffOn hs
  rw [integral_mul_Q_eq_strip ha.le hb.le hs (fun P => -dt f P)]
  exact (tendsto_integral_mul_neg_dt_strip hp hf hl ha hab hb ht).congr fun i =>
    (integral_mul_Q_eq_strip ha.le hb.le hs (fun P => -dt (p i).interpolant P)).symm

variable [L.NeBot] (hA : Tendsto (fun i => A (p i).interpolant (p i).V) L (𝓝 0))
  (h₀ : ∀ P ∈ Q, 0 ≤ ψ P)

include hA h₀

theorem integral_mul_readingH_limit_nonpos (hV : Tendsto (fun i => (p i).V) L (𝓝 V))
    {v : ℝ × ℝ} (hv : v ∈ upperSemicircle) :
    (∫ P in Q, ψ P * readingH v f V P) ≤ 0 :=
  limit_integral_mul_readingH_nonpos hp hA hψ.continuous.continuousOn h₀ hv
    (tendsto_integral_mul_readingH_Q hp hf hl ha hab hb hψ hs hV v)

theorem integral_mul_neg_dt_limit_nonpos :
    (∫ P in Q, ψ P * -dt f P) ≤ 0 :=
  limit_integral_mul_neg_dt_nonpos hp hA hψ.continuous.continuousOn h₀
    (tendsto_integral_mul_neg_dt_Q hp hf hl ha hab hb hψ hs)

end Supported

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
