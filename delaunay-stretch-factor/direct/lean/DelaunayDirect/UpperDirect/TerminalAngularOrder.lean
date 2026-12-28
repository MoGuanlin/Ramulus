module

public import DelaunayDirect.UpperDirect.TerminalReading
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Set MeasureTheory

def ReadingLocallyLipschitz (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  LocallyLipschitzOn (Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (fun p => f p.1 p.2.1 p.2.2)

def AngularDerivNonnegAE (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ p : ℝ × ℝ × ℝ ∂volume.restrict (Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1),
    0 ≤ deriv (fun t => f t p.2.1 p.2.2) p.1

variable {f : ℝ → ℝ → ℝ → ℝ}

theorem AngularDerivNonnegAE.slices (hd : AngularDerivNonnegAE f) :
    ∀ᵐ q : ℝ × ℝ ∂volume.restrict (Ioo (-1) 1 ×ˢ Ioo 0 1),
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ deriv (fun u => f u q.1 q.2) t := by
  rw [AngularDerivNonnegAE, Measure.volume_eq_prod ℝ (ℝ × ℝ), ← Measure.prod_restrict] at hd
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd)

namespace ReadingLocallyLipschitz

variable (hf : ReadingLocallyLipschitz f) {a b k z : ℝ}
include hf

theorem lipschitzOn_strip (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    ∃ K, LipschitzOnWith K (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (uIcc a b ×ˢ Icc (-1) 1 ×ˢ Icc 0 1) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.prod (isCompact_Icc.prod isCompact_Icc))
    (LocallyLipschitzOn.mono hf (prod_mono_left (ordConnected_Ioo.uIcc_subset ha hb)))

theorem absolutelyContinuousOnInterval (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    AbsolutelyContinuousOnInterval (fun t => f t k z) a b := by
  obtain ⟨K, hK⟩ := hf.lipschitzOn_strip ha hb
  have hm : MapsTo (fun t => (t, k, z)) (uIcc a b) (uIcc a b ×ˢ Icc (-1) 1 ×ˢ Icc 0 1) :=
    fun _ ht => ⟨ht, hk, hz⟩
  have h := hK.comp (LipschitzWith.prodMk_right (k, z)).lipschitzOnWith hm
  exact h.absolutelyContinuousOnInterval

theorem integral_angularDeriv_eq_sub (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    ∫ t in a..b, deriv (fun u => f u k z) t = f b k z - f a k z :=
  (hf.absolutelyContinuousOnInterval ha hb hk hz).integral_deriv_eq_sub

theorem monotoneOn_of_slice (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ deriv (fun u => f u k z) t) :
    MonotoneOn (fun t => f t k z) (Ioo 0 1) := by
  intro a ha b hb hab
  rw [← sub_nonneg, ← hf.integral_angularDeriv_eq_sub ha hb hk hz]
  exact intervalIntegral.integral_nonneg_of_ae_restrict hab
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ioo ha.1 hb.2) hd)

theorem monotoneOn_ae (hd : AngularDerivNonnegAE f) :
    ∀ᵐ q : ℝ × ℝ ∂volume.restrict (Ioo (-1) 1 ×ˢ Ioo 0 1),
      MonotoneOn (fun t => f t q.1 q.2) (Ioo 0 1) := by
  filter_upwards [hd.slices, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
    with q hq hmem
  exact hf.monotoneOn_of_slice (Ioo_subset_Icc_self hmem.1) (Ioo_subset_Icc_self hmem.2) hq

theorem continuousOn_transverse (ha : a ∈ Ioo 0 1) :
    ContinuousOn (fun q : ℝ × ℝ => f a q.1 q.2) (Icc (-1) 1 ×ˢ Icc 0 1) :=
  (LocallyLipschitzOn.continuousOn hf).comp (Continuous.prodMk_right a).continuousOn
    (fun _ hq => ⟨ha, hq⟩)

theorem monotoneOn (hd : AngularDerivNonnegAE f) (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    MonotoneOn (fun t => f t k z) (Ioo 0 1) := by
  intro a ha b hb hab
  have hc := hf.continuousOn_transverse hb
  have hm := (hf.continuousOn_transverse ha).sup hc
  have hs : Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ Icc (-1) 1 ×ˢ Icc 0 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have he : (fun q : ℝ × ℝ => f a q.1 q.2 ⊔ f b q.1 q.2)
      =ᵐ[volume.restrict (Ioo (-1) 1 ×ˢ Ioo 0 1)] fun q => f b q.1 q.2 :=
    (hf.monotoneOn_ae hd).mono fun _ hq => sup_eq_right.mpr (hq ha hb hab)
  have ho := Measure.eqOn_open_of_ae_eq he (isOpen_Ioo.prod isOpen_Ioo) (hm.mono hs) (hc.mono hs)
  have hcl : closure (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = Icc (-1) 1 ×ˢ Icc 0 1 := by
    rw [closure_prod_eq, closure_Ioo (neg_one_lt_zero.trans zero_lt_one).ne,
      closure_Ioo zero_ne_one]
  exact sup_eq_right.mp (ho.of_subset_closure hm hc hs hcl.ge (x := (k, z)) ⟨hk, hz⟩)

end ReadingLocallyLipschitz

theorem ReadingLaws.of_angularDeriv_nonneg_ae (hf : ReadingLocallyLipschitz f)
    (hd : AngularDerivNonnegAE f)
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1, f t k 0 = 0 ∧ f t k 1 = k)
    (hr : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      f t k z = k + f t (-k) (1 - z)) :
    ReadingLaws f :=
  ⟨he, hr, fun _ hk _ hz => hf.monotoneOn hd hk hz⟩

end DelaunayDirect.TerminalRefinement
