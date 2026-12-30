module

public import DelaunayDirect.WeakPrice.IntegratedErrors.TestIntegrationByParts
import DelaunayDirect.WeakPrice.IntegratedErrors.WeakLineRegularity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory
open scoped NNReal

variable {a b : ℝ} {L Lψ : ℝ≥0} {f g ψ : Params → ℝ}

theorem isCompact_Icc_prod_transverseBox : IsCompact (Icc a b ×ˢ transverseBox) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private theorem lipschitzWith_kLine (t z : ℝ) :
    LipschitzWith 1 (fun k : ℝ => (t, k, z)) := by
  simpa only [one_mul, Function.comp_def] using
    (LipschitzWith.prodMk_left t).comp (LipschitzWith.prodMk_right (α := ℝ) z)

private theorem lipschitzWith_zLine (t k : ℝ) :
    LipschitzWith 1 (fun z : ℝ => (t, k, z)) := by
  simpa only [one_mul, Function.comp_def] using
    (LipschitzWith.prodMk_left t).comp (LipschitzWith.prodMk_left (β := ℝ) k)

private theorem absolutelyContinuousOnInterval_line {x y : ℝ} {γ : ℝ → Params}
    (hf : LipschitzOnWith L f (Icc a b ×ˢ transverseBox)) (hγ : LipschitzWith 1 γ)
    (hxy : x ≤ y) (hm : MapsTo γ (Icc x y) (Icc a b ×ˢ transverseBox)) :
    AbsolutelyContinuousOnInterval (f ∘ γ) x y :=
  (hf.comp hγ.lipschitzOnWith (by rwa [uIcc_of_le hxy])).absolutelyContinuousOnInterval

theorem absolutelyContinuousOnInterval_t_of_lipschitzOnWith (hab : a ≤ b)
    (hf : LipschitzOnWith L f (Icc a b ×ˢ transverseBox)) (q : ℝ × ℝ) (hq : q ∈ transverseBox) :
    AbsolutelyContinuousOnInterval (fun t => f (t, q)) a b :=
  absolutelyContinuousOnInterval_line hf (LipschitzWith.prodMk_right q) hab
    (fun _ ht => ⟨ht, hq⟩)

theorem absolutelyContinuousOnInterval_k_of_lipschitzOnWith
    (hf : LipschitzOnWith L f (Icc a b ×ˢ transverseBox)) (t : ℝ) (ht : t ∈ Icc a b)
    (z : ℝ) (hz : z ∈ Icc 0 1) :
    AbsolutelyContinuousOnInterval (fun k => f (t, k, z)) (-1) 1 :=
  absolutelyContinuousOnInterval_line hf (lipschitzWith_kLine t z) (by norm_num)
    (fun _ hk => ⟨ht, hk, hz⟩)

theorem absolutelyContinuousOnInterval_z_of_lipschitzOnWith
    (hf : LipschitzOnWith L f (Icc a b ×ˢ transverseBox)) (t : ℝ) (ht : t ∈ Icc a b)
    (k : ℝ) (hk : k ∈ Icc (-1) 1) :
    AbsolutelyContinuousOnInterval (fun z => f (t, k, z)) 0 1 :=
  absolutelyContinuousOnInterval_line hf (lipschitzWith_zLine t k) zero_le_one
    (fun _ hz => ⟨ht, hk, hz⟩)

theorem dt_eqOn_open_strip (h : EqOn f g (Icc a b ×ˢ transverseBox)) :
    EqOn (dt f) (dt g) (Ioo a b ×ˢ transverseBox) := by
  intro P hP
  have he : EqOn (fun t => f (t, P.2)) (fun t => g (t, P.2)) (Ioo a b) :=
    fun _ ht => h ⟨Ioo_subset_Icc_self ht, hP.2⟩
  unfold dt lineDeriv
  split
  · exact he.deriv isOpen_Ioo hP.1
  · rfl

theorem dt_ae_eq_of_eqOn_strip (h : EqOn f g (Icc a b ×ˢ transverseBox)) :
    dt f =ᵐ[volume.restrict (Icc a b ×ˢ transverseBox)] dt g := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← restrict_Ioo_eq_restrict_Icc, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_transverseBox)]
    with P hP using dt_eqOn_open_strip h hP

theorem dk_eqOn_strip (h : EqOn f g (Icc a b ×ˢ transverseBox)) :
    EqOn (dk f) (dk g) (Icc a b ×ˢ transverseBox) := by
  intro P hP
  apply lineDeriv_congr
  exact fun _ hk => h ⟨hP.1, hk, hP.2.2⟩

theorem dz_eqOn_strip (h : EqOn f g (Icc a b ×ˢ transverseBox)) :
    EqOn (dz f) (dz g) (Icc a b ×ˢ transverseBox) := by
  intro P hP
  apply lineDeriv_congr
  exact fun _ hz => h ⟨hP.1, hP.2.1, hz⟩

private theorem norm_lineDeriv_comp_le {γ : ℝ → Params} (hf : LipschitzWith L f)
    (hγ : LipschitzWith 1 γ) (lo hi x : ℝ) : ‖lineDeriv (f ∘ γ) lo hi x‖ ≤ L := by
  unfold lineDeriv
  split
  · exact norm_deriv_le_of_lipschitz (by simpa only [mul_one] using hf.comp hγ)
  · rw [norm_zero]
    exact L.coe_nonneg

theorem norm_partials_le_of_lipschitzWith (hf : LipschitzWith L f) (P : Params) :
    ‖dt f P‖ ≤ L ∧ ‖dk f P‖ ≤ L ∧ ‖dz f P‖ ≤ L :=
  ⟨norm_lineDeriv_comp_le hf (LipschitzWith.prodMk_right P.2) 0 1 P.1,
    norm_lineDeriv_comp_le hf (lipschitzWith_kLine P.1 P.2.2) (-1) 1 P.2.1,
    norm_lineDeriv_comp_le hf (lipschitzWith_zLine P.1 P.2.1) 0 1 P.2.2⟩

theorem integrableOn_partials_of_lipschitzOnWith
    (hf : LipschitzOnWith L f (Icc a b ×ˢ transverseBox)) :
    IntegrableOn (dt f) (Icc a b ×ˢ transverseBox) ∧
    IntegrableOn (dk f) (Icc a b ×ˢ transverseBox) ∧
    IntegrableOn (dz f) (Icc a b ×ˢ transverseBox) := by
  obtain ⟨g, hg, he⟩ := hf.extend_real
  have hi {D : Params → ℝ} (hm : Measurable D) (hb : ∀ P, ‖D P‖ ≤ L) :
      IntegrableOn D (Icc a b ×ˢ transverseBox) :=
    IntegrableOn.of_bound isCompact_Icc_prod_transverseBox.measure_lt_top
      hm.aestronglyMeasurable L (ae_of_all _ hb)
  have h := norm_partials_le_of_lipschitzWith hg
  have hs : MeasurableSet (Icc a b ×ˢ transverseBox) :=
    measurableSet_Icc.prod measurableSet_transverseBox
  exact ⟨(hi (measurable_dt hg.continuous) fun P => (h P).1).congr_fun_ae
      (dt_ae_eq_of_eqOn_strip he.symm),
    (hi (measurable_dk hg.continuous) fun P => (h P).2.1).congr_fun (dk_eqOn_strip he.symm) hs,
    (hi (measurable_dz hg.continuous) fun P => (h P).2.2).congr_fun (dz_eqOn_strip he.symm) hs⟩

theorem integral_mul_dt_eq_neg_of_lipschitzOnWith (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hψ : LipschitzOnWith Lψ ψ (Icc a b ×ˢ transverseBox))
    (hf : LipschitzOnWith L f (Icc a b ×ˢ transverseBox))
    (hzero : ∀ q ∈ transverseBox, ψ (a, q) = 0 ∧ ψ (b, q) = 0) :
    (∫ P in Icc a b ×ˢ transverseBox, ψ P * dt f P) =
      -(∫ P in Icc a b ×ˢ transverseBox, dt ψ P * f P) :=
  integral_mul_dt_eq_neg ha hab hb (absolutelyContinuousOnInterval_t_of_lipschitzOnWith hab hψ)
    (absolutelyContinuousOnInterval_t_of_lipschitzOnWith hab hf) hzero
    (IntegrableOn.continuousOn_mul hψ.continuousOn
      (integrableOn_partials_of_lipschitzOnWith hf).1 isCompact_Icc_prod_transverseBox)
    ((integrableOn_partials_of_lipschitzOnWith hψ).1.mul_continuousOn
      hf.continuousOn isCompact_Icc_prod_transverseBox)

theorem integral_mul_dk_eq_neg_of_lipschitzOnWith
    (hψ : LipschitzOnWith Lψ ψ (Icc a b ×ˢ transverseBox))
    (hf : LipschitzOnWith L f (Icc a b ×ˢ transverseBox))
    (hzero : ∀ t ∈ Icc a b, ∀ z ∈ Icc (0 : ℝ) 1, ψ (t, -1, z) = 0 ∧ ψ (t, 1, z) = 0) :
    (∫ P in Icc a b ×ˢ transverseBox, ψ P * dk f P) =
      -(∫ P in Icc a b ×ˢ transverseBox, dk ψ P * f P) :=
  integral_mul_dk_eq_neg (absolutelyContinuousOnInterval_k_of_lipschitzOnWith hψ)
    (absolutelyContinuousOnInterval_k_of_lipschitzOnWith hf) hzero
    (IntegrableOn.continuousOn_mul hψ.continuousOn
      (integrableOn_partials_of_lipschitzOnWith hf).2.1 isCompact_Icc_prod_transverseBox)
    ((integrableOn_partials_of_lipschitzOnWith hψ).2.1.mul_continuousOn
      hf.continuousOn isCompact_Icc_prod_transverseBox)

theorem integral_mul_dz_eq_neg_of_lipschitzOnWith
    (hψ : LipschitzOnWith Lψ ψ (Icc a b ×ˢ transverseBox))
    (hf : LipschitzOnWith L f (Icc a b ×ˢ transverseBox))
    (hzero : ∀ t ∈ Icc a b, ∀ k ∈ Icc (-1 : ℝ) 1, ψ (t, k, 0) = 0 ∧ ψ (t, k, 1) = 0) :
    (∫ P in Icc a b ×ˢ transverseBox, ψ P * dz f P) =
      -(∫ P in Icc a b ×ˢ transverseBox, dz ψ P * f P) :=
  integral_mul_dz_eq_neg (absolutelyContinuousOnInterval_z_of_lipschitzOnWith hψ)
    (absolutelyContinuousOnInterval_z_of_lipschitzOnWith hf) hzero
    (IntegrableOn.continuousOn_mul hψ.continuousOn
      (integrableOn_partials_of_lipschitzOnWith hf).2.2 isCompact_Icc_prod_transverseBox)
    ((integrableOn_partials_of_lipschitzOnWith hψ).2.2.mul_continuousOn
      hf.continuousOn isCompact_Icc_prod_transverseBox)

section Limit

variable (hI : Icc a b ⊆ Ioo (0 : ℝ) 1) (hf : LocallyLipschitzOn angularStrip f)

include hI hf

theorem exists_lipschitzOnWith_strip :
    ∃ L, LipschitzOnWith L f (Icc a b ×ˢ transverseBox) :=
  (hf.mono (prod_mono hI Subset.rfl)).exists_lipschitzOnWith_of_compact
    isCompact_Icc_prod_transverseBox

theorem integrableOn_partials_of_locallyLipschitzOn :
    IntegrableOn (dt f) (Icc a b ×ˢ transverseBox) ∧
    IntegrableOn (dk f) (Icc a b ×ˢ transverseBox) ∧
    IntegrableOn (dz f) (Icc a b ×ˢ transverseBox) := by
  obtain ⟨_, hL⟩ := exists_lipschitzOnWith_strip hI hf
  exact integrableOn_partials_of_lipschitzOnWith hL

end Limit

end DelaunayDirect.WeakPrice.IntegratedErrors
