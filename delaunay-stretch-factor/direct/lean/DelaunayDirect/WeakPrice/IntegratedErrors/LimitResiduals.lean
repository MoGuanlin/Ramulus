module

public import DelaunayDirect.WeakPrice.IntegratedErrors.TestSigns
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set Filter MeasureTheory
open scoped Topology

theorem biUnion_closedStrip : (⋃ b ∈ Ici 3, closedStrip b) = angularStrip := by
  refine Subset.antisymm (iUnion₂_subset fun _ hb => closedStrip_subset_angularStrip hb) ?_
  intro P hP
  obtain ⟨b, hb, hK⟩ := exists_closedStrip_mem_nhdsWithin hP
  exact mem_iUnion₂.mpr ⟨b, hb, mem_of_mem_nhdsWithin hP hK⟩

theorem ae_restrict_Q_iff_closedStrip {r : Params → Prop} :
    (∀ᵐ P ∂volume.restrict Q, r P) ↔
      ∀ b : ℕ, 3 ≤ b → ∀ᵐ P ∂volume.restrict (closedStrip b), r P := by
  have hs : angularStrip ⊆ Q := prod_mono Ioo_subset_Icc_self Subset.rfl
  rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_angularStrip,
    Measure.restrict_restrict_of_subset hs, ← biUnion_closedStrip]
  exact ae_restrict_biUnion_iff closedStrip (Set.to_countable (Ici 3)) r

theorem ae_restrict_Q_of_ae_on_strips {r : Params → Prop}
    (h : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < 1 →
      ∀ᵐ P ∂volume.restrict (Icc a b ×ˢ transverseBox), r P) :
    ∀ᵐ P ∂volume.restrict Q, r P := by
  refine ae_restrict_Q_iff_closedStrip.mpr fun b hb => ?_
  have ha : 0 < 1 / (b : ℝ) := by positivity
  refine h ha ?_ (sub_lt_self _ ha)
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (show 1 + 1 ≤ b by omega)

variable {f : Params → ℝ} {V : ℝ}

theorem continuous_readingH_direction (f : Params → ℝ) (V : ℝ) (P : Params) :
    Continuous (fun v => readingH v f V P) := by
  unfold readingH H
  fun_prop

theorem ae_forall_readingH_nonpos {μ : Measure Params}
    (h : ∀ v ∈ upperSemicircle, ∀ᵐ P ∂μ, readingH v f V P ≤ 0) :
    ∀ᵐ P ∂μ, ∀ v ∈ upperSemicircle, readingH v f V P ≤ 0 := by
  obtain ⟨D, hD, hs, hd⟩ := TopologicalSpace.exists_countable_dense_subset upperSemicircle
  have htest : ∀ᵐ P ∂μ, ∀ v ∈ D, readingH v f V P ≤ 0 :=
    (ae_ball_iff hD).mpr fun v hv => h v (hs hv)
  filter_upwards [htest] with P hP
  intro v hv
  exact le_on_closure (g := fun _ => (0 : ℝ)) hP
    (continuous_readingH_direction f V P).continuousOn continuousOn_const (hd hv)

theorem residuals_eq_zero_iff {P : Params} :
    E f V P = 0 ∧ M f P = 0 ↔
      (∀ v ∈ upperSemicircle, readingH v f V P ≤ 0) ∧ -dt f P ≤ 0 := by
  constructor
  · rintro ⟨hE, hM⟩
    exact ⟨(E_le_iff le_rfl).mp hE.le, (le_max_left _ _).trans_eq hM⟩
  · rintro ⟨hH, ht⟩
    exact ⟨le_antisymm ((E_le_iff le_rfl).mpr hH) (E_nonneg f V P), max_eq_right ht⟩

namespace Trial.Feasible

variable {ι : Type*} {L : Filter ι} [L.NeBot] {m : ι → ℕ} {p : ∀ i, Trial (m i)}
  (hp : ∀ᶠ i in L, (p i).Feasible)
  (hf : TendstoLocallyUniformlyOn (fun i => (p i).interpolant) f L angularStrip)
  (hl : LocallyLipschitzOn angularStrip f)
  (hA : Tendsto (fun i => A (p i).interpolant (p i).V) L (𝓝 0))
  (hV : Tendsto (fun i => (p i).V) L (𝓝 V))

include hp hf hl hA

theorem ae_neg_dt_limit_nonpos : ∀ᵐ P ∂volume.restrict Q, -dt f P ≤ 0 :=
  ae_restrict_Q_of_ae_on_strips fun _ _ ha hab hb =>
    ae_neg_dt_limit_nonpos_strip hp hf hl ha hab hb hA

include hV

theorem ae_limit_signs :
    ∀ᵐ P ∂volume.restrict Q,
      (∀ v ∈ upperSemicircle, readingH v f V P ≤ 0) ∧ -dt f P ≤ 0 := by
  refine Eventually.and ?_ (ae_neg_dt_limit_nonpos hp hf hl hA)
  refine ae_forall_readingH_nonpos fun v hv => ?_
  exact ae_restrict_Q_of_ae_on_strips fun _ _ ha hab hb =>
    ae_readingH_limit_nonpos_strip hp hf hl ha hab hb hA hV hv

theorem ae_limit_residuals :
    ∀ᵐ P ∂volume.restrict Q, E f V P = 0 ∧ M f P = 0 :=
  (ae_limit_signs hp hf hl hA hV).mono fun _ h => residuals_eq_zero_iff.mpr h

theorem isWeakReading_limit (hlaws : ReadingLaws f V) : IsWeakReading f V :=
  ⟨hlaws, hl, ae_limit_residuals hp hf hl hA hV⟩

end Trial.Feasible

namespace Trial.Capped

variable {m : ℕ → ℕ} {p : ∀ i, Trial (m i)}
  (hm : Tendsto m atTop atTop) (hp : ∀ᶠ i in atTop, (p i).Capped)
  (hV : Tendsto (fun i => (p i).V) atTop (𝓝 V))

include hm hp hV

theorem exists_subseq_isWeakReading :
    ∃ (σ : ℕ → ℕ) (f : Params → ℝ), StrictMono σ ∧
      TendstoLocallyUniformlyOn (fun i => (p (σ i)).interpolant) f atTop angularStrip ∧
      IsWeakReading f V ∧ ContinuousOn f Q := by
  obtain ⟨σ, f, hσ, hf, hlaws, hl⟩ := exists_subseq_stripLimit hm hp hV
  have hs := hσ.tendsto_atTop
  have hw := Feasible.isWeakReading_limit (p := fun i => p (σ i))
    (hs.eventually (hp.mono fun _ hi => hi.toFeasible)) hf hl
    ((tendsto_A_zero hm hp).comp hs) (hV.comp hs) hlaws
  exact ⟨σ, angularExtension f, hσ, hf.congr_right (angularExtension_eqOn f).symm,
    hw.isWeakReading_angularExtension, hw.continuousOn_angularExtension⟩

theorem mem_weakPrices_of_tendsto : V ∈ weakPrices := by
  obtain ⟨_, f, _, _, hw, _⟩ := exists_subseq_isWeakReading hm hp hV
  exact ⟨f, hw⟩

end Trial.Capped

end DelaunayDirect.WeakPrice.IntegratedErrors
