module

public import DelaunayDirect.WeakPrice.IntegratedErrors.WeakAngularIncrements
public import Mathlib.Topology.Order.ExtendFrom
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Topology.Order.Monotone

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory Filter
open scoped Topology

variable {a b t V : ℝ} {q : ℝ × ℝ} {f : Params → ℝ}

def angularExtension (f : Params → ℝ) (P : Params) : ℝ :=
  if P.1 = 0 ∨ P.1 = 1 then extendFrom (Ioo 0 1) (fun t => f (t, P.2)) P.1 else f P

theorem angularExtension_of_mem (f : Params → ℝ) (ht : t ∈ Ioo 0 1) (q : ℝ × ℝ) :
    angularExtension f (t, q) = f (t, q) :=
  ite_eq_right (not_or.mpr ⟨ht.1.ne', ht.2.ne⟩)

theorem angularExtension_eqOn (f : Params → ℝ) :
    EqOn (angularExtension f) f angularStrip :=
  fun _ hP => angularExtension_of_mem f hP.1 _

theorem dt_angularExtension (f : Params → ℝ) : dt (angularExtension f) = dt f := by
  funext P
  have h : EqOn (fun t => angularExtension f (t, P.2)) (fun t => f (t, P.2)) (Ioo 0 1) :=
    fun _ ht => angularExtension_of_mem f ht _
  unfold dt lineDeriv
  split
  · exact h.deriv isOpen_Ioo ‹_›
  · rfl

theorem E_angularExtension (f : Params → ℝ) (V : ℝ) (ht : t ∈ Ioo 0 1) (q : ℝ × ℝ) :
    E (angularExtension f) V (t, q) = E f V (t, q) := by
  simp only [E, B, dt_angularExtension, dk, dz, angularExtension_of_mem f ht]

theorem ae_mem_angularStrip : ∀ᵐ P ∂volume.restrict Q, P ∈ angularStrip := by
  rw [Q, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← restrict_Ioo_eq_restrict_Icc, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_transverseBox)

private theorem angular_nhds_neBot (ht : t ∈ Icc 0 1) : NeBot (𝓝[Ioo 0 1] t) :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo zero_ne_one])

namespace IsWeakReading

theorem continuousOn_angularExtension_t (hf : IsWeakReading f V) (hq : q ∈ transverseBox) :
    ContinuousOn (fun t => angularExtension f (t, q)) (Icc 0 1) := by
  have hc : ContinuousOn (fun t => f (t, q)) (Ioo 0 1) :=
    hf.locallyLipschitz.continuousOn.comp (LipschitzWith.prodMk_right q).continuous.continuousOn
      (fun _ ht => ⟨ht, hq⟩)
  have hb : (fun t => f (t, q)) '' Ioo 0 1 ⊆ Icc (-2) 2 := by
    rintro _ ⟨t, ht, rfl⟩
    exact abs_le.mp (hf.toReadingLaws.abs_le_two ⟨Ioo_subset_Icc_self ht, hq⟩)
  have hne : (Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.mpr zero_lt_one
  have hm := hf.monotoneOn_t hq
  refine (continuousOn_Icc_extendFrom_Ioo hc
    (hm.tendsto_nhdsWithin_Ioo_right hne (bddBelow_Icc.mono hb))
    (hm.tendsto_nhdsWithin_Ioo_left hne (bddAbove_Icc.mono hb))).congr ?_
  intro t ht
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
  · simp [angularExtension]
  · simp [angularExtension]
  · exact (angularExtension_of_mem f h q).trans (extendFrom_extends hc t h).symm

theorem tendsto_angularExtension (hf : IsWeakReading f V) (hq : q ∈ transverseBox)
    (ht : t ∈ Icc 0 1) :
    Tendsto (fun u => f (u, q)) (𝓝[Ioo 0 1] t) (𝓝 (angularExtension f (t, q))) := by
  refine Tendsto.congr' ?_ ((hf.continuousOn_angularExtension_t hq t ht).mono Ioo_subset_Icc_self)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact angularExtension_of_mem f hu q

theorem readingLaws_angularExtension (hf : IsWeakReading f V) :
    ReadingLaws (angularExtension f) V := by
  refine ⟨hf.price, ?_, ?_, ?_, ?_, ?_⟩
  · intro t k ht hk
    have := angular_nhds_neBot ht
    refine tendsto_nhds_unique_of_eventuallyEq
      (hf.tendsto_angularExtension ⟨hk, left_mem_Icc.mpr zero_le_one⟩ ht) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hf.left (Ioo_subset_Icc_self hu) hk
  · intro t k ht hk
    have := angular_nhds_neBot ht
    refine tendsto_nhds_unique_of_eventuallyEq
      (hf.tendsto_angularExtension ⟨hk, right_mem_Icc.mpr zero_le_one⟩ ht) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hf.right (Ioo_subset_Icc_self hu) hk
  · intro t k z hP
    have := angular_nhds_neBot hP.1
    have hr : (-k, 1 - z) ∈ transverseBox :=
      ⟨⟨neg_le_neg hP.2.1.2, neg_le.mp hP.2.1.1⟩, Icc.one_sub_mem hP.2.2⟩
    refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto_angularExtension hP.2 hP.1)
      (tendsto_const_nhds.add (hf.tendsto_angularExtension hr hP.1)) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hf.reverse ⟨Ioo_subset_Icc_self hu, hP.2⟩
  · intro t z ht hz x y hx hy hxy
    have := angular_nhds_neBot ht
    apply isClosed_Icc.mem_of_tendsto ((hf.tendsto_angularExtension ⟨hy, hz⟩ ht).sub
      (hf.tendsto_angularExtension ⟨hx, hz⟩ ht))
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hf.k_secants (Ioo_subset_Icc_self hu) hz hx hy hxy
  · intro t k ht hk x y hx hy hxy
    have := angular_nhds_neBot ht
    apply isClosed_Icc.mem_of_tendsto ((hf.tendsto_angularExtension ⟨hk, hy⟩ ht).sub
      (hf.tendsto_angularExtension ⟨hk, hx⟩ ht))
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hf.z_secants (Ioo_subset_Icc_self hu) hk hx hy hxy

theorem isWeakReading_angularExtension (hf : IsWeakReading f V) :
    IsWeakReading (angularExtension f) V := by
  refine ⟨hf.readingLaws_angularExtension, ?_, ?_⟩
  · rw [locallyLipschitzOn_iff_restrict, domRestrict_eq_domRestrict_iff.mpr (angularExtension_eqOn f)]
    exact hf.locallyLipschitz.restrict
  · filter_upwards [ae_mem_angularStrip, hf.residuals] with P hP h
    rw [E_angularExtension f V hP.1 P.2, M, dt_angularExtension]
    exact h

theorem monotoneOn_angularExtension_t (hf : IsWeakReading f V) (hq : q ∈ transverseBox) :
    MonotoneOn (fun t => angularExtension f (t, q)) (Icc 0 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have h₁ := angular_nhds_neBot ha
  have h₂ := angular_nhds_neBot hb
  apply le_of_tendsto (hf.tendsto_angularExtension hq ha)
  filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hab)] with s hs
  apply ge_of_tendsto (hf.tendsto_angularExtension hq hb)
  filter_upwards [inter_mem_nhdsWithin _ (Ioi_mem_nhds (mem_Iio.mp hs.2))] with u hu
  exact hf.monotoneOn_t hq hs.1 hu.1 (mem_Ioi.mp hu.2).le

theorem intervalIntegrable_dt_Icc (hf : IsWeakReading f V) (hq : q ∈ transverseBox)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    IntervalIntegrable (fun t => dt f (t, q)) volume a b := by
  have hm := (hf.monotoneOn_angularExtension_t hq).mono (ordConnected_Icc.uIcc_subset ha hb)
  rw [← dt_angularExtension f]
  exact hm.intervalIntegrable_deriv.congr_uIoo (lineDeriv_eqOn_deriv _ ha hb).symm

theorem absolutelyContinuousOnInterval_angularExtension_t (hf : IsWeakReading f V)
    (hq : q ∈ transverseBox) :
    AbsolutelyContinuousOnInterval (fun t => angularExtension f (t, q)) 0 1 := by
  have hc : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hi := hf.intervalIntegrable_dt_Icc hq (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  have hp := hi.absolutelyContinuousOnInterval_intervalIntegral
    (show (1 / 2 : ℝ) ∈ uIcc 0 1 by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hc)
  have hcst : AbsolutelyContinuousOnInterval (fun _ => f (1 / 2, q)) 0 1 :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have h := hp.add hcst
  have hcont := h.continuousOn
  apply h.congr
  rw [uIcc_of_le zero_le_one] at hcont ⊢
  refine EqOn.of_subset_closure (s := Ioo 0 1) ?_ hcont (hf.continuousOn_angularExtension_t hq)
    Ioo_subset_Icc_self (closure_Ioo zero_ne_one).symm.subset
  intro t ht
  simp only [Pi.add_apply, hf.integral_dt_eq_sub hq hc ht, sub_add_cancel, angularExtension_of_mem f ht]

theorem integral_dt_angularExtension_eq_sub (hf : IsWeakReading f V) (hq : q ∈ transverseBox)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    ∫ t in a..b, dt (angularExtension f) (t, q) =
      angularExtension f (b, q) - angularExtension f (a, q) := by
  have h := hf.absolutelyContinuousOnInterval_angularExtension_t hq
  refine integral_lineDeriv_eq_sub (h.mono ?_) ha hb
  rw [uIcc_of_le zero_le_one]
  exact ordConnected_Icc.uIcc_subset ha hb

theorem integral_dt_eq_angularExtension_sub (hf : IsWeakReading f V) (hq : q ∈ transverseBox)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    ∫ t in a..b, dt f (t, q) = angularExtension f (b, q) - angularExtension f (a, q) := by
  rw [← dt_angularExtension f, hf.integral_dt_angularExtension_eq_sub hq ha hb]

theorem integral_dt_le_four (hf : IsWeakReading f V) (hq : q ∈ transverseBox) :
    ∫ t in (0 : ℝ)..1, dt f (t, q) ≤ 4 := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  rw [hf.integral_dt_eq_angularExtension_sub hq h₀ h₁]
  have hl := hf.readingLaws_angularExtension
  linarith only [(abs_le.mp (hl.abs_le_two (P := (0, q)) ⟨h₀, hq⟩)).1,
    (abs_le.mp (hl.abs_le_two (P := (1, q)) ⟨h₁, hq⟩)).2]

end IsWeakReading

end DelaunayDirect.WeakPrice.IntegratedErrors
