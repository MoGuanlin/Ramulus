module

public import DelaunayDirect.WeakPrice.IntegratedErrors.TransverseBound
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory Filter

variable {a b t V : ℝ} {q : ℝ × ℝ} {f : Params → ℝ}

theorem w_pos (ht : t ∈ Ioo 0 1) : 0 < w t :=
  mul_pos ht.1 (sub_pos.mpr ht.2)

theorem continuousOn_one_div_w : ContinuousOn (fun t => 1 / w t) (Ioo 0 1) :=
  continuousOn_of_forall_continuousAt fun t ht =>
    continuousAt_const.div (hasDerivAt_w t).continuousAt (w_pos ht).ne'

theorem intervalIntegrable_one_div_w (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    IntervalIntegrable (fun t => 1 / w t) volume a b :=
  (continuousOn_one_div_w.mono (ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable

theorem ae_angular_lines {p : Params → Prop} (hp : ∀ᵐ P ∂volume.restrict Q, p P) :
    ∀ᵐ q ∂volume.restrict transverseBox, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), p (t, q) := by
  rw [Q, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)

theorem closure_interior_transverseBox : closure (interior transverseBox) = transverseBox := by
  rw [transverseBox, interior_prod_eq, closure_prod_eq,
    closure_interior_Icc (by norm_num : (-1 : ℝ) ≠ 1), closure_interior_Icc zero_ne_one]

theorem le_on_transverseBox_of_ae_le {g h : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g transverseBox) (hh : ContinuousOn h transverseBox)
    (hle : g ≤ᵐ[volume.restrict transverseBox] h) (hq : q ∈ transverseBox) : g q ≤ h q := by
  have heq : (fun x => max (g x) (h x)) =ᵐ[volume.restrict transverseBox] h :=
    hle.mono fun _ hx => max_eq_right hx
  exact max_eq_right_iff.mp (Measure.eqOn_of_ae_eq heq (hg.sup hh) hh
    closure_interior_transverseBox.symm.subset hq)

namespace IsWeakReading

theorem continuousOn_transverse (hf : IsWeakReading f V) (ht : t ∈ Ioo 0 1) :
    ContinuousOn (fun q => f (t, q)) transverseBox :=
  hf.locallyLipschitz.continuousOn.comp (LipschitzWith.prodMk_left t).continuous.continuousOn
    (fun _ hq => ⟨ht, hq⟩)

theorem absolutelyContinuousOnInterval_t (hf : IsWeakReading f V) (hq : q ∈ transverseBox)
    (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    AbsolutelyContinuousOnInterval (fun t => f (t, q)) a b := by
  have hs : uIcc a b ×ˢ transverseBox ⊆ angularStrip :=
    prod_mono (ordConnected_Ioo.uIcc_subset ha hb) Subset.rfl
  obtain ⟨_, hL⟩ := (hf.locallyLipschitz.mono hs).exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.prod (isCompact_Icc.prod isCompact_Icc))
  exact (hL.comp (LipschitzWith.prodMk_right q).lipschitzOnWith
    (fun _ ht => ⟨ht, hq⟩)).absolutelyContinuousOnInterval

theorem intervalIntegrable_dt (hf : IsWeakReading f V) (hq : q ∈ transverseBox)
    (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    IntervalIntegrable (fun t => dt f (t, q)) volume a b :=
  (hf.absolutelyContinuousOnInterval_t hq ha hb).intervalIntegrable_deriv.congr_uIoo
    (lineDeriv_eqOn_deriv _ (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)).symm

theorem integral_dt_eq_sub (hf : IsWeakReading f V) (hq : q ∈ transverseBox)
    (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    ∫ t in a..b, dt f (t, q) = f (b, q) - f (a, q) :=
  integral_lineDeriv_eq_sub (hf.absolutelyContinuousOnInterval_t hq ha hb)
    (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)

theorem ae_angular_increments (hf : IsWeakReading f V) :
    ∀ᵐ q ∂volume.restrict transverseBox, ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < 1 →
      f (b, q) - f (a, q) ∈ Icc 0 (8 * ∫ t in a..b, 1 / w t) := by
  filter_upwards [ae_restrict_mem measurableSet_transverseBox,
    ae_angular_lines hf.ae_weighted_dt] with q hq hw
  intro a b ha hab hb
  have ha' : a ∈ Ioo 0 1 := ⟨ha, hab.trans_lt hb⟩
  have hb' : b ∈ Ioo 0 1 := ⟨ha.trans_le hab, hb⟩
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), dt f (t, q) ∈ Icc 0 (8 * (1 / w t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha.le hb.le) hw] with t ht h
    have hp := w_pos (Icc_subset_Ioo ha hb ht)
    rw [mul_one_div]
    exact ⟨nonneg_of_mul_nonneg_right h.1 hp, (le_div_iff₀' hp).mpr h.2⟩
  rw [← hf.integral_dt_eq_sub hq ha' hb', ← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_nonneg_of_ae_restrict hab (hd.mono fun _ h => h.1),
    intervalIntegral.integral_mono_ae_restrict hab (hf.intervalIntegrable_dt hq ha' hb')
      ((intervalIntegrable_one_div_w ha' hb').const_mul 8) (hd.mono fun _ h => h.2)⟩

theorem angular_increment_mem (hf : IsWeakReading f V) (hq : q ∈ transverseBox)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    f (b, q) - f (a, q) ∈ Icc 0 (8 * ∫ t in a..b, 1 / w t) := by
  have hc := (hf.continuousOn_transverse ⟨ha.trans_le hab, hb⟩).sub
    (hf.continuousOn_transverse ⟨ha, hab.trans_lt hb⟩)
  have h := hf.ae_angular_increments
  exact ⟨le_on_transverseBox_of_ae_le continuousOn_const hc (h.mono fun _ hx => (hx ha hab hb).1) hq,
    le_on_transverseBox_of_ae_le hc continuousOn_const (h.mono fun _ hx => (hx ha hab hb).2) hq⟩

theorem monotoneOn_t (hf : IsWeakReading f V) (hq : q ∈ transverseBox) :
    MonotoneOn (fun t => f (t, q)) (Ioo 0 1) :=
  fun _ ha _ hb hab => sub_nonneg.mp (hf.angular_increment_mem hq ha.1 hab hb.2).1

theorem dt_nonneg (hf : IsWeakReading f V) (hq : q ∈ transverseBox) (t : ℝ) :
    0 ≤ dt f (t, q) := by
  simp only [dt, lineDeriv]
  split
  · rename_i ht
    rw [← derivWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)]
    exact (hf.monotoneOn_t hq).derivWithin_nonneg
  · exact le_rfl

theorem dt_le_div_w (hf : IsWeakReading f V) (hq : q ∈ transverseBox) (ht : t ∈ Ioo 0 1) :
    dt f (t, q) ≤ 8 / w t := by
  simp only [dt, lineDeriv, ite_eq_left (mem_Ioo.mp ht)]
  by_cases hd : DifferentiableAt ℝ (fun u => f (u, q)) t
  · have hprim : HasDerivAt (fun b => 8 * ∫ u in t..b, 1 / w u) (8 * (1 / w t)) t :=
      (intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
        (continuousOn_one_div_w.stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (continuousOn_one_div_w.continuousAt (isOpen_Ioo.mem_nhds ht))).const_mul 8
    rw [mul_one_div] at hprim
    apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2
      (hasDerivAt_iff_tendsto_slope_left_right.mp hprim).2
    filter_upwards [Ioo_mem_nhdsGT ht.2] with b hb
    rw [slope_def_field, slope_def_field, intervalIntegral.integral_same, mul_zero, sub_zero]
    exact div_le_div_of_nonneg_right (hf.angular_increment_mem hq ht.1 hb.1.le hb.2).2
      (sub_nonneg.mpr hb.1.le)
  · rw [deriv_zero_of_not_differentiableAt hd]
    exact div_nonneg (by norm_num) (w_pos ht).le

theorem weighted_dt_mem (hf : IsWeakReading f V) (hq : q ∈ transverseBox) (t : ℝ) :
    w t * dt f (t, q) ∈ Icc 0 8 := by
  by_cases ht : t ∈ Ioo 0 1
  · exact ⟨mul_nonneg (w_pos ht).le (hf.dt_nonneg hq t),
      (le_div_iff₀' (w_pos ht)).mp (hf.dt_le_div_w hq ht)⟩
  · simp [dt, lineDeriv, show ¬(0 < t ∧ t < 1) from ht, mem_Icc]

end IsWeakReading

end DelaunayDirect.WeakPrice.IntegratedErrors
