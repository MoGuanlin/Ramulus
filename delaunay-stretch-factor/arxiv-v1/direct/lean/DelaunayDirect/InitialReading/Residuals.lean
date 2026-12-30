module

public import DelaunayDirect.InitialReading.UpperResiduals
import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

noncomputable section

namespace DelaunayDirect.InitialReading

open Set Filter MeasureTheory WeakPrice.IntegratedErrors
open scoped Topology

variable {t k z : ℝ}

theorem w_reflect (t : ℝ) : w (1 - t) = w t := by
  rw [w, w, sub_sub_cancel, mul_comm]

theorem l_reflect (t : ℝ) : l (1 - t) = l t := by
  rw [← sin_φ, φ_reflect, Real.sin_pi_sub, sin_φ]

theorem c_reflect (t : ℝ) : c (1 - t) = -c t := by
  rw [← cos_φ, φ_reflect, Real.cos_pi_sub, cos_φ]

private theorem neg_mem_Ioo (hk : k ∈ Ioo (-1) 1) : -k ∈ Ioo (-1) 1 :=
  ⟨neg_lt_neg hk.2, neg_lt.mp hk.1⟩

namespace InitialNumericCert

variable (C : InitialNumericCert)

theorem dt_reflect (ht : t ∈ Ioo 0 1) (hk : k ∈ Icc (-1) 1) (z : ℝ) :
    dt C.g (t, k, z) = dt C.g (1 - t, -k, z) := by
  have he : (fun a => C.g (a, k, z)) = fun a => -C.g (1 - a, -k, z) :=
    funext fun a => C.g_reflect hk a z
  simp only [dt, lineDeriv, ite_eq_left (mem_Ioo.mp ht),
    ite_eq_left (mem_Ioo.mp (Ioo.one_sub_mem ht))]
  rw [he, deriv.fun_neg, deriv_comp_const_sub (fun a => C.g (a, -k, z)), neg_neg]

theorem dk_reflect (t : ℝ) (hk : k ∈ Ioo (-1) 1) (z : ℝ) :
    dk C.g (t, k, z) = dk C.g (1 - t, -k, z) := by
  have he : (fun a => C.g (t, a, z)) =ᶠ[𝓝 k] fun a => -C.g (1 - t, -a, z) := by
    filter_upwards [Icc_mem_nhds hk.1 hk.2] with a ha
    exact C.g_reflect ha t z
  simp only [dk, lineDeriv, ite_eq_left (mem_Ioo.mp hk),
    ite_eq_left (mem_Ioo.mp (neg_mem_Ioo hk))]
  rw [he.deriv_eq, deriv.fun_neg, deriv_comp_neg (fun a => C.g (1 - t, a, z)), neg_neg]

theorem dz_reflect (t : ℝ) (hk : k ∈ Icc (-1) 1) (hz : z ∈ Ioo 0 1) :
    dz C.g (t, k, z) = -dz C.g (1 - t, -k, z) := by
  have he : (fun x => C.g (t, k, x)) = fun x => -C.g (1 - t, -k, x) :=
    funext (C.g_reflect hk t)
  simp only [dz, lineDeriv, ite_eq_left (mem_Ioo.mp hz), he, deriv.fun_neg]

theorem B_reflect (ht : t ∈ Ioo 0 1) (hk : k ∈ Ioo (-1) 1) (hz : z ∈ Ioo 0 1) :
    B C.g (t, k, z) = B C.g (1 - t, -k, z) := by
  have hk' := Ioo_subset_Icc_self hk
  simp only [B, angular, w_reflect, c_reflect]
  rw [C.g_reflect hk' t z, C.dt_reflect ht hk' z, C.dk_reflect t hk z, C.dz_reflect t hk' hz]
  ring

theorem E_reflect (ht : t ∈ Ioo 0 1) (hk : k ∈ Ioo (-1) 1) (hz : z ∈ Ioo 0 1) (V : ℝ) :
    E C.g V (t, k, z) = E C.g V (1 - t, -k, z) := by
  simp only [E, l_reflect, C.dz_reflect t (Ioo_subset_Icc_self hk) hz, C.B_reflect ht hk hz,
    mul_neg, neg_sq]

theorem M_reflect (ht : t ∈ Ioo 0 1) (hk : k ∈ Icc (-1) 1) (z : ℝ) :
    M C.g (t, k, z) = M C.g (1 - t, -k, z) := by
  rw [M, M, C.dt_reflect ht hk z]

theorem lower_residuals (ht : t ∈ Ioo 0 (1 / 2)) (hk : k ∈ Ioo (-1) 1)
    (hz : z ∈ Ioo 0 1) (hs : z ≠ R (tau (1 - t)) (-k)) :
    E C.g (639 / 400) (t, k, z) = 0 ∧ M C.g (t, k, z) = 0 := by
  have ht' : t ∈ Ioo 0 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hr : 1 - t ∈ Ioo (1 / 2) 1 := ⟨by linarith [ht.2], sub_lt_self _ ht.1⟩
  rw [C.E_reflect ht' hk hz, C.M_reflect ht' (Ioo_subset_Icc_self hk) z]
  exact C.upper_residuals hr (neg_mem_Ioo hk) hz hs

end InitialNumericCert

private theorem ae_interior :
    ∀ᵐ P ∂volume.restrict Q, P ∈ Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1 := by
  rw [Q, Measure.volume_eq_prod, Measure.volume_eq_prod ℝ ℝ,
    Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc
      (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)).symm]
  exact ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))

private theorem ae_off_join : ∀ᵐ P ∂volume.restrict Q, P.1 ≠ 1 / 2 := by
  apply ae_restrict_of_ae
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (1 / 2 : ℝ))

private theorem ae_off_graph {r : ℝ × ℝ → ℝ} (hr : Measurable r) :
    ∀ᵐ P ∂volume.restrict Q, P.2.2 ≠ r (P.1, P.2.1) := by
  have hm : MeasurableSet {P : Params | P.2.2 ≠ r (P.1, P.2.1)} :=
    (measurableSet_eq_fun measurable_snd.snd
      (hr.comp (measurable_fst.prodMk measurable_snd.fst))).compl
  apply ae_restrict_of_ae
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hm]
  refine Eventually.of_forall fun t => ?_
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (Eventually.of_forall fun k =>
    Measure.ae_ne volume (r (t, k)))
  exact hm.preimage (measurable_prodMk_left (x := t))

theorem InitialNumericCert.residuals (C : InitialNumericCert) :
    ∀ᵐ P ∂volume.restrict Q, E C.g (639 / 400) P = 0 ∧ M C.g P = 0 := by
  have hu : Measurable (fun p : ℝ × ℝ => R (tau p.1) p.2) := by
    unfold R bias tau
    fun_prop
  have hl := hu.comp (show Measurable (fun p : ℝ × ℝ => (1 - p.1, -p.2)) by fun_prop)
  filter_upwards [ae_interior, ae_off_join, ae_off_graph hu, ae_off_graph hl]
    with P hP ht hs hr
  rcases ht.lt_or_gt with ht | ht
  · exact C.lower_residuals ⟨hP.1.1, ht⟩ hP.2.1 hP.2.2 hr
  · exact C.upper_residuals ⟨ht, hP.1.2⟩ hP.2.1 hP.2.2 hs

end DelaunayDirect.InitialReading
