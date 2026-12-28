module

public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueDivergence
public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Fin.Tuple

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Function MeasureTheory Set
open scoped ContDiff

section Slicing

theorem integral_Icc_eq_integral_insertNth {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IntegrableOn f (Icc a b)) (j : Fin (n + 1)) :
    (∫ x in Icc a b, f x) =
      ∫ y in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
        ∫ u in Icc (a j) (b j), f (j.insertNth u y) := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).symm _
  have hbox : e ⁻¹' Icc a b = Icc (a j) (b j) ×ˢ Icc (a ∘ j.succAbove) (b ∘ j.succAbove) :=
    Set.ext fun _ => Fin.insertNth_mem_Icc
  have hi := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hf
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding f (Icc a b)]
  rw [IntegrableOn] at hi
  rw [hbox, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi ⊢
  exact integral_prod_symm _ hi

theorem integral_Icc_eq_zero_of_integral_update_eq_zero {n : ℕ} {a b : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Icc a b)) (j : Fin n)
    (hz : ∀ x ∈ Icc a b, (∫ u in Icc (a j) (b j), f (update x j u)) = 0) :
    (∫ x in Icc a b, f x) = 0 := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    rw [integral_Icc_eq_integral_insertNth hf j]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hx : j.insertNth (a j) y ∈ Icc a b :=
      Fin.insertNth_mem_Icc.mpr ⟨left_mem_Icc.mpr (hab j), hy⟩
    simpa only [Fin.update_insertNth] using hz _ hx

end Slicing

variable {k : ℕ} {r t : ℝ} {F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ}
    {φ : (Fin (k + k) → ℝ) → ℝ}
    (hF : ∀ t ∈ Icc 0 1, ∀ x ∈ realBox k r, ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : ContDiff ℝ ∞ φ)

include hF hφ

theorem continuousOn_spatialPartial_jacobianFlux_slice (ht : t ∈ Icc 0 1)
    (j : Fin (k + k)) :
    ContinuousOn (fun x => spatialPartial (jacobianFlux F φ j t) x j) (realBox k r) :=
  (continuousOn_spatialPartial_jacobianFlux hF hφ j).comp
    (Continuous.prodMk_right t).continuousOn fun _ hx => ⟨ht, hx⟩

theorem integrableOn_spatialPartial_jacobianFlux (ht : t ∈ Icc 0 1) (j : Fin (k + k)) :
    IntegrableOn (fun x => spatialPartial (jacobianFlux F φ j t) x j) (realBox k r) :=
  (continuousOn_spatialPartial_jacobianFlux_slice hF hφ ht j).integrableOn_Icc

theorem deriv_jacobianIntegrand_eqOn_divergence (ht : t ∈ Icc 0 1) :
    EqOn (fun x => deriv (fun s => jacobianIntegrand F φ s x) t)
      (fun x => ∑ j, spatialPartial (jacobianFlux F φ j t) x j) (realBox k r) :=
  fun x hx => (hasDerivAt_jacobianIntegrand (hF t ht x hx) (hφ.differentiable (by simp) _)).deriv

theorem integral_spatialPartial_jacobianFlux_line_eq_sub (ht : t ∈ Icc 0 1)
    {x : Fin (k + k) → ℝ} (hx : x ∈ realBox k r) (j : Fin (k + k)) :
    (∫ u in Icc (-r) r, spatialPartial (jacobianFlux F φ j t) (update x j u) j) =
      jacobianFlux F φ j t (update x j r) - jacobianFlux F φ j t (update x j (-r)) := by
  have h : -r ≤ r := (hx.1 j).trans (hx.2 j)
  have hc : ContinuousOn (fun u => spatialPartial (jacobianFlux F φ j t) (update x j u) j)
      (Icc (-r) r) :=
    (continuousOn_spatialPartial_jacobianFlux_slice hF hφ ht j).comp
      ((continuous_const (y := x)).update j continuous_id).continuousOn
      fun _ hu => update_mem_realBox hx j hu
  have hd (u : ℝ) (hu : u ∈ uIcc (-r) r) :=
    hasDerivAt_jacobianFlux_line (hF t ht) hφ hx j (u := u) (by rwa [uIcc_of_le h] at hu)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc h)

namespace CylinderCutoff

variable (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) (hr : 0 < r)

include hw hr

theorem integral_spatialPartial_jacobianFlux_line (ht : t ∈ Icc 0 1)
    {x : Fin (k + k) → ℝ} (hx : x ∈ realBox k r) (j : Fin (k + k)) :
    (∫ u in Icc (-r) r, spatialPartial (jacobianFlux F φ j t) (update x j u) j) = 0 := by
  obtain ⟨hl, hu⟩ := hw.jacobianFlux_endpoints hr ht hx j
  rw [integral_spatialPartial_jacobianFlux_line_eq_sub hF hφ ht hx j, hu, hl, sub_self]

theorem integral_spatialPartial_jacobianFlux (ht : t ∈ Icc 0 1) (j : Fin (k + k)) :
    (∫ x in realBox k r, spatialPartial (jacobianFlux F φ j t) x j) = 0 :=
  integral_Icc_eq_zero_of_integral_update_eq_zero (fun _ => neg_le_self hr.le)
    (integrableOn_spatialPartial_jacobianFlux hF hφ ht j) j fun _ hx =>
      hw.integral_spatialPartial_jacobianFlux_line hF hφ hr ht hx j

theorem integral_divergence_jacobianFlux (ht : t ∈ Icc 0 1) :
    (∫ x in realBox k r, ∑ j, spatialPartial (jacobianFlux F φ j t) x j) = 0 := by
  rw [integral_finsetSum _ (fun j _ => integrableOn_spatialPartial_jacobianFlux hF hφ ht j)]
  exact Finset.sum_eq_zero fun j _ => hw.integral_spatialPartial_jacobianFlux hF hφ hr ht j

theorem integral_deriv_jacobianIntegrand (ht : t ∈ Icc 0 1) :
    (∫ x in realBox k r, deriv (fun s => jacobianIntegrand F φ s x) t) = 0 :=
  (setIntegral_congr_fun measurableSet_Icc (deriv_jacobianIntegrand_eqOn_divergence hF hφ ht)).trans
    (hw.integral_divergence_jacobianFlux hF hφ hr ht)

end CylinderCutoff

end DelaunayDirect.SaturatedPrice.SimultaneousValue
