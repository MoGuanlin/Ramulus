module

public import DelaunayDirect.SignChanges.ScalarTests
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace DelaunayDirect.SignChanges

open Set intervalIntegral
open MeasureTheory (volume)

noncomputable section

theorem exit_displacement {A F T : ℝ} {f j jp : ℝ → ℝ} (hAF : A ≤ F)
    (hf : ∀ x ∈ Icc A F, HasDerivWithinAt f (j x) (Icc A F) x)
    (hj : ∀ x ∈ Icc A F, HasDerivWithinAt j (jp x) (Icc A F) x)
    (hfF : f F = T) (hjF : j F = 1) (hle : ∀ x ∈ Icc A F, j x ≤ 1)
    (hjp : ∀ x ∈ Icc A F, CornerJ (jp x)) :
    F - (A - f A) - T ∈ Icc 0 ((F - A) ^ 2) := by
  have hc := HasDerivWithinAt.continuousOn hj
  have hbound (x) (hx : x ∈ Icc A F) : 1 - j x ≤ 2 * (F - x) := by
    rw [← hjF]
    refine (convex_Icc A F).image_sub_le_mul_sub_of_deriv_le hc
      (fun z hz => ((hj z (interior_subset hz)).mono interior_subset).differentiableWithinAt)
      ?_ x hx F (right_mem_Icc.mpr hAF) hx.2
    intro z hz
    rw [((hj z (interior_subset hz)).hasDerivAt (mem_interior_iff_mem_nhds.mp hz)).deriv]
    exact (show jp z < 2 from hjp z (interior_subset hz)).le
  have hi : IntervalIntegrable (fun x => 1 - j x) volume A F :=
    (continuousOn_const.sub hc).intervalIntegrable_of_Icc hAF
  have hi' : IntervalIntegrable (fun x => 2 * (F - x)) volume A F :=
    (by fun_prop : Continuous (fun x : ℝ => 2 * (F - x))).intervalIntegrable _ _
  have hd := integral_eq_sub_of_hasDerivAt_of_le hAF
    (continuousOn_id.sub (HasDerivWithinAt.continuousOn hf))
    (fun x hx => (hasDerivAt_id x).sub
      ((hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))) hi
  have hq := integral_eq_sub_of_hasDerivAt_of_le (f := fun x => -((F - x) ^ 2)) hAF
    (by fun_prop) (fun x _ => by
      simpa using! (((hasDerivAt_id' x).const_sub F).pow 2).neg) hi'
  have h₁ := integral_nonneg (μ := volume) hAF (f := fun x => 1 - j x)
    (fun x hx => sub_nonneg.mpr (hle x hx))
  have h₂ := integral_mono_on hAF hi hi' hbound
  simp only [Pi.sub_apply, id_eq, hfF] at hd
  constructor <;> linarith

structure CornerTrace (ξ η : ℝ) where
  val : ℝ → ℝ
  dA : ℝ → ℝ
  dy : ℝ → ℝ
  cont : ContinuousOn val (Icc 0 1)
  contA : ContinuousOn dA (Icc 0 1)
  contY : ContinuousOn dy (Icc 0 1)
  slope : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt val (dy q * η - dA q * ξ) q

def segmentAvg (d : ℝ → ℝ) : ℝ := ∫ q in (0 : ℝ)..1, d q

theorem CornerTrace.increment {ξ η : ℝ} (Q : CornerTrace ξ η) :
    Q.val 1 - Q.val 0 = segmentAvg Q.dy * η - segmentAvg Q.dA * ξ := by
  have hy := (Q.contY.intervalIntegrable_of_Icc (μ := volume) zero_le_one).mul_const η
  have hA := (Q.contA.intervalIntegrable_of_Icc (μ := volume) zero_le_one).mul_const ξ
  rw [← integral_eq_sub_of_hasDerivAt_of_le zero_le_one Q.cont Q.slope (hy.sub hA),
    integral_sub hy hA, integral_mul_const, integral_mul_const]
  rfl

theorem segmentAvg_mem {d : ℝ → ℝ} (hd : ContinuousOn d (Icc 0 1)) :
    ∃ q ∈ Icc (0 : ℝ) 1, segmentAvg d = d q := by
  rw [← uIcc_of_le zero_le_one] at hd
  obtain ⟨q, hq, he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg hd
    (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) (fun _ _ => zero_le_one)
  exact ⟨q, by simpa [uIcc_of_le zero_le_one] using hq,
    by simpa [segmentAvg, integral_const] using he⟩

end

end DelaunayDirect.SignChanges
