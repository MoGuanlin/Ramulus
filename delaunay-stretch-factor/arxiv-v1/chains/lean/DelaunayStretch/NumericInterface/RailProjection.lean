module

public import DelaunayStretch.NumericInterface.RailSupport
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Calibration
open Real Set

def RailArc.prefix (arc : RailArc) (z : ℝ) : RailArc := ⟨arc.start, z⟩

def RailArc.suffix (arc : RailArc) (z : ℝ) : RailArc := ⟨z, arc.finish⟩

namespace RailArc

variable (arc : RailArc) (B : ℝ)

def projection : ℝ := sin (arc.start - B) - sin (arc.finish - B)

def average : ℝ := arc.projection B / arc.span

def excess : ℝ := arc.projection B - railK * arc.span

def initialLoss : ℝ := railK * (arc.start - B - π / 6) - sin (arc.start - B) + 1 / 2

private theorem hasDerivAt_sin_sub (A : ℝ) :
    HasDerivAt (fun t => sin (t - B)) (cos (A - B)) A := by
  simpa only [mul_one] using ((hasDerivAt_id' A).sub_const B).sin

private theorem continuous_cos_sub : Continuous (fun A => cos (A - B)) :=
  continuous_cos.comp (continuous_id.sub continuous_const)

theorem integral_projection :
    (∫ A in arc.finish..arc.start, cos (A - B)) = arc.projection B :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => sin (t - B))
    (fun A _ => hasDerivAt_sin_sub B A)
    ((continuous_cos_sub B).intervalIntegrable _ _)

theorem integral_excess :
    (∫ A in arc.finish..arc.start, cos (A - B) - railK) = arc.excess B := by
  rw [intervalIntegral.integral_sub ((continuous_cos_sub B).intervalIntegrable _ _)
    intervalIntegrable_const,
    integral_projection, intervalIntegral.integral_const, smul_eq_mul, mul_comm _ railK]
  rfl

theorem integral_loss :
    (∫ A in arc.finish..arc.start, railK - cos (A - B)) = -arc.excess B := by
  rw [← integral_excess, ← intervalIntegral.integral_neg]
  simp only [neg_sub]

theorem excess_split (z : ℝ) :
    (arc.prefix z).excess B + (arc.suffix z).excess B = arc.excess B := by
  simp only [excess, projection, span, RailArc.prefix, suffix]
  ring

variable {arc B} {z : ℝ}

theorem excess_nonneg_iff (h : arc.finish < arc.start) :
    0 ≤ arc.excess B ↔ railK ≤ arc.average B := by
  rw [excess, sub_nonneg, average, le_div_iff₀ (show 0 < arc.span from sub_pos.mpr h)]

theorem excess_pos_iff (h : arc.finish < arc.start) :
    0 < arc.excess B ↔ railK < arc.average B := by
  rw [excess, sub_pos, average, lt_div_iff₀ (show 0 < arc.span from sub_pos.mpr h)]

theorem exists_average_eq (B : ℝ) (h : arc.finish < arc.start) :
    ∃ A ∈ Ioo arc.finish arc.start, arc.average B = cos (A - B) := by
  obtain ⟨A, hA, he⟩ := exists_hasDerivAt_eq_slope (fun t => sin (t - B))
    (fun t => cos (t - B)) h (fun t _ => (hasDerivAt_sin_sub B t).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_sin_sub B t)
  exact ⟨A, hA, he.symm⟩

private theorem min_cos_le {u v t : ℝ} (hu : -π ≤ u) (hv : v ≤ π) (ht : t ∈ Icc u v) :
    min (cos u) (cos v) ≤ cos t := by
  rcases le_total t 0 with h | h
  · refine (min_le_left _ _).trans ?_
    rw [← cos_neg u, ← cos_neg t]
    exact cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h) (neg_le.mp hu) (neg_le_neg ht.1)
  · exact (min_le_right _ _).trans (cos_le_cos_of_nonneg_of_le_pi h hv ht.2)

private theorem average_le_of_split {m : ℝ} (hz : z ∈ Ioo arc.finish arc.start)
    (hp : (arc.prefix z).average B ≤ m) (hs : (arc.suffix z).average B ≤ m) :
    arc.average B ≤ m := by
  simp only [average, projection, span, RailArc.prefix, suffix] at hp hs ⊢
  rw [div_le_iff₀ (sub_pos.mpr (hz.1.trans hz.2))]
  linarith only [(div_le_iff₀ (sub_pos.mpr hz.2)).mp hp, (div_le_iff₀ (sub_pos.mpr hz.1)).mp hs]

private theorem split_averages (hy : B - π ≤ arc.finish) (hx : arc.start ≤ B + π)
    (hz : z ∈ Ioo arc.finish arc.start) :
    min (cos (arc.start - B)) (arc.average B) ≤ (arc.prefix z).average B ∧
    min (cos (arc.finish - B)) (arc.average B) ≤ (arc.suffix z).average B := by
  obtain ⟨p, hp, ep⟩ := exists_average_eq (arc := arc.prefix z) B hz.2
  obtain ⟨s, hs, es⟩ := exists_average_eq (arc := arc.suffix z) B hz.1
  change p ∈ Ioo z arc.start at hp
  change s ∈ Ioo arc.finish z at hs
  have hmid := sub_le_sub_right (hs.2.trans hp.1).le B
  constructor
  · have h := min_cos_le (show -π ≤ s - B by linarith only [hy, hs.1])
      (show arc.start - B ≤ π by linarith only [hx]) ⟨hmid, sub_le_sub_right hp.2.le B⟩
    rw [← ep, ← es, min_comm, min_le_iff] at h
    exact min_le_iff.mpr (h.imp_right (average_le_of_split hz le_rfl))
  · have h := min_cos_le (show -π ≤ arc.finish - B by linarith only [hy])
      (show p - B ≤ π by linarith only [hx, hp.2]) ⟨sub_le_sub_right hs.1.le B, hmid⟩
    rw [← ep, ← es, min_le_iff] at h
    exact min_le_iff.mpr (h.imp_right fun e => average_le_of_split hz e le_rfl)

theorem average_prefix (hy : B - π ≤ arc.finish) (hx : arc.start ≤ B + π)
    (hz : z ∈ Ico arc.finish arc.start) :
    min (cos (arc.start - B)) (arc.average B) ≤ (arc.prefix z).average B := by
  rcases hz.1.eq_or_lt with h | h
  · rw [← h]
    exact min_le_right _ _
  exact (split_averages hy hx ⟨h, hz.2⟩).1

theorem average_suffix (hy : B - π ≤ arc.finish) (hx : arc.start ≤ B + π)
    (hz : z ∈ Ioc arc.finish arc.start) :
    min (cos (arc.finish - B)) (arc.average B) ≤ (arc.suffix z).average B := by
  rcases hz.2.eq_or_lt with h | h
  · rw [h]
    exact min_le_right _ _
  exact (split_averages hy hx ⟨hz.1, h⟩).2

theorem initialLoss_eq (arc : RailArc) (B : ℝ) :
    arc.initialLoss B = -(arc.prefix (B + π / 6)).excess B := by
  simp only [initialLoss, excess, projection, span, RailArc.prefix, add_sub_cancel_left,
    sin_pi_div_six]
  ring

theorem integral_initialLoss (arc : RailArc) (B : ℝ) :
    (∫ A in (B + π / 6)..arc.start, railK - cos (A - B)) = arc.initialLoss B := by
  rw [initialLoss_eq]
  exact (arc.prefix (B + π / 6)).integral_loss B

theorem initialLoss_pos (h : B + π / 6 < arc.start) (hx : arc.start ≤ B + π) :
    0 < arc.initialLoss B := by
  rw [← integral_initialLoss]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_const.sub (continuous_cos_sub B)).intervalIntegrable _ _) ?_ h
  intro A hA
  rw [sub_pos, ← cos_pi_div_six_eq_railK]
  exact cos_lt_cos_of_nonneg_of_le_pi (by linarith only [pi_pos])
    (by linarith only [hA.2, hx]) (by linarith only [hA.1])

theorem excess_nonneg_of_near (h : arc.finish ≤ arc.start)
    (hy : B - π / 6 ≤ arc.finish) (hx : arc.start ≤ B + π / 6) : 0 ≤ arc.excess B := by
  rw [← integral_excess]
  refine intervalIntegral.integral_nonneg h fun A hA => sub_nonneg.mpr ?_
  rw [← cos_pi_div_six_eq_railK, ← cos_abs (A - B)]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [pi_pos])
  exact abs_le.mpr ⟨by linarith only [hA.1, hy], by linarith only [hA.2, hx]⟩

private theorem prefix_loss_le_of_far (hz : arc.finish ≤ z)
    (hfar : ∀ A ∈ Icc arc.finish z, |A - B| ∈ Icc (π / 6) π) :
    -(arc.prefix z).excess B ≤ -arc.excess B := by
  rw [neg_le_neg_iff, ← arc.excess_split B z]
  apply add_le_of_nonpos_right
  rw [← neg_nonneg, ← integral_loss]
  refine intervalIntegral.integral_nonneg hz fun A hA => sub_nonneg.mpr ?_
  rw [← cos_pi_div_six_eq_railK, ← cos_abs (A - B)]
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith only [pi_pos]) (hfar A hA).2 (hfar A hA).1

theorem prefix_loss_le_initialLoss (hl : B - π / 6 ≤ z) (hu : z ≤ B + π) :
    -(arc.prefix z).excess B ≤ arc.initialLoss B := by
  rw [initialLoss_eq]
  rcases le_total z (B + π / 6) with h | h
  · have he : 0 ≤ (⟨B + π / 6, z⟩ : RailArc).excess B := excess_nonneg_of_near h hl le_rfl
    exact neg_le_neg ((le_add_of_nonneg_right he).trans_eq
      ((arc.prefix z).excess_split B (B + π / 6)))
  · refine prefix_loss_le_of_far (arc := arc.prefix (B + π / 6)) h ?_
    intro A hA
    have ha : B + π / 6 ≤ A := hA.1
    rw [abs_of_nonneg (show 0 ≤ A - B by linarith only [ha, pi_pos])]
    exact ⟨by linarith only [ha], by linarith only [hA.2, hu]⟩

theorem prefix_loss_le_max (hy : B - π ≤ arc.finish) (hx : arc.start ≤ B + π)
    (hz : z ∈ Icc arc.finish arc.start) :
    -(arc.prefix z).excess B ≤ max (arc.initialLoss B) (-arc.excess B) := by
  rcases le_total (B - π / 6) z with h | h
  · exact (prefix_loss_le_initialLoss h (hz.2.trans hx)).trans (le_max_left _ _)
  · refine le_trans (prefix_loss_le_of_far hz.1 ?_) (le_max_right _ _)
    intro A hA
    rw [abs_of_nonpos (show A - B ≤ 0 by linarith only [hA.2, h, pi_pos])]
    exact ⟨by linarith only [hA.2, h], by linarith only [hA.1, hy]⟩

theorem prefix_loss_le (hy : B - π ≤ arc.finish) (hx : arc.start ≤ B + π)
    (hstart : B + π / 6 < arc.start) (h : 0 ≤ arc.excess B ∨ B - π / 6 ≤ arc.finish)
    (hz : z ∈ Icc arc.finish arc.start) :
    -(arc.prefix z).excess B ≤ arc.initialLoss B := by
  rcases h with he | hf
  · exact (prefix_loss_le_max hy hx hz).trans
      (max_le le_rfl ((neg_nonpos.mpr he).trans (initialLoss_pos hstart hx).le))
  · exact prefix_loss_le_initialLoss (hf.trans hz.1) (hz.2.trans hx)

end RailArc
end DelaunayStretch.Calibration
