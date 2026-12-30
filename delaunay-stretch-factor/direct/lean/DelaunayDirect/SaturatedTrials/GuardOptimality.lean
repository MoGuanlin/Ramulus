import DelaunayDirect.SaturatedTrials.GuardRates
import DelaunayDirect.SaturatedTrials.SmoothDifferential

namespace DelaunayDirect.SaturatedTrials

open Filter Topology

noncomputable section

namespace GuardChange

variable {m : ℕ} {P : Pattern m} (u : GuardChange P)

def smoothAlong (v t : ℝ) := (t • u).recover.smoothPart (P 0).w v

def differential (v : ℝ) := ∑ f, (P f).w * P.faceDifferential v u.rates f

theorem hasDerivAt_smoothAlong (hp : P.Strict) (v : ℝ) :
    HasDerivAt (u.smoothAlong v) (u.differential v) 0 :=
  (hp.hasRates_recover u).smoothPart hp v

def residualCost (t : ℝ) :=
  ∑ f, (t • u).recover.weight (P 0).w f * |(t • u).d f|

def costRate := ∑ f, (P f).w * |u.d f|

theorem residualCost_zero : u.residualCost 0 = 0 := by
  simp only [residualCost, smul_d, zero_mul, abs_zero, mul_zero, Finset.sum_const_zero]

private theorem hasDerivAt_signedCost (hp : P.Strict) :
    HasDerivAt (fun t : ℝ => ∑ f, (t • u).recover.weight (P 0).w f * (t * |u.d f|))
      u.costRate 0 := by
  unfold costRate
  refine HasDerivAt.fun_sum (A := fun f t =>
    (t • u).recover.weight (P 0).w f * (t * |u.d f|)) ?_
  intro f _
  have hw := (hp.hasRates_recover u).weight hp f
  simpa only [zero_mul, mul_zero, zero_add, zero_smul, hp.recover_zero, hp.coords_weight]
    using hw.fun_mul (hasDerivAt_mul_const |u.d f|)

theorem hasDerivWithinAt_cost_right (hp : P.Strict) :
    HasDerivWithinAt u.residualCost u.costRate (Set.Ici 0) 0 := by
  refine (u.hasDerivAt_signedCost hp).hasDerivWithinAt.congr_of_mem ?_ Set.self_mem_Ici
  intro t ht
  simp only [residualCost, smul_d, abs_mul, abs_of_nonneg (show 0 ≤ t from ht)]

theorem hasDerivWithinAt_cost_left (hp : P.Strict) :
    HasDerivWithinAt u.residualCost (-u.costRate) (Set.Iic 0) 0 := by
  refine (u.hasDerivAt_signedCost hp).neg.hasDerivWithinAt.congr_of_mem ?_ Set.self_mem_Iic
  intro t ht
  simp only [residualCost, smul_d, abs_mul, abs_of_nonpos (show t ≤ 0 from ht),
    neg_mul, mul_neg, Finset.sum_neg_distrib, Pi.neg_apply]

def FixesGuards := ∀ f, P.Tight f → u.slot f = 0

variable {u}

theorem Admissible.smul (hu : u.Admissible) {t : ℝ} (ht : 0 ≤ t) :
    (t • u).Admissible := by
  intro f hf
  rw [smul_slot]
  exact mul_nonneg ht (hu f hf)

theorem FixesGuards.admissible (hu : u.FixesGuards) : u.Admissible :=
  fun f hf => (hu f hf).ge

theorem FixesGuards.smul (hu : u.FixesGuards) (t : ℝ) : (t • u).FixesGuards := by
  intro f hf
  rw [smul_slot, hu f hf, mul_zero]

theorem fixesGuards_of_zero_slots (hs : u.1 = 0) : u.FixesGuards := by
  intro f _
  rw [slot, hs]
  exact zero_slot P f

theorem costRate_zero (hd : u.d = 0) : u.costRate = 0 := by
  simp only [costRate, hd, Pi.zero_apply, abs_zero, mul_zero, Finset.sum_const_zero]

variable (P : Pattern m)

def residualUnit (f : Fin (m + 1)) : GuardChange P := (0, 0, Pi.single f 1, 0, 0)

def slotUnit (f : Fin (m + 1)) : GuardChange P :=
  (fun j => if j.succ = f then 1 else 0, 0, 0, 0, 0)

def endUnit (j : Fin m) : GuardChange P := (0, Pi.single j 1, 0, 0, 0)

def labelUnit (j : P.FreeTrial) : GuardChange P := (0, 0, 0, Pi.single j 1, 0)

def initialUnit : GuardChange P := (0, 0, 0, 0, 1)

theorem costRate_residualUnit (f : Fin (m + 1)) :
    (residualUnit P f).costRate = (P f).w := by
  unfold costRate
  rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ f)]
  · simp [d, residualUnit]
  · intro g _ hgf
    simp [d, residualUnit, Pi.single_eq_of_ne hgf]

theorem slotUnit_slot {f : Fin (m + 1)} (hf : f ≠ 0) (g : Fin (m + 1)) :
    (slotUnit P f).slot g = if g = f then 1 else 0 := by
  cases g using Fin.cases <;> simp [slot, slotUnit, Ne.symm hf]

end GuardChange

namespace Attainment

open GuardChange

variable {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {W : DirectModel.PhysWord}
  (h : Attainment V k v P W) {u : GuardChange P}
include h

theorem smoothAlong_zero (u : GuardChange P) : u.smoothAlong v 0 = 0 := by
  rw [GuardChange.smoothAlong, zero_smul, h.strict.recover_zero, h.smoothPart_zero]

theorem eventually_ray_comparison (u : GuardChange P) :
    ∀ᶠ t : ℝ in 𝓝 0, (t • u).Admissible → u.smoothAlong v t ≤ u.residualCost t := by
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • u) := continuous_id'.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  exact ht.eventually h.eventually_guard_comparison

theorem differential_le (hu : u.Admissible) : u.differential v ≤ u.costRate := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (u.hasDerivAt_smoothAlong h.strict v)).2
  have hc := u.hasDerivWithinAt_cost_right h.strict
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at hc
  refine le_of_tendsto_of_tendsto hs hc ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h.eventually_ray_comparison u),
    self_mem_nhdsWithin] with t ht ht₀
  change 0 < t at ht₀
  simp only [slope_def_field, h.smoothAlong_zero, u.residualCost_zero, sub_zero]
  exact div_le_div_of_nonneg_right (ht (hu.smul ht₀.le)) ht₀.le

theorem neg_costRate_le (hu : u.FixesGuards) : -u.costRate ≤ u.differential v := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (u.hasDerivAt_smoothAlong h.strict v)).1
  have hc := u.hasDerivWithinAt_cost_left h.strict
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right] at hc
  refine le_of_tendsto_of_tendsto hc hs ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h.eventually_ray_comparison u),
    self_mem_nhdsWithin] with t ht ht₀
  change t < 0 at ht₀
  simp only [slope_def_field, h.smoothAlong_zero, u.residualCost_zero, sub_zero]
  exact div_le_div_of_nonpos_of_le ht₀.le (ht (hu.smul t).admissible)

theorem abs_differential_le (hu : u.FixesGuards) : |u.differential v| ≤ u.costRate :=
  abs_le.mpr ⟨h.neg_costRate_le hu, h.differential_le hu.admissible⟩

theorem differential_nonpos (hu : u.Admissible) (hd : u.d = 0) : u.differential v ≤ 0 :=
  (h.differential_le hu).trans_eq (costRate_zero hd)

theorem free_differential (hu : u.FixesGuards) (hd : u.d = 0) : u.differential v = 0 :=
  abs_nonpos_iff.mp ((h.abs_differential_le hu).trans_eq (costRate_zero hd))

theorem residual_partial (f : Fin (k - 1 + 1)) :
    |(residualUnit P f).differential v| ≤ (P f).w :=
  (h.abs_differential_le (u := residualUnit P f) (fixesGuards_of_zero_slots rfl)).trans_eq
    (costRate_residualUnit P f)

theorem guard_partial {f : Fin (k - 1 + 1)} (ht : P.Tight f) :
    (slotUnit P f).differential v ≤ 0 := by
  refine h.differential_nonpos ?_ rfl
  intro g _
  rw [slotUnit_slot P (h.strict.tight_internal ht).1]
  split <;> simp

theorem slack_start_partial {f : Fin (k - 1 + 1)} (hf : f ≠ 0) (hs : ¬P.Tight f) :
    (slotUnit P f).differential v = 0 := by
  refine h.free_differential ?_ rfl
  intro g hg
  rw [slotUnit_slot P hf, ite_eq_right (show g ≠ f from fun e => hs (e ▸ hg))]

theorem end_partial (j : Fin (k - 1)) : (endUnit P j).differential v = 0 :=
  h.free_differential (fixesGuards_of_zero_slots rfl) rfl

theorem label_partial (j : P.FreeTrial) : (labelUnit P j).differential v = 0 :=
  h.free_differential (fixesGuards_of_zero_slots rfl) rfl

theorem initial_partial : (initialUnit P).differential v = 0 :=
  h.free_differential (fixesGuards_of_zero_slots rfl) rfl

end Attainment

end

end DelaunayDirect.SaturatedTrials
