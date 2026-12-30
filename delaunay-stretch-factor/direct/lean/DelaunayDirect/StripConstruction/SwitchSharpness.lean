import DelaunayDirect.StripConstruction.SwitchKnotBound
import DelaunayDirect.StripConstruction.SwitchPerturbation

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set Filter Topology DirectModel

variable {b : ℝ}

def SwitchRun.StrictFolds {n : ℕ} (w : SwitchRun n) : Prop :=
  ∀ i j : Fin n, i.succ = j.castSucc → (w.q i).θ - (w.q i).δ < (w.q j).θ

namespace SwitchSchedule

theorem eventually_strict_surplus (hb : 0 < b) (h1 : b ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ h : SwitchSchedule b n, ∀ e : ActiveEdge,
      e.D + (h.perturbed.finish e).D < h.perturbed.length e := by
  have hc := tendsto_natCast_atTop_atTop.const_div_atTop (perturbationConst b)
  filter_upwards [eventually_tied_surplus_lower hb h1,
    hc.eventually_lt_const (half_pos (surplusCoeff_pos hb h1))] with n hsur hsmall
  obtain ⟨h, _, hl⟩ := hsur
  have hcost : perturbationConst b / (n : ℝ) ^ 3 < surplusCoeff b / (2 * (n : ℝ) ^ 2) := by
    rw [pow_succ', ← div_div, ← div_div]
    exact div_lt_div_of_pos_right hsmall (pow_pos h.n_pos 2)
  refine ⟨h, fun e => (h.perturbed.surplus_pos_iff e).mp ?_⟩
  exact (sub_lt_self_iff _).mp
    ((abs_sub_le_iff.mp (h.surplus_error e)).2.trans_lt (hcost.trans (hl e)))

theorem tendsto_tied_ratio (hb : 0 < b) (h1 : b ≤ 1) :
    Tendsto (fun n : ℕ => sin (R_b b - 1 / (n : ℝ) ^ 2) /
      sin (T_b b - 1 / (n : ℝ) ^ 2)) atTop (𝓝 (d_ratio b)) := by
  have hu : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have hs (x : ℝ) : Tendsto (fun n : ℕ => sin (x - 1 / (n : ℝ) ^ 2)) atTop (𝓝 (sin x)) := by
    simpa only [sub_zero, Function.comp_def] using (continuous_sin.tendsto _).comp (hu.const_sub x)
  exact (hs (R_b b)).div (hs (T_b b)) (sin_T_pos hb h1).ne'

theorem eventually_ratio_close (hb : 0 < b) (h1 : b ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (h : SwitchSchedule b n) (e : ActiveEdge),
      |h.perturbed.ratio e - d_ratio b| < ε := by
  have hc : Tendsto (fun n : ℕ => 4 * logSlope b / (n : ℝ) ^ 3) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_div_atTop _
  filter_upwards [hc.eventually_lt_const (half_pos hε),
    Metric.tendsto_nhds.mp (tendsto_tied_ratio hb h1) _ (half_pos hε)] with n hsmall ht h e
  rw [Real.dist_eq, ← h.tied_ratio e] at ht
  exact (abs_sub_le _ (h.tied.ratio e) _).trans_lt
    ((add_lt_add ((h.ratio_error e).trans_lt hsmall) ht).trans_eq (add_halves ε))

theorem tendsto_perturbed_ratio (hb : 0 < b) (h1 : b ≤ 1) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, ∃ (h : SwitchSchedule b n) (e : ActiveEdge),
      ρ n = h.perturbed.ratio e) :
    Tendsto ρ atTop (𝓝 (d_ratio b)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hρ, eventually_ratio_close hb h1 hε] with n hr hc
  obtain ⟨h, e, he⟩ := hr
  rw [he, Real.dist_eq]
  exact hc h e

theorem eventually_strict_run (hb : 0 < b) (h1 : b ≤ 1) {a : ℝ} (ha : a < d_ratio b) :
    ∀ᶠ n : ℕ in atTop, ∃ h : SwitchSchedule b n,
      h.perturbed.b = b ∧ h.perturbed.StrictFolds ∧
      (∀ i : Fin n, (h.perturbed.q i).θ < π / 2) ∧
      ∀ e : ActiveEdge, e.D + (h.perturbed.finish e).D < h.perturbed.length e ∧
        h.perturbed.ratio e ∈ Ioo a (d_ratio b) := by
  filter_upwards [eventually_strict_surplus hb h1,
    eventually_ratio_close hb h1 (sub_pos.mpr ha)] with n hs hc
  obtain ⟨h, hlen⟩ := hs
  have ht : h.perturbed.b = b := h.turn _
  refine ⟨h, ht, h.strict_fold, fun i => ?_, fun e => ⟨hlen e, ?_, ?_⟩⟩
  · exact (angleRange_subset hb h1 (h.angles_mem (right_mem_Icc.mpr (gap_pos h.hn).le) i).1).2
  · linarith only [(abs_lt.mp (hc h e)).1]
  · exact (h.perturbed.ratio_lt_d_ratio e (hlen e).le).trans_eq (congrArg d_ratio ht)

end SwitchSchedule

namespace SwitchRun

variable (e : ActiveEdge)

def ratios (b : ℝ) : Set ℝ :=
  {ρ | ∃ (n : ℕ) (w : SwitchRun n), w.b = b ∧
    e.D + (w.finish e).D ≤ w.length e ∧ w.ratio e = ρ}

def strictRatios (b : ℝ) : Set ℝ :=
  {ρ | ∃ (n : ℕ) (w : SwitchRun n), w.b = b ∧ w.StrictFolds ∧
    e.D + (w.finish e).D < w.length e ∧ w.ratio e = ρ}

theorem strictRatios_subset (b : ℝ) : strictRatios e b ⊆ ratios e b := by
  rintro ρ ⟨n, w, ht, _, hs, hr⟩
  exact ⟨n, w, ht, hs.le, hr⟩

theorem ratios_subset_Iio (b : ℝ) : ratios e b ⊆ Iio (d_ratio b) := by
  rintro ρ ⟨n, w, rfl, hs, rfl⟩
  exact w.ratio_lt_d_ratio e hs

theorem isLUB_strictRatios (hb : 0 < b) (h1 : b ≤ 1) :
    IsLUB (strictRatios e b) (d_ratio b) := by
  refine ⟨fun _ hρ => (ratios_subset_Iio e b (strictRatios_subset e b hρ)).le, ?_⟩
  intro a ha
  by_contra! hlt
  obtain ⟨n, h, ht, hf, _, hr⟩ := (SwitchSchedule.eventually_strict_run hb h1 hlt).exists
  exact (hr e).2.1.not_ge (ha ⟨n, h.perturbed, ht, hf, (hr e).1, rfl⟩)

theorem isLUB_ratios (hb : 0 < b) (h1 : b ≤ 1) : IsLUB (ratios e b) (d_ratio b) :=
  ⟨fun _ hρ => (ratios_subset_Iio e b hρ).le, fun _ ha =>
    (isLUB_strictRatios e hb h1).2 (upperBounds_mono_set (strictRatios_subset e b) ha)⟩

theorem sharp_ratio (hb : 0 < b) (h1 : b ≤ 1) :
    sSup (ratios e b) = d_ratio b ∧ sSup (strictRatios e b) = d_ratio b ∧
      d_ratio b ∉ ratios e b := by
  exact ⟨(isLUB_ratios e hb h1).sSup_eq, (isLUB_strictRatios e hb h1).sSup_eq,
    fun h => lt_irrefl (d_ratio b) (ratios_subset_Iio e b h)⟩

end SwitchRun
end DelaunayDirect.StripConstruction
