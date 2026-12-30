import DelaunayDirect.SaturatedTrials.PhysicalAttainment
import DelaunayDirect.SaturatedTrials.ReducedAttainment
import DelaunayDirect.SaturatedTrials.Stationarity
import DelaunayDirect.SaturatedTrials.TrialSlack
import DelaunayDirect.SaturatedTrials.TrialTightRight
import DelaunayDirect.SaturatedTrials.TrialTightCurvature
import DelaunayDirect.SaturatedTrials.TrialHorizontalDerivatives
import DelaunayDirect.SaturatedTrials.TrialRemainders

namespace DelaunayDirect.SaturatedTrials

open Real Filter Topology

noncomputable def Pattern.FreeTrial.Y {m : ℕ} {P : Pattern m} (t : P.FreeTrial) (v : ℝ) :=
  P.Y v t.left

theorem Attainment.trial_stationarity {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)}
    {U : DirectModel.PhysWord} (h : Attainment V k v P U) (t : P.FreeTrial) :
    t.Y v = P.Y v t.right ∧
    P.N v t.left = t.Q v * sin t.i + t.Z v (t.Y v) * cos t.i ∧
    P.N v t.right = t.Q v * sin t.j + t.Z v (t.Y v) * cos t.j :=
  ⟨h.Y_agree t, h.free_trial_equations t⟩

theorem Attainment.trial_sums {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)}
    {U : DirectModel.PhysWord} (h : Attainment V k v P U) (t : P.FreeTrial) :
    t.M v (t.Y v) = t.DL - t.z * t.Y v * sin t.i ∧
    t.N v (t.Y v) = t.DR / t.r + t.z * t.Y v * sin t.j ∧
    t.M v (t.Y v) + t.r * t.N v (t.Y v) = t.W v :=
  ⟨t.M_eq h.strict h.sum_b_zero _, t.N_eq h.strict _ _, t.M_add_r_mul_N h.strict _ _⟩

theorem Attainment.trial_M_N_pos {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)}
    {U : DirectModel.PhysWord} (h : Attainment V k v P U) (t : P.FreeTrial) :
    0 < t.M v (t.Y v) ∧ 0 < t.N v (t.Y v) :=
  ⟨t.M_pos h.strict h.sum_b_zero (h.abs_Y_le t.left),
    t.N_pos h.strict v (h.abs_Y_le t.left)⟩

theorem Attainment.trial_multipliers {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)}
    {U : DirectModel.PhysWord} (h : Attainment V k v P U) (t : P.FreeTrial)
    (hl : 0 < P.p t.left) :
    t.Y v = t.H v t.i + P.ρ v t.left ∧
    t.Y v = t.H v t.j + t.τ * P.ρ v t.right := by
  constructor
  · rw [t.H_i h.strict, Pattern.FreeTrial.Y, h.Y_eq, Pattern.ε, ite_eq_left hl.le, one_mul]
  · rw [(h.trial_stationarity t).1, t.H_j h.strict, h.Y_eq, Pattern.FreeTrial.τ]

theorem Attainment.trial_objective_eq {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)}
    {U : DirectModel.PhysWord} (h : Attainment V k v P U) (t : P.FreeTrial)
    (hl : 0 < P.p t.left) :
    t.normalizedObjective v =ᶠ[𝓝 0] fun ξ =>
      (t.DL - t.𝒜 v - t.Y v * t.z * sin t.i) +
      t.horizontalMain v (t.Y v) (P.N v t.left) (P.N v t.right) ξ +
      t.cosineTerms v ξ + t.sineRemainder v ξ - t.balanceCorrection v ξ := by
  obtain ⟨hi, hj⟩ := h.trial_multipliers t hl
  filter_upwards [t.eventually_variation h.strict] with ξ hξ
  exact (t.normalizedObjective_eq v ξ).trans (congrArg (· - t.balanceCorrection v ξ)
    (t.horizontal_eq h.strict hξ hi hj (Pattern.ρ_of_slack v)))

theorem Attainment.trial_horizontalMain_derivatives {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)}
    {U : DirectModel.PhysWord} (h : Attainment V k v P U) (t : P.FreeTrial) :
    HasDerivAt (t.horizontalMain v (t.Y v) (P.N v t.left) (P.N v t.right)) 0 0 ∧
    HasDerivAt (deriv (t.horizontalMain v (t.Y v) (P.N v t.left) (P.N v t.right)))
      (t.Li v (t.Y v) * t.bi ^ 2 + t.r * t.Lj v (t.Y v) * t.bj ^ 2) 0 := by
  obtain ⟨_, hi, hj⟩ := h.trial_stationarity t
  exact t.horizontalMain_derivatives h.strict hi hj (h.trial_sums t).2.1

theorem Attainment.trial_objective_derivatives {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)}
    {U : DirectModel.PhysWord} (h : Attainment V k v P U) (t : P.FreeTrial)
    (lo : 159 / 100 ≤ V) (hl : 0 < P.p t.left) :
    HasDerivAt (t.normalizedObjective v) 0 0 ∧
    HasDerivAt (deriv (t.normalizedObjective v))
      (t.Li v (t.Y v) * t.bi ^ 2 + t.r * t.Lj v (t.Y v) * t.bj ^ 2 +
        t.𝒜 v * t.bi ^ 2 + t.ℬ v * t.bq ^ 2 -
        (t.H' v t.i * t.bi - t.r * t.H' v t.j * t.bj - t.𝒜 v * t.bi - t.ℬ v * t.bq) ^ 2 /
          t.W v) 0 := by
  have hv : 0 < v := lt_trans (lt_of_lt_of_le (by norm_num) lo) h.first.levels.1
  obtain ⟨hm, hm'⟩ := h.trial_horizontalMain_derivatives t
  have hmain := StationaryAtZero.mk
    ((t.eventually_hasDerivAt_horizontalMain h.strict v (t.Y v) (P.N v t.left)
      (P.N v t.right)).mono fun _ hd => hd.differentiableAt) hm hm'
  obtain ⟨hb, hb'⟩ := t.balanceCorrection_derivatives h.strict hv
  have hbalance := StationaryAtZero.mk
    ((t.eventually_smooth_balanceCorrection h.strict hv).mono
      fun _ hs => hs.differentiableAt (by simp)) hb hb'
  have hleft := hmain.const_add (t.DL - t.𝒜 v - t.Y v * t.z * sin t.i)
  have hcos := hleft.add (t.cosineTerms_derivatives h.strict v)
  have hfull := (hcos.add (t.sineRemainder_derivatives h.strict v)).sub hbalance
  have he := h.trial_objective_eq t hl
  exact ⟨hfull.first.congr_of_eventuallyEq he,
    (hfull.second.congr_of_eventuallyEq he.deriv).congr_deriv (by rw [add_zero, ← add_assoc])⟩

theorem Attainment.trial_second_nonpos {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)}
    {U : DirectModel.PhysWord} (h : Attainment V k v P U) (t : P.FreeTrial)
    (lo : 159 / 100 ≤ V) (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    t.Li v (t.Y v) * t.bi ^ 2 + t.r * t.Lj v (t.Y v) * t.bj ^ 2 +
      t.𝒜 v * t.bi ^ 2 + t.ℬ v * t.bq ^ 2 -
      (t.H' v t.i * t.bi - t.r * t.H' v t.j * t.bj - t.𝒜 v * t.bi - t.ℬ v * t.bq) ^ 2 /
        t.W v ≤ 0 := by
  obtain ⟨hd, hd'⟩ := h.trial_objective_derivatives t lo hl
  rw [← hd'.deriv]
  exact second_deriv_nonpos_of_local_max (h.normalized_local_max t ht hl) hd.continuousAt

namespace Attainment

variable {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {U : DirectModel.PhysWord}
  (h : Attainment V k v P U) (t : P.FreeTrial)
include h

theorem trial_slack_identities (hl : 0 < P.p t.left) (hs : ¬P.Tight t.right) :
    t.Lj v (t.Y v) = tan ((t.j - t.i) / 2) + P.ρ v t.left / sin (t.j - t.i) ∧
    t.Lj v (t.Y v) - t.H' v t.j = (1 + t.Y v) * tan ((t.j - t.i) / 2) := by
  obtain ⟨_, hi, hj⟩ := h.trial_stationarity t
  obtain ⟨hL, hR⟩ := h.trial_multipliers t hl
  rw [Pattern.N, Pattern.ρ_of_slack v hs, add_zero] at hj
  rw [Pattern.ρ_of_slack v hs, mul_zero, add_zero] at hR
  exact t.slack_identities h.strict hi hj hL hR

theorem trial_slack_bounds (hl : 0 < P.p t.left) (hs : ¬P.Tight t.right) :
    0 < t.Lj v (t.Y v) ∧ |t.H' v t.j| ≤ t.Lj v (t.Y v) := by
  obtain ⟨hL, he⟩ := h.trial_slack_identities t hl hs
  exact t.slack_bounds h.strict (h.ρ_nonneg t.left) (h.abs_Y_le t.left) hL he

theorem trial_right_tight (lo : 159 / 100 ≤ V) (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    P.Tight t.right := by
  by_contra hs
  have hv : 0 < v := lt_trans (lt_of_lt_of_le (by norm_num) lo) h.first.levels.1
  obtain ⟨hL, hH⟩ := h.trial_slack_bounds t hl hs
  have hpos := t.slack_second_pos h.strict hs hv (h.trial_M_N_pos t).1 hL hH
  exact hpos.not_ge (h.trial_second_nonpos t lo ht hl)

theorem orient_free_trial_tight (lo : 159 / 100 ≤ V) (j : P.FreeTrial) :
    ∃ Q : Pattern (k - 1), ∃ W, Attainment V k v Q W ∧
      ∃ i : Q.FreeTrial, Q.Tight i.left ∧ 0 < Q.p i.left ∧ Q.Tight i.right := by
  obtain ⟨Q, W, hq, i, ht, hl⟩ := h.orient_free_trial lo j
  exact ⟨Q, W, hq, i, ht, hl, hq.trial_right_tight i lo ht hl⟩

theorem trial_tight_left_start (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    P.N v t.left * sin (t.i + t.l) = Q v (t.φ - t.l) +
      ((1 + t.Y v) * t.l - t.Li v (t.Y v)) * cos (t.i + t.l) :=
  t.tight_left_start h.strict ht hl h.sum_b_zero (h.N_start (h.strict.tight_internal ht).1)

theorem trial_tight_left_identities (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    t.Li v (t.Y v) + t.H' v t.i = (1 + t.Y v) * TightLeft.u t.i t.l ∧
    t.Q v + t.β v = (1 + t.Y v) * (sin t.i + TightLeft.u t.i t.l * cos t.i) := by
  have hY : P.N v t.left + t.H v t.i = 1 + t.Y v := by
    rw [Pattern.N, (h.trial_multipliers t hl).1]
    ring
  exact t.tight_left_identities h.strict ht hl (h.trial_tight_left_start t ht hl)
    (h.trial_stationarity t).2.1 hY

theorem trial_tight_left_one_add_Y_pos (lo : 159 / 100 ≤ V)
    (ht : P.Tight t.left) (hl : 0 < P.p t.left) : 0 < 1 + t.Y v :=
  TightLeft.one_add_Y_pos (h.trial_bounds t lo).1 (h.abs_Y_le t.left)
    (h.trial_tight_left_identities t ht hl).2

theorem trial_tight_left_lower (lo : 159 / 100 ≤ V)
    (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    0 < t.Li v (t.Y v) + t.H' v t.i :=
  t.tight_left_lower h.strict ht hl (h.trial_tight_left_one_add_Y_pos t lo ht hl)
    (h.trial_tight_left_identities t ht hl).1

theorem level_lt_split_product :
    v < cos (3 / 5) * (π - 3 / 5 - sin (3 / 5)) :=
  (h.first.levels.2.1.trans_lt h.first.levels.2.2).trans TightLeft.split_product_gt

theorem trial_tight_left_estimate (lo : 159 / 100 ≤ V)
    (ht : P.Tight t.left) (hl : 0 < P.p t.left) :
    0 < t.Li v (t.Y v) + t.H' v t.i ∧
    t.Li v (t.Y v) + t.H' v t.i < 2 * (π - t.i - t.z * t.Y v * sin t.i) ∧
    2 * (π - t.i - t.z * t.Y v * sin t.i) ≤ 2 * t.M v (t.Y v) := by
  have hv : 0 < v := lt_trans (lt_of_lt_of_le (by norm_num) lo) h.first.levels.1
  obtain ⟨hL, hq⟩ := h.trial_tight_left_identities t ht hl
  exact t.tight_left_estimate h.strict ht hl hv h.level_lt_split_product h.sum_b_zero
    (h.abs_Y_le t.left) hL hq

theorem reverse_suffixP_ends (f : Fin (k - 1 + 1)) :
    P.reverse.suffixP v f.rev.castSucc = -P.suffixP v f.succ ∧
    P.reverse.suffixP v f.rev.succ = -P.suffixP v f.castSucc := by
  simp only [h.strict.reverse_suffixP h.sum_b_zero, Fin.rev_castSucc, Fin.rev_succ,
    Fin.rev_rev, and_self]

theorem trial_reverse_suffixP : (h.strict.reverseFree t).suffixP v = -t.suffixP v := by
  have he := (h.reverse_suffixP_ends t.right).2
  rw [t.right_slot, Pattern.FreeTrial.right, Fin.rev_succ] at he
  exact he

theorem trial_reverse_reflect_suffixP :
    (Pattern.reflectFree (h.strict.reverseFree t)).suffixP v = -t.suffixP v := by
  rw [Pattern.FreeTrial.reflect_suffixP, h.trial_reverse_suffixP]

theorem trial_reverse_suffix_quotient :
    let u := h.strict.reverseFree t
    (∑ f with u.right ≤ f, u.weight f * P.reverse.b v f) / sin t.j =
      -((∑ f with t.right ≤ f, t.weight f * P.b v f) / sin t.i) := by
  intro u
  have hs : sin u.i = sin t.j := by rw [t.reverse_i h.strict, sin_pi_sub]
  rw [← hs, ← u.suffixP_eq h.strict.reverse, ← t.suffixP_eq h.strict]
  exact h.trial_reverse_suffixP t

theorem trial_tight_right_estimate (lo : 159 / 100 ≤ V) (ht : P.Tight t.right) :
    0 < t.Lj v (t.Y v) - t.τ * t.H' v t.j ∧
    t.Lj v (t.Y v) - t.τ * t.H' v t.j < 2 * (t.j + t.z * t.Y v * sin t.j) ∧
    2 * (t.j + t.z * t.Y v * sin t.j) ≤ 2 * t.N v (t.Y v) := by
  have hv : 0 < v := lt_trans (lt_of_lt_of_le (by norm_num) lo) h.first.levels.1
  have hcap := h.first.levels.2.1.trans_lt h.first.levels.2.2
  obtain ⟨he, _, hj⟩ := h.trial_stationarity t
  have hρ : t.Y v = t.H v t.j + t.τ * P.ρ v t.right := by
    rw [he, t.H_j h.strict, h.Y_eq t.right, Pattern.FreeTrial.τ]
  have hb := h.N_end (h.strict.tight_internal ht).2
  rw [← he] at hb
  exact t.tight_right_estimate_of_stationarity h.strict ht hv hcap h.sum_b_zero
    (h.abs_Y_le t.left) hρ hj hb

theorem trial_tight_coefficients (lo : 159 / 100 ≤ V)
    (ht : P.Tight t.left) (hl : 0 < P.p t.left) (hr : P.Tight t.right) :
    |t.Li v (t.Y v) + t.H' v t.i - t.M v (t.Y v)| < t.M v (t.Y v) ∧
    |t.r * (t.Lj v (t.Y v) - t.τ * t.H' v t.j - t.N v (t.Y v))| < t.r * t.N v (t.Y v) := by
  obtain ⟨hi, hi', hM⟩ := h.trial_tight_left_estimate t lo ht hl
  obtain ⟨hj, hj', hN⟩ := h.trial_tight_right_estimate t lo hr
  refine ⟨TightCurvature.coefficient_lt hi (hi'.trans_le hM), ?_⟩
  rw [abs_mul, abs_of_pos (t.r_pos h.strict)]
  exact mul_lt_mul_of_pos_left (TightCurvature.coefficient_lt hj (hj'.trans_le hN))
    (t.r_pos h.strict)

theorem trial_tight_second_pos (lo : 159 / 100 ≤ V)
    (ht : P.Tight t.left) (hl : 0 < P.p t.left) (hr : P.Tight t.right) :
    0 < t.Li v (t.Y v) * t.bi ^ 2 + t.r * t.Lj v (t.Y v) * t.bj ^ 2 +
      t.𝒜 v * t.bi ^ 2 + t.ℬ v * t.bq ^ 2 -
      (t.H' v t.i * t.bi - t.r * t.H' v t.j * t.bj - t.𝒜 v * t.bi - t.ℬ v * t.bq) ^ 2 /
        t.W v := by
  obtain ⟨hM, hN⟩ := h.trial_M_N_pos t
  obtain ⟨hi, hj⟩ := h.trial_tight_coefficients t lo ht hl hr
  exact t.tight_second_pos h.strict hr hM hN hi hj

theorem no_free_trial (lo : 159 / 100 ≤ V) : IsEmpty P.FreeTrial := by
  refine ⟨fun j => ?_⟩
  obtain ⟨Q, W, hq, i, ht, hl, hr⟩ := h.orient_free_trial_tight lo j
  exact (hq.trial_tight_second_pos i lo ht hl hr).not_ge (hq.trial_second_nonpos i lo ht hl)

theorem trial_abs_z_eq_one (lo : 159 / 100 ≤ V) (j : Fin (k - 1)) :
    |P.z j.castSucc.succ| = 1 :=
  (h.strict.z_bound _).eq_of_not_lt fun hz => (h.no_free_trial lo).false ⟨j, hz⟩

theorem trial_saturated (lo : 159 / 100 ≤ V) (j : Fin (k - 1)) :
    (P j.castSucc).dst.IsSaturated ∧ (P j.succ).src.IsSaturated :=
  (h.strict.saturated_iff j).mp (h.trial_abs_z_eq_one lo j)

theorem isReduced (lo : 159 / 100 ≤ V) : U.IsReduced :=
  h.strict.isReduced_of_saturated (h.trial_saturated lo) h.moves

end Attainment

open DirectModel Interfaces

variable {V : ℝ}

theorem reduced_attainment (C : MinimalFailureContract) (cap : ∀ W : PhysWord, W.PassesAt U0_cap)
    (lo : 159 / 100 ≤ V) (W : PhysWord) (hf : ¬W.PassesAt V) :
    ∃ U : PhysWord, ReducedAttainment V U := by
  obtain ⟨k, v, P, U, h⟩ := physical_attainment C cap lo W hf
  exact ⟨U, h.toReducedAttainment (h.isReduced lo)⟩

theorem failure_within_iff_reduced (C : MinimalFailureContract) (cap : ∀ W : PhysWord, W.PassesAt U0_cap)
    (lo : 159 / 100 ≤ V) (M : ℕ) :
    (∃ W : PhysWord, faceCount W.moves ≤ M ∧ ¬W.PassesAt V) ↔
    (∃ U : PhysWord, faceCount U.moves ≤ M ∧ U.IsReduced ∧ ¬U.PassesAt V) := by
  constructor
  · rintro ⟨W, hw, hf⟩
    obtain ⟨U, hu⟩ := reduced_attainment C cap lo W hf
    exact ⟨U, (hu.count_le_of_fails hf).trans hw, hu.reduced, hu.fails⟩
  · rintro ⟨U, hu, _, hf⟩
    exact ⟨U, hu, hf⟩

theorem saturationContract : SaturationContract where
  saturation_reduction := by
    intro C cap V lo _ W hf
    obtain ⟨U, _, hr, hu⟩ := (failure_within_iff_reduced C cap lo (faceCount W.moves)).mp
      ⟨W, le_rfl, hf⟩
    exact ⟨U, hr, hu⟩

end DelaunayDirect.SaturatedTrials
