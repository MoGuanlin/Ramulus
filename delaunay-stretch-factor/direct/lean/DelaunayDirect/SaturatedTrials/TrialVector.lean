import DelaunayDirect.SaturatedTrials.IndexedTrialVariation
import DelaunayDirect.SaturatedTrials.TrialSplit

namespace DelaunayDirect.SaturatedTrials.Pattern.FreeTrial

open Real

noncomputable section

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial)

def coeffHat (ξ : ℝ) (d : Fin (m + 2)) :=
  (t.curve ξ).coeff (P 0).w d / t.leftWeight

theorem coeffHat_trial (ξ : ℝ) (u : Fin m) :
    t.coeffHat ξ u.castSucc.succ =
      (t.curve ξ).weight (P 0).w u.castSucc / t.leftWeight * cos ((t.curve ξ).B u.castSucc) -
      (t.curve ξ).weight (P 0).w u.succ / t.leftWeight * cos ((t.curve ξ).A u.succ) := by
  rw [coeffHat, Variables.coeff_trial, sub_div, div_mul_eq_mul_div, div_mul_eq_mul_div]

theorem coeffHat_before (hp : P.Strict) (ξ : ℝ) {d : Fin (m + 2)} (hd : d < t.slot) :
    t.coeffHat ξ d = t.coeff d := by
  cases d using Fin.cases with
  | zero => rw [coeffHat, Variables.coeff_zero, coeff, P.coeff_zero]
  | succ f =>
    cases f using Fin.lastCases with
    | last =>
      rw [Fin.succ_last] at hd
      exact (not_lt.mpr (Fin.le_last _) hd).elim
    | cast u =>
      have hl : u.castSucc < t.left := Fin.succ_lt_succ_iff.mp hd
      have hr : u.succ ≤ t.left := Fin.succ_le_castSucc_iff.mpr
        (Fin.castSucc_lt_castSucc_iff.mp hl)
      rw [t.coeffHat_trial, t.curve_B_other hp.toFeasible ξ hl.ne,
        t.curve_A_other hp.toFeasible ξ (hr.trans_lt Fin.castSucc_lt_succ).ne,
        t.weight_before hp ξ hl.le, t.weight_before hp ξ hr, t.coeff_trial]
      rfl

theorem coeffHat_slot (hp : P.Strict) (ξ : ℝ) :
    t.coeffHat ξ t.slot = cos (t.iHat ξ) - t.rHat ξ * cos (t.jHat ξ) := by
  rw [slot, left, t.coeffHat_trial, t.curve_B_left, t.curve_A_right,
    t.weight_before hp ξ le_rfl, t.weight_after hp ξ le_rfl, mul_div_assoc]
  change t.weight t.left * cos (t.iHat ξ) -
    t.rHat ξ / t.r * t.r * cos (t.jHat ξ) = _
  rw [t.weight_left hp, one_mul, div_mul_cancel₀ _ (t.r_pos hp).ne']

theorem coeffHat_after (hp : P.Strict) (ξ : ℝ) {d : Fin (m + 2)} (hd : t.slot < d) :
    t.coeffHat ξ d = t.rHat ξ / t.r * t.coeff d := by
  cases d using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ hd).elim
  | succ f =>
    cases f using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, coeffHat, Variables.coeff_last, t.weight_after hp ξ (Fin.le_last _),
        coeff, P.coeff_last, mul_div_assoc]
    | cast u =>
      have hl : t.left < u.castSucc := Fin.succ_lt_succ_iff.mp hd
      have hr : t.right ≤ u.castSucc := Fin.castSucc_lt_iff_succ_le.mp hl
      have hs := hr.trans_lt Fin.castSucc_lt_succ
      rw [t.coeffHat_trial, t.curve_B_other hp.toFeasible ξ hl.ne',
        t.curve_A_other hp.toFeasible ξ hs.ne', t.weight_after hp ξ hr,
        t.weight_after hp ξ hs.le, t.coeff_trial, weight, weight, mul_sub]
      simp only [mul_div_assoc, mul_assoc]

theorem cosine_sum (s : Finset (Fin (m + 2))) (v : ℝ) :
    (∑ d ∈ s, t.coeff d * (v * cos (P.φ d))) =
      v * (∑ d ∈ s, P.coeff d * cos (P.φ d)) / t.leftWeight := by
  rw [t.sum_coeff_mul, Finset.mul_sum]
  simp only [mul_left_comm v]

theorem cosine_suffix (hp : P.Feasible) (v : ℝ) (f : Fin (m + 1)) :
    (∑ d with f.castSucc < d, t.coeff d * (v * cos (P.φ d))) =
      t.weight f * P.H v f := by
  rw [t.cosine_sum, ← hp.weight_mul_H, weight, div_mul_eq_mul_div]

theorem cosine_split (hp : P.Strict) (v : ℝ) :
    (∑ d with d < t.slot, t.coeff d * (v * cos (P.φ d))) = -t.H v t.i ∧
    t.coeff t.slot * (v * cos (P.φ t.slot)) = t.ν v * t.μ ∧
    (∑ d with t.slot < d, t.coeff d * (v * cos (P.φ d))) = t.r * t.H v t.j := by
  have hz : (∑ d, t.coeff d * (v * cos (P.φ d))) = 0 := by
    rw [t.cosine_sum, hp.cos_sum, mul_zero, zero_div]
  rw [t.split_directions, add_assoc, slot,
    ← sum_after_castSucc (fun d => t.coeff d * (v * cos (P.φ d))) t.left,
    t.cosine_suffix hp.toFeasible, t.weight_left hp, one_mul] at hz
  refine ⟨?_, mul_comm _ _, ?_⟩
  · rw [t.H_i hp]
    exact eq_neg_of_add_eq_zero_left hz
  · rw [← t.right_slot, t.cosine_suffix hp.toFeasible, t.H_j hp]
    rfl

def Ustar (v ξ : ℝ) := v / t.leftWeight * ((t.curve ξ).vector (P 0).w).1
def Vstar (v ξ : ℝ) := v / t.leftWeight * ((t.curve ξ).vector (P 0).w).2

theorem vector_zero (hp : P.Strict) (v : ℝ) :
    (t.Ustar v 0, t.Vstar v 0) = (t.W v, 0) := by
  rw [Ustar, Vstar, t.curve_zero hp, hp.coords_vector, W]
  simp only [div_mul_eq_mul_div, mul_zero]

theorem Ustar_zero (hp : P.Strict) (v : ℝ) : t.Ustar v 0 = t.W v :=
  congrArg Prod.fst (t.vector_zero hp v)

theorem Vstar_zero (hp : P.Strict) (v : ℝ) : t.Vstar v 0 = 0 :=
  congrArg Prod.snd (t.vector_zero hp v)

theorem split_component (hp : P.Strict) (v ξ : ℝ) (g : ℝ → ℝ) :
    v / t.leftWeight * (∑ d, (t.curve ξ).coeff (P 0).w d * g ((t.curve ξ).dir d)) =
      (∑ d with d < t.slot, t.coeff d * (v * g (P.φ d + t.Δi ξ))) +
      (v * g t.φ) * (cos (t.iHat ξ) - t.rHat ξ * cos (t.jHat ξ)) +
      t.rHat ξ / t.r * ∑ d with t.slot < d, t.coeff d * (v * g (P.φ d + t.Δq ξ)) := by
  calc
    _ = ∑ d, t.coeffHat ξ d * (v * g ((t.curve ξ).dir d)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [coeffHat, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_left_comm v]
    _ = _ := by
      rw [t.split_directions, t.coeffHat_slot hp, t.dir_slot hp.toFeasible,
        mul_comm (cos (t.iHat ξ) - _), Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg (· + _) ?_) ?_
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hl := (Finset.mem_filter.mp hd).2
        rw [t.coeffHat_before hp ξ hl, t.dir_before hp.toFeasible ξ hl]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hr := (Finset.mem_filter.mp hd).2
        rw [t.coeffHat_after hp ξ hr, t.dir_after hp.toFeasible ξ hr, mul_assoc]

theorem sum_sin_add (s : Finset (Fin (m + 2))) (v θ : ℝ) :
    (∑ d ∈ s, t.coeff d * (v * sin (P.φ d + θ))) =
      (∑ d ∈ s, t.coeff d * SaturatedTrials.Q v (P.φ d)) * cos θ +
      (∑ d ∈ s, t.coeff d * (v * cos (P.φ d))) * sin θ := by
  simp only [SaturatedTrials.Q, sin_add, mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]

theorem sum_cos_add (s : Finset (Fin (m + 2))) (v θ : ℝ) :
    (∑ d ∈ s, t.coeff d * (v * cos (P.φ d + θ))) =
      (∑ d ∈ s, t.coeff d * (v * cos (P.φ d))) * cos θ -
      (∑ d ∈ s, t.coeff d * SaturatedTrials.Q v (P.φ d)) * sin θ := by
  simp only [SaturatedTrials.Q, cos_add, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, Finset.sum_mul]

theorem Ustar_eq (hp : P.Strict) (v ξ : ℝ) :
    t.Ustar v ξ =
      t.𝒜 v * cos (t.Δi ξ) - t.H v t.i * sin (t.Δi ξ) +
      t.Q v * (cos (t.iHat ξ) - t.rHat ξ * cos (t.jHat ξ)) +
      t.rHat ξ / t.r * (t.ℬ v * cos (t.Δq ξ) + t.r * t.H v t.j * sin (t.Δq ξ)) := by
  obtain ⟨hl, _, hr⟩ := t.cosine_split hp v
  refine (t.split_component hp v ξ sin).trans ?_
  rw [t.sum_sin_add, t.sum_sin_add, hl, hr, neg_mul, ← sub_eq_add_neg]
  rfl

theorem Vstar_eq (hp : P.Strict) (v ξ : ℝ) :
    t.Vstar v ξ =
      -t.H v t.i * cos (t.Δi ξ) - t.𝒜 v * sin (t.Δi ξ) +
      t.ν v * (cos (t.iHat ξ) - t.rHat ξ * cos (t.jHat ξ)) +
      t.rHat ξ / t.r * (t.r * t.H v t.j * cos (t.Δq ξ) - t.ℬ v * sin (t.Δq ξ)) := by
  obtain ⟨hl, _, hr⟩ := t.cosine_split hp v
  refine (t.split_component hp v ξ cos).trans ?_
  rw [t.sum_cos_add, t.sum_cos_add, hl, hr]
  rfl

end

end DelaunayDirect.SaturatedTrials.Pattern.FreeTrial
