import DelaunayDirect.SaturatedTrials.TrialSplit

namespace DelaunayDirect.SaturatedTrials

open Real

noncomputable section

theorem sum_to_eq {n : ℕ} (g : Fin n → ℝ) (k : Fin n) :
    (∑ i with i ≤ k, g i) = (∑ i with i < k, g i) + g k := by
  have hs : Finset.univ.filter (fun i => i ≤ k) =
      insert k (Finset.univ.filter (fun i => i < k)) := by
    ext i
    simp [le_iff_eq_or_lt]
  rw [hs, Finset.sum_insert (by simp), add_comm]

namespace Pattern.FreeTrial

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial)

theorem coefficients_eq : coefficients P.A P.B t.weight = t.coeff := by
  funext d
  cases d using Fin.cases with
  | zero => rw [coefficients, withApices_zero, coeff, P.coeff_zero]; rfl
  | succ f =>
    cases f using Fin.lastCases with
    | last => rw [Fin.succ_last, coefficients, withApices_last, coeff, P.coeff_last]; rfl
    | cast u => rw [coefficients, withApices_trial, t.coeff_trial]

theorem collect_filtered (hp : P.Feasible) (p : Fin (m + 2) → Prop) [DecidablePred p]
    (g : Fin (m + 2) → ℝ) :
    (∑ f with p f.castSucc, t.weight f * cos (P.A f) * g f.castSucc) -
      (∑ f with p f.succ, t.weight f * cos (P.B f) * g f.succ) =
        -(∑ d with p d, t.coeff d * g d) := by
  simpa only [t.coefficients_eq, Finset.sum_filter, mul_ite, mul_zero] using
    collect_cosines P.A P.B t.weight hp.apex_angles.1 hp.apex_angles.2
      (fun d => if p d then g d else 0)

theorem sum_weight_b (s : Finset (Fin (m + 1))) (v : ℝ) :
    (∑ f ∈ s, t.weight f * P.b v f) =
      (∑ f ∈ s, t.weight f * (P.A f - P.B f)) +
        ((∑ f ∈ s, t.weight f * cos (P.A f) * SaturatedTrials.Q v (P.φ f.castSucc)) -
         (∑ f ∈ s, t.weight f * cos (P.B f) * SaturatedTrials.Q v (P.φ f.succ))) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  unfold Pattern.b faceTerm
  ring

theorem sum_b_left (hp : P.Strict) (v : ℝ) :
    (∑ f with f ≤ t.left, t.weight f * P.b v f) =
      t.DL - t.𝒜 v - t.Q v * cos t.i := by
  have hc := t.collect_filtered hp.toFeasible (· < t.slot) (fun d => SaturatedTrials.Q v (P.φ d))
  simp only [slot, Fin.castSucc_lt_succ_iff, Fin.succ_lt_succ_iff] at hc
  rw [t.sum_weight_b, sum_to_eq (fun f => t.weight f * cos (P.B f) * SaturatedTrials.Q v (P.φ f.succ))
    t.left, sub_add_eq_sub_sub, hc, t.weight_left hp, one_mul]
  change t.DL + (-t.𝒜 v - cos t.i * t.Q v) = _
  ring

theorem sum_b_right (hp : P.Feasible) (v : ℝ) :
    (∑ f with t.right ≤ f, t.weight f * P.b v f) =
      t.DR - t.ℬ v + t.r * t.Q v * cos t.j := by
  have hc := t.collect_filtered hp (t.slot < ·) (fun d => SaturatedTrials.Q v (P.φ d))
  simp only [← t.right_slot, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff] at hc
  rw [t.sum_weight_b, sum_from_eq
    (fun f => t.weight f * cos (P.A f) * SaturatedTrials.Q v (P.φ f.castSucc)) t.right,
    add_sub_assoc, hc, t.right_slot]
  change t.DR + (t.r * cos t.j * t.Q v + -t.ℬ v) = _
  ring

theorem sin_mul_suffixP_eq_sum (hp : P.Strict) (v : ℝ) :
    sin t.i * t.suffixP v = ∑ f with t.right ≤ f, t.weight f * P.b v f := by
  rw [t.suffixP_eq hp, mul_div_cancel₀ _ (t.sines hp).1.ne']

theorem sin_mul_suffixP (hp : P.Strict) (v : ℝ) :
    sin t.i * t.suffixP v = t.DR - t.ℬ v + t.r * t.Q v * cos t.j := by
  rw [t.sin_mul_suffixP_eq_sum hp, t.sum_b_right hp.toFeasible]

theorem neg_sin_mul_suffixP (hp : P.Strict) {v : ℝ} (ht : (∑ f, (P f).w * P.b v f) = 0) :
    -sin t.i * t.suffixP v = t.DL - t.𝒜 v - t.Q v * cos t.i := by
  have hz : (∑ f, t.weight f * P.b v f) = 0 := by
    rw [t.sum_weight_mul, ht, zero_div]
  rw [t.split_faces, t.sum_b_left hp, ← t.sin_mul_suffixP_eq_sum hp] at hz
  rw [neg_mul]
  exact (eq_neg_of_add_eq_zero_left hz).symm

def M (v Y : ℝ) := t.𝒜 v + t.Li v Y

def N (v Y : ℝ) := t.ℬ v / t.r + t.Lj v Y

theorem M_eq (hp : P.Strict) {v : ℝ} (ht : (∑ f, (P f).w * P.b v f) = 0) (Y : ℝ) :
    t.M v Y = t.DL - t.z * Y * sin t.i := by
  unfold M Li Z
  linear_combination t.neg_sin_mul_suffixP hp ht

theorem N_eq (hp : P.Strict) (v Y : ℝ) :
    t.N v Y = t.DR / t.r + t.z * Y * sin t.j := by
  apply mul_left_cancel₀ (t.r_pos hp).ne'
  rw [N, mul_add, mul_div_cancel₀ _ (t.r_pos hp).ne', mul_add t.r (t.DR / t.r),
    mul_div_cancel₀ _ (t.r_pos hp).ne', Lj, Z]
  linear_combination t.sin_mul_suffixP hp v + t.suffixP v * t.r_mul_sin hp

theorem M_add_r_mul_N (hp : P.Strict) (v Y : ℝ) :
    t.M v Y + t.r * t.N v Y = t.W v := by
  rw [M, N, mul_add, mul_div_cancel₀ _ (t.r_pos hp).ne', Li, Lj, t.W_eq_directions, t.μ_eq hp]
  linear_combination t.Z v Y * t.r_mul_sin hp

end Pattern.FreeTrial

theorem Attainment.trial_suffix {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)}
    {U : DirectModel.PhysWord} (h : Attainment V k v P U) (t : P.FreeTrial) :
    sin t.i * t.suffixP v = t.DR - t.ℬ v + t.r * t.Q v * cos t.j ∧
    -sin t.i * t.suffixP v = t.DL - t.𝒜 v - t.Q v * cos t.i :=
  ⟨t.sin_mul_suffixP h.strict v, t.neg_sin_mul_suffixP h.strict h.sum_b_zero⟩

end

end DelaunayDirect.SaturatedTrials
