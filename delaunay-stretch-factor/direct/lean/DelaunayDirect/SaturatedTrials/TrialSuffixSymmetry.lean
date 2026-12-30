import DelaunayDirect.SaturatedTrials.PatternSymmetry
import DelaunayDirect.SaturatedTrials.TrialSplit

namespace DelaunayDirect.SaturatedTrials.Pattern

open Real FaceData

noncomputable section

variable {m : ℕ} {P : Pattern m}

theorem reverse_A (P : Pattern m) (f : Fin (m + 1)) :
    P.reverse.A f = π - P.B f.rev := rfl

theorem reverse_B (P : Pattern m) (f : Fin (m + 1)) :
    P.reverse.B f = π - P.A f.rev := rfl

theorem reflect_A (P : Pattern m) (f : Fin (m + 1)) : P.reflect.A f = P.A f := rfl

theorem reflect_B (P : Pattern m) (f : Fin (m + 1)) : P.reflect.B f = P.B f := rfl

theorem Feasible.reverse_φ (h : P.Feasible) (d : Fin (m + 2)) :
    P.reverse.φ d = π - P.φ d.rev := by
  cases d using Fin.cases with
  | zero => rw [φ_zero, Fin.rev_zero, φ_last, reverse, Fin.rev_zero]; rfl
  | succ f => rw [φ_succ, Fin.rev_succ, h.φ_castSucc]; rfl

theorem reflect_φ (P : Pattern m) (d : Fin (m + 2)) :
    P.reflect.φ d = π - P.φ d := by
  cases d using Fin.cases with
  | zero => rw [φ_zero, φ_zero]; rfl
  | succ f => rw [φ_succ, φ_succ]; rfl

theorem Feasible.reverse_b (h : P.Feasible) (v : ℝ) (f : Fin (m + 1)) :
    P.reverse.b v f = P.b v f.rev := by
  simp only [b, faceTerm, reverse_A, reverse_B, h.reverse_φ, Fin.rev_castSucc,
    Fin.rev_succ, Q, sin_pi_sub, cos_pi_sub]
  ring

theorem reflect_b (P : Pattern m) (v : ℝ) (f : Fin (m + 1)) :
    P.reflect.b v f = P.b v f := by
  simp only [b, faceTerm, reflect_A, reflect_B, reflect_φ, Q, sin_pi_sub]

theorem Feasible.reverse_weighted_b (h : P.Feasible) (v : ℝ) (f : Fin (m + 1)) :
    (P.reverse f).w * P.reverse.b v f = (P f.rev).w * P.b v f.rev := by
  rw [h.reverse_b, reverse, reverse_w]

theorem reflect_weighted_b (P : Pattern m) (v : ℝ) (f : Fin (m + 1)) :
    (P.reflect f).w * P.reflect.b v f = (P f).w * P.b v f := by
  rw [reflect_b, reflect, reflect_w]

theorem Feasible.reverse_trialWidth (h : P.Feasible) (j : Fin m) :
    P.reverse.trialWidth j.rev = P.trialWidth j := by
  rw [trialWidth, B, reverse, Fin.rev_castSucc, Fin.rev_rev]
  exact (h.trials j).reverse_width

theorem reflect_trialWidth (P : Pattern m) (j : Fin m) :
    P.reflect.trialWidth j = P.trialWidth j := rfl

theorem Feasible.reverse_suffix_sum (h : P.Feasible) (v : ℝ) (j : Fin m) :
    (∑ f with j.rev.succ ≤ f, (P.reverse f).w * P.reverse.b v f) =
      ∑ f with f ≤ j.castSucc, (P f).w * P.b v f := by
  rw [Finset.sum_filter, ← Equiv.sum_comp Fin.revPerm, Finset.sum_filter]
  simp only [Fin.revPerm_apply, Fin.le_rev_iff, Fin.rev_succ, Fin.rev_rev,
    h.reverse_weighted_b]

theorem Strict.reverse_suffixP_add (h : P.Strict) (v : ℝ) (j : Fin m) :
    P.trialWidth j * (P.reverse.suffixP v j.rev.castSucc.succ +
      P.suffixP v j.castSucc.succ) = ∑ f, (P f).w * P.b v f := by
  rw [mul_add, h.width_mul_suffixP, ← h.reverse_trialWidth j,
    h.reverse.width_mul_suffixP, h.reverse_suffix_sum]
  simpa only [not_le, Fin.castSucc_lt_iff_succ_le] using
    Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ j.castSucc)
      (fun f => (P f).w * P.b v f)

theorem Strict.reverse_suffixP (h : P.Strict) {v : ℝ}
    (ht : (∑ f, (P f).w * P.b v f) = 0) (d : Fin (m + 2)) :
    P.reverse.suffixP v d = -P.suffixP v d.rev := by
  cases d using Fin.cases with
  | zero => rw [Fin.rev_zero, suffixP_zero, suffixP_last, neg_zero]
  | succ f =>
    cases f using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.rev_last, suffixP_last, suffixP_zero, neg_zero]
    | cast j =>
      have he := (h.reverse_suffixP_add v j.rev).trans ht
      have hz := (mul_eq_zero.mp he).resolve_left (h.trialWidth_pos j.rev).ne'
      simpa only [Fin.rev_rev, Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ] using
        eq_neg_of_add_eq_zero_left hz

theorem reflect_suffixP (P : Pattern m) (v : ℝ) (d : Fin (m + 2)) :
    P.reflect.suffixP v d = P.suffixP v d := by
  simp only [suffixP, reflect_weighted_b, reflect_trialWidth]

theorem suffixP_rescale (P : Pattern m) (v : ℝ) (j : Fin m) {c : ℝ} (hc : 0 < c) :
    (∑ f with j.succ ≤ f, (P f).w / c * P.b v f) / (P.trialWidth j / c) =
      P.suffixP v j.castSucc.succ := by
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, div_div_div_cancel_right₀ hc.ne',
    suffixP, withApices_trial]

namespace FreeTrial

variable (t : P.FreeTrial)

theorem reverse_i (hp : P.Strict) : (hp.reverseFree t).i = π - t.j := by
  rw [i, left, hp.reverseFree_val, reverse_B, Fin.rev_castSucc, Fin.rev_rev]
  rfl

theorem reflect_suffixP (v : ℝ) : (reflectFree t).suffixP v = t.suffixP v :=
  P.reflect_suffixP v t.slot

end FreeTrial

end

end DelaunayDirect.SaturatedTrials.Pattern
