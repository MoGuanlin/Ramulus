import DelaunayDirect.SaturatedTrials.GuardMultipliers

namespace DelaunayDirect.SaturatedTrials

open Real

noncomputable section

variable {m : ℕ}

namespace Rates

def single (f : Fin (m + 1)) (a b p : ℝ) : Rates m where
  start j := if j.succ = f then a else 0
  finish j := if j.castSucc = f then b else 0
  p g := if g = f then p else 0
  initialDir := 0

variable {f : Fin (m + 1)} {a b p : ℝ}

theorem single_A (ha : f = 0 → a = 0) (g : Fin (m + 1)) :
    (single f a b p).A g = if g = f then a else 0 := by
  cases g using Fin.cases with
  | zero =>
    rw [A_zero]
    split
    · rename_i he
      exact (ha he.symm).symm
    · rfl
  | succ j => rw [A_succ]; rfl

theorem single_B (hb : f = Fin.last m → b = 0) (g : Fin (m + 1)) :
    (single f a b p).B g = if g = f then b else 0 := by
  cases g using Fin.lastCases with
  | last =>
    rw [B_last]
    split
    · rename_i he
      exact (hb he.symm).symm
    · rfl
  | cast j => rw [B_castSucc]; rfl

theorem single_p (g : Fin (m + 1)) :
    (single f a b p).p g = if g = f then p else 0 := rfl

end Rates

namespace Pattern

variable (P : Pattern m)

def N (v : ℝ) (f : Fin (m + 1)) := 1 + P.ρ v f

theorem extendFree_zero : P.extendFree 0 = 0 := by
  funext i
  simpa using P.extendFree_combine 0 0 0 0 i

theorem extendFree_single (j : P.FreeTrial) (t : ℝ) :
    P.extendFree (Pi.single j t) = Pi.single j.val.castSucc.succ t := by
  funext i
  by_cases hi : i = j.val.castSucc.succ
  · subst i
    rw [P.extendFree_free, Pi.single_eq_same, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hi]
  cases i using Fin.cases with
  | zero => simp [extendFree]
  | succ f =>
    cases f using Fin.lastCases with
    | last => simp [extendFree]
    | cast l =>
      rw [extendFree, withApices_trial]
      split
      · rename_i hl
        exact Pi.single_eq_of_ne (fun e : (⟨l, hl⟩ : P.FreeTrial) = j =>
          hi (congrArg (fun r : P.FreeTrial => r.val.castSucc.succ) e)) _
      · rfl

variable {P}

theorem N_of_slack (v : ℝ) {f : Fin (m + 1)} (hs : ¬P.Tight f) : P.N v f = 1 := by
  rw [N, ρ_of_slack v hs, add_zero]

theorem Feasible.label_contribution (hp : P.Feasible) (v : ℝ) (δ : Fin (m + 2) → ℝ) :
    (∑ f, (P f).w * P.Y v f * (δ f.succ * sin (P.B f) - δ f.castSucc * sin (P.A f))) =
      ∑ j : Fin m, P.trialWidth j * (P.Y v j.castSucc - P.Y v j.succ) * δ j.castSucc.succ := by
  conv_lhs =>
    simp only [mul_sub, Finset.sum_sub_distrib]
    lhs; rw [Fin.sum_univ_castSucc]
  conv_lhs =>
    rhs; rw [Fin.sum_univ_succ]
  simp only [hp.apex_angles.1, hp.apex_angles.2, sin_pi, sin_zero, mul_zero, add_zero,
    zero_add, Fin.castSucc_succ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, sub_mul]
  congr 1
  · unfold trialWidth
    ring
  · rw [hp.trialWidth_eq]
    ring

end Pattern

namespace Attainment

variable {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {W : DirectModel.PhysWord}
  (h : Attainment V k v P W)
include h

theorem one_le_N (f : Fin (k - 1 + 1)) : 1 ≤ P.N v f :=
  le_add_of_nonneg_right (h.ρ_nonneg f)

theorem face_stationarity (f : Fin (k - 1 + 1)) (a b p : ℝ)
    (ha : f = 0 → a = 0) (hb : f = Fin.last (k - 1) → b = 0) :
    (P.N v f - (Q v (P.φ f.castSucc) * sin (P.A f) +
      (P.suffixP v f.castSucc + P.z f.castSucc * P.Y v f) * cos (P.A f))) * a -
    (P.N v f - (Q v (P.φ f.succ) * sin (P.B f) +
      (P.suffixP v f.succ + P.z f.succ * P.Y v f) * cos (P.B f))) * b +
    (P.Y v f - (P.H v f + P.ε f * P.ρ v f)) * p = 0 := by
  have hs := h.sum_stationarity (Rates.single f a b p) 0
  simp only [Pattern.faceDifferential_eq, Pattern.residualRate, Pattern.activeGuardRate,
    Rates.single_A ha, Rates.single_B hb, Rates.single_p, Pattern.extendFree_zero,
    Pi.zero_apply, zero_mul, zero_add] at hs
  rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ f)] at hs
  · simp only [↓reduceIte] at hs
    have he := (mul_eq_zero.mp hs).resolve_left (h.strict.weight_pos f).ne'
    unfold Pattern.N
    linear_combination he
  · intro g _ hgf
    simp [hgf]

theorem Y_eq (f : Fin (k - 1 + 1)) : P.Y v f = P.H v f + P.ε f * P.ρ v f := by
  simpa only [mul_zero, sub_zero, zero_add, mul_one, sub_eq_zero] using
    h.face_stationarity f 0 0 1 (fun _ => rfl) (fun _ => rfl)

theorem Y_of_slack {f : Fin (k - 1 + 1)} (hs : ¬P.Tight f) : P.Y v f = P.H v f := by
  rw [h.Y_eq, Pattern.ρ_of_slack v hs, mul_zero, add_zero]

theorem N_start {f : Fin (k - 1 + 1)} (hf : f ≠ 0) :
    P.N v f = Q v (P.φ f.castSucc) * sin (P.A f) +
      (P.suffixP v f.castSucc + P.z f.castSucc * P.Y v f) * cos (P.A f) := by
  simpa only [mul_one, mul_zero, sub_zero, add_zero, sub_eq_zero] using
    h.face_stationarity f 1 0 0 (fun he => (hf he).elim) (fun _ => rfl)

theorem N_end {f : Fin (k - 1 + 1)} (hf : f ≠ Fin.last (k - 1)) :
    P.N v f = Q v (P.φ f.succ) * sin (P.B f) +
      (P.suffixP v f.succ + P.z f.succ * P.Y v f) * cos (P.B f) := by
  simpa only [mul_one, mul_zero, zero_sub, add_zero, neg_eq_zero, sub_eq_zero] using
    h.face_stationarity f 0 1 0 (fun _ => rfl) (fun he => (hf he).elim)

theorem label_stationarity (δ : P.FreeTrial → ℝ) :
    (∑ j : Fin (k - 1), P.trialWidth j * (P.Y v j.castSucc - P.Y v j.succ) *
      P.extendFree δ j.castSucc.succ) = 0 := by
  let r : Rates (k - 1) := ⟨0, 0, 0, 0⟩
  have ha (f) : r.A f = 0 := by cases f using Fin.cases <;> simp [r]
  have hb (f) : r.B f = 0 := by cases f using Fin.lastCases <;> simp [r]
  have hp (f) : r.p f = 0 := rfl
  rw [← h.strict.label_contribution v (P.extendFree δ)]
  simpa only [Pattern.faceDifferential_eq, Pattern.residualRate, Pattern.activeGuardRate,
    ha, hb, hp, mul_zero, sub_zero, add_zero, zero_add, ← mul_assoc] using h.sum_stationarity r δ

theorem Y_agree (j : P.FreeTrial) : P.Y v j.val.castSucc = P.Y v j.val.succ := by
  have he : P.trialWidth j.val * (P.Y v j.val.castSucc - P.Y v j.val.succ) = 0 := by
    simpa [Pattern.extendFree_single, Pi.single_apply, mul_ite] using
      h.label_stationarity (Pi.single j 1)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (h.strict.trialWidth_pos j.val).ne')

theorem free_trial_equations (j : P.FreeTrial) :
    let l := j.val.castSucc
    let r := j.val.succ
    let q := Q v (P.φ l.succ)
    let Z := P.suffixP v l.succ + P.z l.succ * P.Y v l
    P.N v l = q * sin (P.B l) + Z * cos (P.B l) ∧
      P.N v r = q * sin (P.A r) + Z * cos (P.A r) := by
  refine ⟨h.N_end (Fin.castSucc_ne_last _), ?_⟩
  rw [h.N_start (Fin.succ_ne_zero _), Fin.castSucc_succ, ← h.Y_agree j]

end Attainment

end

end DelaunayDirect.SaturatedTrials
