import DelaunayDirect.MinimalFailure.Variations

namespace DelaunayDirect.MinimalFailure.AngleVariation
open DirectModel Real Scaled Coordinates Heights
noncomputable section

variable {V : ℝ} {p : List Bool} {u : Row p} {i : Fin p.length}

def moveAt (u : Row p) (j : Fin p.length) : MoveStep :=
  step p[j] (u j.castSucc) (u j.succ)

theorem sum_from (f : MoveStep → ℝ) (F : List MoveStep → ℝ) (hn : F [] = 0)
    (hc : ∀ m l, F (m :: l) = f m + F l) (u : Row p) (k : ℕ) :
    (∑ j : Fin p.length, if k ≤ j.val then f (moveAt u j) else 0) =
      F ((moves p u).drop k) := by
  induction p generalizing k with
  | nil => simp [moves, hn]
  | cons b p ih =>
    refine (Fin.sum_univ_succ (n := p.length) (fun j =>
      if k ≤ j.val then f (moveAt u j) else 0)).trans ?_
    cases k with
    | zero =>
      simpa only [Nat.zero_le, ite_true, List.drop_zero, moves, hc] using!
        congrArg (f (step b (u 0) (Fin.tail u 0)) + ·) (ih (Fin.tail u) 0)
    | succ k =>
      simpa [moves] using! ih (Fin.tail u) k

def trialTerm (f : ℝ → ℝ) (m : MoveStep) : ℝ := jump m * f m.src.φ

theorem trial_sum_from (f : ℝ → ℝ) (u : Row p) (k : ℕ) :
    (∑ j : Fin p.length, if k ≤ j.val then trialTerm f (moveAt u j) else 0) =
      trialSum f ((moves p u).drop k) :=
  sum_from _ _ rfl (trialSum_cons f) u k

theorem trial_sum (f : ℝ → ℝ) (u : Row p) :
    (∑ j : Fin p.length, trialTerm f (moveAt u j)) = trialSum f (moves p u) := by
  simpa using trial_sum_from f u 0

theorem moment_diff {r : ℝ → Row p} (hw : ∀ k, DifferentiableAt ℝ (fun t => (r t k).1) 0)
    (ht : ∀ k, DifferentiableAt ℝ (fun t => (r t k).2.2.1) 0)
    (hφ : ∀ k, DifferentiableAt ℝ (fun t => (r t k).2.1) 0)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    DifferentiableAt ℝ (fun t => moment f (directions (start (r t)) (moves p (r t))
      (finish (r t)))) 0 := by
  have hy (k) := (hw k).fun_mul (ht k).cos
  have hd (k) := (hf _).comp 0 (hφ k)
  simp only [moment_directions, ← trial_sum]
  refine (((hw 0).fun_mul (hd 0)).fun_add (DifferentiableAt.fun_sum ?_)).fun_add
    ((hw _).fun_mul (hd _))
  intro j _
  simp only [moveAt, trialTerm]
  cases hj : p[j] with
  | true => simp [step, jump]
  | false => exact ((hy j.castSucc).fun_sub (hy j.succ)).fun_mul (hd j.castSucc)

def velocity {n : ℕ} (i : Fin n) (θ dq : ℝ) (k : Fin (n + 1)) : ℝ :=
  θ + if i.val < k.val then dq else 0

def vertical (u : Row p) (k : Fin (p.length + 1)) : ℝ :=
  y (decode (u k)) * cos (u k).2.1

def angular (u : Row p) (v : Fin (p.length + 1) → ℝ) (j : Fin p.length) : ℝ :=
  if p[j] then vertical u j.castSucc * v j.castSucc - vertical u j.succ * v j.succ else 0

private theorem angular_step (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    (hi : p[i] = true) (θ dq : ℝ) (j : Fin p.length) :
    let v := velocity i θ dq
    let t := trialTerm cos (moveAt u j)
    angular u v j = (vertical u j.castSucc * v j.castSucc - vertical u j.succ * v j.succ) -
      (θ * t + dq * (if i.val + 1 ≤ j.val then t else 0)) := by
  dsimp only [angular, trialTerm, moveAt]
  cases hj : p[j] with
  | true => simp [step, jump]
  | false =>
    have hm := (step_at h.path j).1
    rw [hj, step] at hm
    have hφ : (u j.castSucc).2.1 = (u j.succ).2.1 := (h.path.move hm).orient
    have ne : j ≠ i := by rintro rfl; simp_all
    have he : i.val < j.succ.val ↔ i.val + 1 ≤ j.val := by rw [Fin.val_succ]; omega
    simp only [vertical, y, decode, velocity, he, Fin.val_castSucc, step, jump, trialMu,
      MoveStep.src, ← hφ, Bool.false_eq_true, ite_false]
    split_ifs <;> first | omega | ring

theorem angular_sum (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    (hi : p[i] = true) (θ dq : ℝ) :
    (∑ j, angular u (velocity i θ dq) j) =
      -(u i.castSucc).1 * (decode (u i.castSucc)).2.h * dq := by
  let F (k) := vertical u k * velocity i θ dq k
  have tel : (∑ j : Fin p.length, (F j.castSucc - F j.succ)) = F 0 - F (Fin.last p.length) := by
    rw [Finset.sum_sub_distrib]
    linear_combination (Fin.sum_univ_succ F) - (Fin.sum_univ_castSucc F)
  have hb := h.balance
  rw [moment_directions] at hb
  have hs := h.toScaledWord
  have split := (List.take_append_drop i.val (moves p u)).symm
  rw [drop_moves p u i, hi, step] at split
  rw [split] at hs
  simp only [angular_step h hi, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    trial_sum, trial_sum_from]
  rw [Finset.sum_sub_distrib] at tel
  rw [tel]
  have h₀ : vertical u 0 = -(start u).1 * cos (start u).2.φ := by
    change (start u).1 * cos (start u).2.t * cos (start u).2.φ = _
    rw [h.entry, cos_pi, mul_neg_one]
  have h₁ : vertical u (Fin.last p.length) = (finish u).1 * cos (finish u).2.φ := by
    change (finish u).1 * cos (finish u).2.t * cos (finish u).2.φ = _
    rw [h.exit, cos_zero, mul_one]
  simp only [F, h₀, h₁, velocity, Fin.val_zero, Nat.not_lt_zero, ite_false, Fin.val_last,
    i.isLt, ite_true]
  linear_combination -θ * hb + dq * hs.face_balance

end
end DelaunayDirect.MinimalFailure.AngleVariation
