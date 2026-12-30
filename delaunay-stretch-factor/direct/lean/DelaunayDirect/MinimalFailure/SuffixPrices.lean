import DelaunayDirect.MinimalFailure.LocalFeasibility

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates
noncomputable section

variable {V δ w v : ℝ} {s r : PhysState} {a c d : Endpoint} {m : MoveStep}
  {l p q : List MoveStep} {pat : List Bool} {u : Row pat}

namespace SuffixPrices

def Q (V δ φ : ℝ) : ℝ := V * sin φ + δ

def bStar (V δ : ℝ) (s r : PhysState) : ℝ :=
  faceGain s r + Q V δ s.φ * cos s.t - Q V δ r.φ * cos r.t

def contribution (V δ : ℝ) : MoveStep → ℝ
  | .face w s r => w * bStar V δ s r
  | .trial .. => 0

def total (V δ : ℝ) (l : List MoveStep) : ℝ := (l.map (contribution V δ)).sum

theorem total_face (V δ w : ℝ) (s r : PhysState) (q : List MoveStep) :
    total V δ (.face w s r :: q) = w * bStar V δ s r + total V δ q := by
  simp only [total, List.map_cons, List.sum_cons, contribution]

theorem total_trial (V δ w v : ℝ) (s r : PhysState) (q : List MoveStep) :
    total V δ (.trial w v s r :: q) = total V δ q := by
  simp only [total, List.map_cons, List.sum_cons, contribution, zero_add]

theorem total_append (V δ : ℝ) (p q : List MoveStep) :
    total V δ (p ++ q) = total V δ p + total V δ q := by
  simp only [total, List.map_append, List.sum_append]

theorem total_rescale (V δ k : ℝ) (q : List MoveStep) :
    total V δ (q.map (scaleMove k)) = k * total V δ q := by
  induction q with
  | nil => simp [total]
  | cons m q ih =>
    cases m <;> simp only [List.map_cons, scaleMove, total_face, total_trial, ih, mul_add,
      mul_assoc]

def boundary (V δ : ℝ) (a : Endpoint) : ℝ := y a * Q V δ a.2.φ

theorem trial_boundary (hφ : s.φ = r.φ) (V δ w v : ℝ) :
    boundary V δ (v, r) - boundary V δ (w, s) = -trialMu w v s r * Q V δ s.φ := by
  simp only [boundary, trial_ordinate w v s r, ← hφ]
  ring

end SuffixPrices

open SuffixPrices

theorem ScaledMove.contribution_eq (h : ScaledMove m) (V δ : ℝ) :
    contribution V δ m = m.faceContrib - V * m.trialXContrib - δ * jump m +
      boundary V δ (src m) - boundary V δ (dst m) := by
  cases m with
  | face w s r =>
    simp only [contribution, bStar, MoveStep.faceContrib, MoveStep.trialXContrib, jump,
      boundary, y, src, dst, MoveStep.src, MoveStep.dst, MoveStep.srcWeight, MoveStep.dstWeight]
    ring
  | trial w v s r =>
    change ScaledTrial w v s r at h
    change 0 = 0 - V * (trialMu w v s r * sin s.φ) - δ * trialMu w v s r +
      boundary V δ (w, s) - boundary V δ (v, r)
    have eq := trial_boundary h.orient V δ w v
    rw [Q] at eq
    linear_combination eq

theorem ScaledRuns.total_eq (h : ScaledRuns a l c) (V δ : ℝ) :
    total V δ l = totalFaceGain l - V * totalTrialX l - δ * (l.map jump).sum +
      boundary V δ a - boundary V δ c := by
  induction l generalizing a with
  | nil => simp [total, totalFaceGain, totalTrialX, show a = c from h]
  | cons m l ih =>
    obtain ⟨rfl, hm, ht⟩ := h
    change contribution V δ m + total V δ l = _
    rw [hm.contribution_eq, ih ht, totalFaceGain, totalTrialX, List.map_cons, List.sum_cons]
    ring

theorem ScaledWord.total_eq_freeObjective (h : ScaledWord a l c) (V δ : ℝ) :
    total V δ l = freeObjective V δ a l c := by
  rw [h.path.total_eq, freeObjective, E, X_eq, S_eq]
  simp only [boundary, y, Q, h.entry, h.exit, cos_pi, cos_zero]
  ring

theorem Variations.Feasible.objective_eq_total
    (h : Variations.Feasible pat (Heights.reconstruct pat u))
    (hx : 0 < X (start u) (moves pat u) (finish u)) (V δ : ℝ) :
    Variations.objective V δ pat u = total V δ (moves pat (Heights.reconstruct pat u)) :=
  (Variations.objective_eq V δ hx).trans (h.word.total_eq_freeObjective V δ).symm

theorem ProjectedMaximum.total_zero (h : ProjectedMaximum V pat a l c) (hV : 159 / 100 ≤ V) :
    total V (normalizedExcess V a l c) l = 0 :=
  (h.toScaledWord.total_eq_freeObjective ..).trans (h.free_scale hV).2.2.1

namespace SuffixPrices

def P (V δ : ℝ) (d : Endpoint) (q : List MoveStep) : ℝ :=
  if x d = 0 then 0 else total V δ q / x d

theorem P_of_zero_width (hx : x d = 0) (V δ : ℝ) (q : List MoveStep) :
    P V δ d q = 0 := ite_eq_left hx

theorem P_of_pos (hx : 0 < x d) (V δ : ℝ) (q : List MoveStep) :
    P V δ d q = total V δ q / x d := ite_eq_right hx.ne'

def atCut (V δ : ℝ) (pat : List Bool) (u : Row pat) (i : Fin (pat.length + 1)) : ℝ :=
  P V δ (decode (u i)) ((moves pat u).drop i.val)

end SuffixPrices

theorem ScaledWord.apex_prices (h : ScaledWord a l c) (V δ : ℝ) :
    P V δ a l = 0 ∧ P V δ c [] = 0 :=
  ⟨P_of_zero_width h.zero_ends.1 .., P_of_zero_width h.zero_ends.2 ..⟩

theorem TrialEquations.price_eq (h : TrialEquations w v s r) (V δ : ℝ) (q : List MoveStep) :
    P V δ (w, s) (.trial w v s r :: q) = P V δ (v, r) q := by
  simp only [P, h.width, total_trial]

namespace ProjectedMaximum

theorem width_mul_P (h : ProjectedMaximum V pat a l c) (hV : 159 / 100 ≤ V)
    (hl : l = p ++ q) (right : ScaledRuns d q c) :
    let δ := normalizedExcess V a l c
    x d * P V δ d q = total V δ q := by
  intro δ
  cases q with
  | nil => simp [P, total]
  | cons m q =>
    by_cases hp : p = []
    · subst p
      have hz : total V δ (m :: q) = 0 := by
        rw [← show l = m :: q from hl]
        exact h.total_zero hV
      simp [P, hz]
    obtain ⟨e, _, tail, hw, hi⟩ := h.interior hl hp (List.cons_ne_nil _ _)
    have he : d = e := right.1.trans tail.1.symm
    have hx : 0 < x e := mul_pos hw (sin_pos_of_pos_of_lt_pi hi.2.2.1 hi.2.2.2.1)
    rw [he, P_of_pos hx, mul_div_cancel₀ _ hx.ne']

theorem face_price (h : ProjectedMaximum V pat a l c) (hV : 159 / 100 ≤ V)
    (hl : l = p ++ .face w s r :: q) :
    let δ := normalizedExcess V a l c
    sin s.t * P V δ (w, s) (.face w s r :: q) =
      bStar V δ s r + sin r.t * P V δ (w, r) q := by
  intro δ
  have path := h.shortest.path
  rw [hl] at path
  obtain ⟨_, _, rfl, hf, hq⟩ := runs_append.mp path
  have hs := h.width_mul_P hV hl (d := (w, s)) ⟨rfl, hf.scaled, hq.scaled⟩
  have hr := h.width_mul_P hV (hl.trans (List.append_cons ..)) hq.scaled
  apply mul_left_cancel₀ hf.1.ne'
  rw [mul_add, ← mul_assoc, ← mul_assoc w (sin r.t)]
  exact hs.trans ((total_face ..).trans (congrArg (w * bStar V δ s r + ·) hr.symm))

variable (h : ProjectedMaximum V pat (start u) (moves pat u) (finish u))
include h

theorem apex_prices_at (δ : ℝ) :
    atCut V δ pat u 0 = 0 ∧ atCut V δ pat u (Fin.last pat.length) = 0 :=
  ⟨P_of_zero_width h.zero_ends.1 .., P_of_zero_width h.zero_ends.2 ..⟩

theorem width_mul_P_at (hV : 159 / 100 ≤ V) (i : Fin (pat.length + 1)) :
    let δ := normalizedExcess V (start u) (moves pat u) (finish u)
    x (decode (u i)) * atCut V δ pat u i = total V δ ((moves pat u).drop i.val) :=
  h.width_mul_P hV (List.take_append_drop i.val _).symm (Heights.suffix_runs h.path i)

theorem trial_price_at (δ : ℝ) (i : Fin pat.length) (hk : pat[i] = false) :
    atCut V δ pat u i.castSucc = atCut V δ pat u i.succ := by
  have hm := (step_at h.path i).1
  rw [hk, step] at hm
  simp only [atCut, Fin.val_castSucc, Fin.val_succ, Heights.drop_moves pat u i, hk, step]
  exact (ClosedTrial.equations (h.shortest.move hm).1).price_eq ..

theorem face_price_at (hV : 159 / 100 ≤ V) (i : Fin pat.length) (hk : pat[i] = true) :
    let δ := normalizedExcess V (start u) (moves pat u) (finish u)
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    sin s.t * atCut V δ pat u i.castSucc =
      faceGain s r + Q V δ s.φ * cos s.t - Q V δ r.φ * cos r.t +
        sin r.t * atCut V δ pat u i.succ := by
  obtain ⟨_, hd⟩ := step_at h.path i
  rw [hk, step] at hd
  have hl := (List.take_append_drop i.val (moves pat u)).symm
  rw [Heights.drop_moves pat u i, hk, step] at hl
  simp only [atCut, Fin.val_castSucc, Fin.val_succ, Heights.drop_moves pat u i, hk, step]
  rw [← hd]
  exact h.face_price hV hl

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
