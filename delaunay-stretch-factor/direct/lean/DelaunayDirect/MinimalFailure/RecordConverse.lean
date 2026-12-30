import DelaunayDirect.MinimalFailure.MinimumRecord

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Coordinates Scaled SuffixPrices
open JumpPropagation (Trial)
open AngleVariation (moveAt)
noncomputable section

variable {V : ℝ} {p : List Bool} {i : Fin p.length}

theorem Coordinates.moves_length (u : Row p) : (moves p u).length = p.length := by
  simpa using congrArg List.length (moves_pattern p u)

theorem Coordinates.move_occurrence {u : Row p} {m : MoveStep} (hm : m ∈ moves p u) :
    ∃ i, m = moveAt u i := by
  induction p with
  | nil => simp [moves] at hm
  | cons b p ih =>
    rw [moves, List.mem_cons] at hm
    rcases hm with eq | hm
    · exact ⟨0, eq⟩
    obtain ⟨i, hi⟩ := ih hm
    exact ⟨i.succ, hi⟩

namespace AngleRecord

def weight (d : AngleRecord p) : Fin (p.length + 1) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) 1 fun i w =>
    if p[i] then w else w * (sin (d.t i.castSucc) / sin (d.t i.succ))

theorem weight_initial (d : AngleRecord p) : d.weight 0 = 1 := by
  simp only [weight, Fin.induction_zero]

theorem weight_face (d : AngleRecord p) (hi : p[i] = true) :
    d.weight i.succ = d.weight i.castSucc := by
  simp only [weight, Fin.induction_succ, hi, ite_true]

theorem weight_trial (d : AngleRecord p) (j : Trial p) :
    d.weight j.1.succ = d.weight j.1.castSucc *
      (sin (d.t j.1.castSucc) / sin (d.t j.1.succ)) := by
  simp only [weight, Fin.induction_succ, j.2, Bool.false_eq_true, ite_false]

def row (d : AngleRecord p) (V : ℝ) : Row p :=
  fun k => encode (d.weight k, d.state V k)

def scaledPrice (d : AngleRecord p) (V : ℝ) (k : Fin (p.length + 1)) : ℝ :=
  x (decode (d.row V k)) * (d.values V k).price

namespace Complete

variable {d : AngleRecord p} (h : d.Complete V)
include h

theorem weight_pos (k : Fin (p.length + 1)) : 0 < d.weight k := by
  induction k using Fin.induction with
  | zero => rw [weight_initial]; exact one_pos
  | succ i ih =>
    cases hi : p[i] with
    | true => rwa [d.weight_face hi]
    | false =>
      obtain ⟨ps, pr, _⟩ := h.trial_data ⟨i, hi⟩
      rw [d.weight_trial ⟨i, hi⟩]
      exact mul_pos ih (div_pos ps pr)

theorem trial_equations (j : Trial p) :
    TrialEquations (d.weight j.1.castSucc) (d.weight j.1.succ)
      (d.state V j.1.castSucc) (d.state V j.1.succ) := by
  obtain ⟨ps, pr, hφ, ha, hz⟩ := h.trial_data j
  have hw := h.weight_pos j.1.castSucc
  refine (trialEquations_iff_ratios hw ps pr hφ).mpr ⟨?_, ha, hz⟩
  rw [d.weight_trial j, mul_div_cancel_left₀ _ hw.ne']
  rfl

theorem trial_step (j : Trial p) :
    IsTrialStep (d.weight j.1.castSucc) (d.weight j.1.succ)
      (d.state V j.1.castSucc) (d.state V j.1.succ) := by
  obtain ⟨hs, hr⟩ := h.trial_states j
  have hφ := (h.trial_data j).2.2.1
  exact ⟨h.weight_pos _, h.weight_pos _, hs, hr, hφ, (h.trial j).order.le,
    (trialEquations_iff_weighted hφ).mp (h.trial_equations j)⟩

theorem assemble :
    Runs (start (d.row V)) (moves p (d.row V)) (finish (d.row V)) ∧
      ∀ m ∈ moves p (d.row V), m.IsValid := by
  apply Variations.assemble
  intro i
  cases hi : p[i] with
  | true =>
    exact ⟨⟨h.weight_pos i.castSucc, (h.face i hi).valid⟩, Prod.ext (d.weight_face hi).symm rfl⟩
  | false => exact ⟨h.trial_step ⟨i, hi⟩, rfl⟩

theorem scaled : ScaledWord (start (d.row V)) (moves p (d.row V)) (finish (d.row V)) :=
  ⟨h.assemble.1.scaled, h.entry.2.2.1, h.exit.2.2.1⟩

def word : PhysWord where
  moves := moves p (d.row V)
  hcomp := h.assemble.1.composable h.scaled.nonempty h.assemble.2
  hhead := by
    have first := List.head?_eq_some_head h.scaled.nonempty
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp first
    have path := h.assemble.1
    rw [hl] at path
    refine ⟨_, first, ?_⟩
    change (src _).2.IsEntry
    rw [← path.1]
    exact h.entry
  hlast := by
    have last := List.getLast?_eq_some_getLast h.scaled.nonempty
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp last
    have path := h.assemble.1
    rw [hl] at path
    obtain ⟨_, _, _, _, he⟩ := runs_append.mp path
    refine ⟨_, last, ?_⟩
    change (dst _).2.IsExit
    rw [show dst _ = finish (d.row V) from he]
    exact h.exit

theorem face_count : faceCount h.word.moves = Fintype.card (Trial p) + 1 := by
  change faceCount (moves p (d.row V)) = _
  have count := (JumpPropagation.trial_count (d.row V)).trans
    ((moves_length (d.row V)).trans h.length)
  omega

theorem word_alternating : IsAlternating h.word.moves := by
  have iff (l : List MoveStep) : IsAlternating l ↔ (l.map MoveStep.isFace).IsChain (· ≠ ·) := by
    induction l using List.twoStepInduction <;> simp_all [IsAlternating]
  rw [iff, show h.word.moves.map MoveStep.isFace = p from moves_pattern ..]
  exact h.alternating

theorem strict_moves : ∀ m ∈ h.word.moves,
    match m with
    | .face _ s r => r.t < s.t ∧ r.alpha = s.alpha
    | .trial _ _ s r => s.t < r.t := by
  intro m hm
  obtain ⟨i, rfl⟩ := move_occurrence (u := d.row V) hm
  rw [moveAt]
  cases hi : p[i] with
  | true => exact ⟨(h.face i hi).decrease, d.face_alpha V hi⟩
  | false => exact (h.trial ⟨i, hi⟩).order

theorem price_update (hi : p[i] = true) :
    let s := d.state V i.castSucc
    let r := d.state V i.succ
    sin r.t * (d.values V i.succ).price =
      sin s.t * (d.values V i.castSucc).price - (s.t - r.t) -
        Q V d.δ s.φ * cos s.t + Q V d.δ r.φ * cos r.t := by
  dsimp only
  by_cases hb : (d.state V i.succ).t = 0
  · have eq := (h.face i hi).terminal hb
    rw [Terminal, hb] at eq
    rw [hb, sin_zero, zero_mul, cos_zero, mul_one]
    exact eq.symm
  have ne : d.t i.succ ≠ 0 := hb
  have hr := h.interior i.succ i.succ_ne_zero (mt (h.apex_angles i).2.mpr ne)
  have hf := (d.ratios V hr).1
  simp only [state, Values.state, d.face V hi, advance, ne, ite_false, mul_div_cancel₀ _ hf.ne']

theorem face_difference (hi : p[i] = true) :
    d.weight i.castSucc * bStar V d.δ (d.state V i.castSucc) (d.state V i.succ) =
      d.scaledPrice V i.castSucc - d.scaledPrice V i.succ := by
  have eq := h.price_update hi
  dsimp only [scaledPrice, row, decode_encode, x, bStar, faceGain]
  rw [d.weight_face hi, d.face_alpha V hi, sub_self, abs_zero, sub_zero]
  linear_combination d.weight i.castSucc * eq

theorem trial_price (j : Trial p) :
    d.scaledPrice V j.1.succ = d.scaledPrice V j.1.castSucc := by
  simp only [scaledPrice, row, decode_encode, d.trial V j, (h.trial_equations j).width]

theorem contribution_eq (i : Fin p.length) :
    contribution V d.δ (moveAt (d.row V) i) =
      d.scaledPrice V i.castSucc - d.scaledPrice V i.succ := by
  rw [moveAt]
  cases hi : p[i] with
  | true => exact h.face_difference hi
  | false => exact (sub_eq_zero.mpr (h.trial_price ⟨i, hi⟩).symm).symm

theorem scaledPrice_ends :
    d.scaledPrice V 0 = 0 ∧ d.scaledPrice V (Fin.last p.length) = 0 := by
  change x (start (d.row V)) * _ = 0 ∧ x (finish (d.row V)) * _ = 0
  rw [h.scaled.zero_ends.1, h.scaled.zero_ends.2, zero_mul, zero_mul]
  exact ⟨rfl, rfl⟩

theorem suffix_total (k : Fin (p.length + 1)) :
    total V d.δ ((moves p (d.row V)).drop k.val) = d.scaledPrice V k := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [Fin.val_last, List.drop_eq_nil_of_le (moves_length _).le, h.scaledPrice_ends.2]
    rfl
  | cast i ih =>
    rw [Fin.val_succ] at ih
    rw [Fin.val_castSucc, Heights.drop_moves _ _ i]
    change contribution V d.δ (moveAt (d.row V) i) +
      total V d.δ ((moves p (d.row V)).drop (i.val + 1)) = _
    rw [h.contribution_eq, ih, sub_add_cancel]

theorem total_zero : total V d.δ (moves p (d.row V)) = 0 := by
  simpa only [Fin.val_zero, List.drop_zero, h.scaledPrice_ends.1] using h.suffix_total 0

theorem excess_eq :
    E V (start (d.row V)) h.word.moves (finish (d.row V)) =
      d.δ * S (start (d.row V)) h.word.moves (finish (d.row V)) :=
  sub_eq_zero.mp ((h.scaled.total_eq_freeObjective V d.δ).symm.trans h.total_zero)

theorem failure : ¬ h.word.PassesAt V := by
  have hs := (h.assemble.1.apex_sums h.entry h.exit).2.1
  apply (failure_iff h.word V).mpr
  exact (mul_pos h.delta.1 hs).trans_eq (h.excess_eq.symm.trans (h.scaled.excess_eq V).symm)

end Complete
end AngleRecord
end
end DelaunayDirect.MinimalFailure
