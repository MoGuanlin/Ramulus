import DelaunayDirect.MinimalFailure.DirectionDerivatives
import DelaunayDirect.MinimalFailure.SecondDerivativeTest

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Heights Variations DirectionVariation Filter
open scoped Topology
noncomputable section

variable {p : List Bool} {u : Row p} {V : ℝ}

theorem Coordinates.face_occurrence {w : ℝ} {s r : PhysState}
    (hm : MoveStep.face w s r ∈ moves p u) :
    ∃ i : Fin p.length, p[i] = true ∧ (u i.castSucc).1 = w ∧
      (decode (u i.castSucc)).2 = s ∧ (decode (u i.succ)).2 = r := by
  induction p with
  | nil => simp [moves] at hm
  | cons k p ih =>
    rw [moves, List.mem_cons] at hm
    rcases hm with eq | hm
    · cases k with
      | false => cases eq
      | true => cases eq; exact ⟨0, rfl, rfl, rfl, rfl⟩
    obtain ⟨i, hi⟩ := ih hm
    exact ⟨i.succ, hi⟩

theorem Coordinates.split_face (u : Row p) (i : Fin p.length) (hk : p[i] = true) :
    moves p u = (moves p u).take i.val ++
      .face (u i.castSucc).1 (decode (u i.castSucc)).2 (decode (u i.succ)).2 ::
        (moves p u).drop (i.val + 1) := by
  have e := (List.take_append_drop i.val (moves p u)).symm
  rwa [drop_moves p u i, hk, step] at e

namespace IncrementVariation

def vary (v : Input p) (i : Fin p.length) (τ : ℝ) : Input p :=
  { v with inc := fun j => if j = i then v.inc j + τ else v.inc j }

theorem vary_zero (v : Input p) (i : Fin p.length) : vary v i 0 = v := by
  simp [vary]

private theorem add_limit (x : ℝ) : Tendsto (fun τ => x + τ) (𝓝 0) (𝓝 x) := by
  have h : Continuous fun τ : ℝ => x + τ := by fun_prop
  simpa only [add_zero] using h.tendsto 0

theorem approaches (u : Row p) (i : Fin p.length) :
    Approaches (vary (base p u) i) (𝓝 0) u := by
  refine ⟨fun _ => tendsto_const_nhds, ?_, fun _ => tendsto_const_nhds⟩
  intro j _
  by_cases he : j = i
  · subst j
    simp only [vary, ite_true]
    exact add_limit _
  · simp only [vary, ite_eq_right he]
    exact tendsto_const_nhds

theorem allowed_near {v : Input p} (hv : Allowed v) (i : Fin p.length)
    (hs : |v.inc i| < v.t i.castSucc - v.t i.succ) :
    ∀ᶠ τ in 𝓝 0, Allowed (vary v i τ) := by
  have ht := (add_limit (v.inc i)).abs
  filter_upwards [ht.eventually_lt_const hs] with τ hτ
  refine ⟨hv.entry, hv.exit, hv.apices, hv.bound, ?_, hv.common⟩
  intro j hj
  by_cases he : j = i
  · subst j; simpa [vary] using hτ.le
  · simpa [vary, he] using hv.guard j hj

def shift {n : ℕ} (i : Fin n) (τ : ℝ) (u : Fin (n + 1) → Point) : Fin (n + 1) → Point :=
  fun j => if i.val < j.val then rotate τ u j else u j

theorem raw_vary (v : Input p) (u : Row p) (i : Fin p.length) (hk : p[i] = true) (τ : ℝ) :
    (vary v i τ).raw u = shift i τ (v.raw u) := by
  have aux (j : Fin (p.length + 1)) :
      (vary v i τ).propagate u j =
        ((v.propagate u j).1, (v.propagate u j).2 + if i.val < j.val then τ else 0) := by
    induction j using Fin.induction with
    | zero => simp [Input.propagate]
    | succ j ih =>
      unfold Input.propagate at ih ⊢
      rw [Fin.induction_succ, Fin.induction_succ, ih]
      by_cases he : j = i
      · subst j
        simp [hk, vary, add_assoc]
      have same : i.val < j.succ.val ↔ i.val < j.castSucc.val := by
        rw [Fin.val_succ, Fin.val_castSucc]
        omega
      simp only [same, vary, ite_eq_right he]
      split <;> simp [add_right_comm]
  funext j
  simp only [Input.raw, aux, shift, rotate]
  split <;> simp [vary]

def turnState (τ : ℝ) (s : PhysState) : PhysState := { s with φ := s.φ + τ }

def turnMove (τ : ℝ) : MoveStep → MoveStep
  | .face w s r => .face w (turnState τ s) (turnState τ r)
  | .trial w v s r => .trial w v (turnState τ s) (turnState τ r)

theorem moves_rotate (u : Row p) (τ : ℝ) :
    moves p (rotate τ u) = (moves p u).map (turnMove τ) := by
  induction p with
  | nil => rfl
  | cons k p ih =>
    rw [moves, moves, show Fin.tail (rotate τ u) = rotate τ (Fin.tail u) from rfl,
      ih, List.map_cons]
    cases k <;> rfl

theorem moves_shift (u : Row p) (i : Fin p.length) (hk : p[i] = true) (τ : ℝ) :
    moves p (shift i τ u) = (moves p u).take i.val ++
      .face (u i.castSucc).1 (decode (u i.castSucc)).2 (turnState τ (decode (u i.succ)).2) ::
        ((moves p u).drop (i.val + 1)).map (turnMove τ) := by
  induction p with
  | nil => exact Fin.elim0 i
  | cons k p ih =>
    cases i using Fin.cases with
    | zero =>
      change k = true at hk
      subst k
      have ht : Fin.tail (shift (0 : Fin (p.length + 1)) τ u) = rotate τ (Fin.tail u) := by
        funext j
        simp [shift, Fin.tail, rotate]
      rw [moves, ht, moves_rotate, moves]
      rfl
    | succ i =>
      have ht : Fin.tail (shift i.succ τ u) = shift i τ (Fin.tail u) := by
        funext j
        simp [shift, Fin.tail, rotate]
      rw [moves, ht, ih (Fin.tail u) i hk, moves, Fin.val_succ, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append]
      rfl

theorem turn_alpha (τ : ℝ) (s : PhysState) : (turnState τ s).alpha = s.alpha + τ :=
  add_right_comm ..

theorem turn_invariants (τ : ℝ) (m : MoveStep) :
    jump (turnMove τ m) = jump m ∧ (turnMove τ m).faceContrib = m.faceContrib := by
  cases m with
  | trial => exact ⟨rfl, rfl⟩
  | face =>
    refine ⟨rfl, ?_⟩
    simp only [turnMove, MoveStep.faceContrib, faceGain, turn_alpha, add_sub_add_right_eq_sub]
    rfl

theorem weights_fixed (u : Row p) (i : Fin p.length) (hk : p[i] = true) (τ : ℝ) :
    let r := shift i τ u
    (∀ j, (r j).1 = (u j).1) ∧ (moves p r).map jump = (moves p u).map jump ∧
      S (start r) (moves p r) (finish r) = S (start u) (moves p u) (finish u) := by
  intro r
  have hw (j) : (r j).1 = (u j).1 := by unfold r shift; split <;> rfl
  have hj : (moves p r).map jump = (moves p u).map jump := by
    rw [congrArg (List.map jump) (split_face u i hk), moves_shift u i hk]
    rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_map,
      show jump ∘ turnMove τ = jump from funext fun m => (turn_invariants τ m).1]
    rfl
  refine ⟨hw, hj, ?_⟩
  rw [S_eq, S_eq, hj]
  simp only [start, finish, decode, hw]

theorem gain_turn (τ : ℝ) (l : List MoveStep) :
    totalFaceGain (l.map (turnMove τ)) = totalFaceGain l := by
  induction l with
  | nil => rfl
  | cons m l ih => rw [List.map_cons, totalFaceGain, (turn_invariants τ m).2, ih, totalFaceGain]

theorem gain_shift (u : Row p) (i : Fin p.length) (hk : p[i] = true) (τ : ℝ) :
    let s := (decode (u i.castSucc)).2
    let r := (decode (u i.succ)).2
    totalFaceGain (moves p (shift i τ u)) = totalFaceGain (moves p u) -
      (u i.castSucc).1 * (|r.alpha - s.alpha + τ| - |r.alpha - s.alpha|) := by
  dsimp only
  rw [congrArg totalFaceGain (split_face u i hk), moves_shift u i hk,
    totalFaceGain_append, totalFaceGain_append, totalFaceGain, totalFaceGain, gain_turn]
  simp only [MoveStep.faceContrib, faceGain, turn_alpha, add_sub_right_comm]
  simp only [turnState]
  ring

theorem trials_append (l q : List MoveStep) :
    trialDirections (l ++ q) = trialDirections l ++ trialDirections q := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    cases m <;> simp only [List.cons_append, trialDirections, ih]

theorem trials_turn (τ : ℝ) (l : List MoveStep) :
    trialDirections (l.map (turnMove τ)) = (trialDirections l).map (Rotation.turn τ) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    cases m <;> simp only [List.map_cons, turnMove, trialDirections, ih]
    rfl

def velocities (u : Row p) (i : Fin p.length) : List Entry :=
  (((start u).1, (start u).2.φ), 0) ::
    ((trialDirections ((moves p u).take i.val)).map (·, 0) ++
      (trialDirections ((moves p u).drop (i.val + 1))).map (·, 1) ++
      [(((finish u).1, (finish u).2.φ), 1)])

theorem directions_shift (u : Row p) (i : Fin p.length) (hk : p[i] = true) (τ : ℝ) :
    directions (start (shift i τ u)) (moves p (shift i τ u)) (finish (shift i τ u)) =
      affine (velocities u i) τ := by
  rw [directions, moves_shift u i hk, trials_append, trialDirections, trials_turn]
  simp [affine, velocities, Function.comp_def, Rotation.turn, start, finish, shift,
    rotate, decode, i.isLt]

theorem velocities_base (u : Row p) (i : Fin p.length) (hk : p[i] = true) :
    (velocities u i).map Prod.fst = directions (start u) (moves p u) (finish u) := by
  have e : shift i 0 u = u := by funext j; simp [shift, rotate]
  simpa only [e, affine_zero] using (directions_shift u i hk 0).symm

theorem velocities_nonconstant (u : Row p) (i : Fin p.length) : Nonconstant (velocities u i) := by
  rintro ⟨v, hv⟩
  have h₀ : (0 : ℝ) = v := hv _ (List.mem_cons_self ..)
  have h₁ : (1 : ℝ) = v := hv (((finish u).1, (finish u).2.φ), 1) (by simp [velocities])
  exact zero_ne_one (h₀.trans h₁.symm)

theorem weighted_velocities (u : Row p) (i : Fin p.length) :
    weighted cos id (velocities u i) 0 =
      trialSum cos ((moves p u).drop (i.val + 1)) + (finish u).1 * cos (finish u).2.φ := by
  simp [weighted, velocities, Function.comp_def, trialSum, moment]

end IncrementVariation
open IncrementVariation

theorem ProjectedMaximum.increment_derivatives
    (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    (i : Fin p.length) (hk : p[i] = true) :
    let x := horizontal (velocities u i)
    HasDerivAt x ((u i.castSucc).1 * (decode (u i.castSucc)).2.h) 0 ∧
      deriv (deriv x) 0 < 0 := by
  obtain ⟨hd, _, neg⟩ := h.direction_derivatives (velocities_base u i hk)
  have hw := h.toScaledWord
  rw [split_face u i hk] at hw
  rw [weighted_velocities, ← hw.face_balance] at hd
  exact ⟨hd, neg (velocities_nonconstant u i)⟩

namespace IncrementVariation

theorem penalty_affine {R : ℝ} (hne : R ≠ 0) :
    ∃ σ : ℝ, ∀ᶠ τ in 𝓝 0, |R + τ| - |R| = τ * σ := by
  rcases hne.lt_or_gt with h | h
  · refine ⟨-1, ?_⟩
    filter_upwards [(add_limit R).eventually_lt_const h] with τ hτ
    rw [abs_of_neg hτ, abs_of_neg h]
    ring
  · refine ⟨1, ?_⟩
    filter_upwards [(add_limit R).eventually_const_lt h] with τ hτ
    rw [abs_of_pos hτ, abs_of_pos h, add_sub_cancel_left, mul_one]

theorem objective_near (V δ : ℝ) (u : Row p) (i : Fin p.length) (hk : p[i] = true)
    (hne : (decode (u i.succ)).2.alpha ≠ (decode (u i.castSucc)).2.alpha) :
    ∃ A B : ℝ, (fun τ => objective V δ p (shift i τ u)) =ᶠ[𝓝 0]
      (fun τ => A + τ * B - V * horizontal (velocities u i) τ) := by
  obtain ⟨σ, hσ⟩ := penalty_affine (sub_ne_zero.mpr hne)
  refine ⟨totalFaceGain (moves p u) - δ * moment (fun _ => 1) ((velocities u i).map Prod.fst),
    -(u i.castSucc).1 * σ, ?_⟩
  filter_upwards [hσ] with τ hτ
  rw [objective_affine V δ (directions_shift u i hk τ), gain_shift u i hk, hτ]
  ring

end IncrementVariation

namespace ProjectedMaximum

theorem increment_max (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    (hV : 159 / 100 ≤ V) (i : Fin p.length) (hk : p[i] = true)
    (hs : |(base p u).inc i| < (base p u).t i.castSucc - (base p u).t i.succ) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    IsLocalMax (fun τ => objective V δ p (shift i τ u)) 0 := by
  have hm := h.variation_max hV (vary_zero (base p u) i) (approaches u i)
    (allowed_near h.base_allowed i hs)
  simpa only [raw_vary _ _ i hk, h.raw_base, IsLocalMax] using hm

theorem slack_alpha_at (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    (hV : 159 / 100 ≤ V) (i : Fin p.length) (hk : p[i] = true)
    (hs : |(base p u).inc i| < (base p u).t i.castSucc - (base p u).t i.succ) :
    (decode (u i.succ)).2.alpha = (decode (u i.castSucc)).2.alpha := by
  by_contra hne
  obtain ⟨A, B, he⟩ := objective_near V
    (normalizedExcess V (start u) (moves p u) (finish u)) u i hk hne
  have hm := (h.increment_max hV i hk hs).congr he
  obtain ⟨hd, hxx⟩ := h.increment_derivatives i hk
  have hp : 0 < moment sin ((velocities u i).map Prod.fst) := by
    rw [velocities_base u i hk]
    exact h.rotation_base.1
  have hc := (((hasDerivAt_mul_const B).const_add A).fun_sub (hd.const_mul V)).continuousAt
  exact not_max_of_second_pos hc
    (affine_second_pos (by linarith : 0 < V) (horizontal_differentiable_near hp) hxx A B) hm

theorem slack_alpha {a c : Endpoint} {l : List MoveStep} {w : ℝ} {s r : PhysState}
    (h : ProjectedMaximum V p a l c) (hV : 159 / 100 ≤ V)
    (hm : MoveStep.face w s r ∈ l) (hs : |r.φ - s.φ| < s.t - r.t) :
    r.alpha = s.alpha := by
  obtain ⟨u, rfl, rfl, rfl⟩ := represent h.path h.pattern
  obtain ⟨i, hk, _, rfl, rfl⟩ := face_occurrence hm
  exact h.slack_alpha_at hV i hk hs

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
